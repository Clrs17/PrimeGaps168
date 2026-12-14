/* target168_helmcert_smalltail.md §§13.5–6. Exact signed contraction
   modulo an odd modulus admitting a 2-power root. No floating arithmetic. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef __uint128_t u128;
typedef struct {
    u64 p, mp, rr, one, invN;
    unsigned n, L, B, N;
    u64 *tw, *ti;
} ring;

static inline u64 add(const ring *r, u64 a, u64 b) {
    const u64 x=a+b;
    return x>=r->p? x-r->p:x;
}
static inline u64 sub(const ring *r, u64 a, u64 b) {
    return a>=b? a-b:a+r->p-b;
}
static inline u64 mul(const ring *r, u64 a, u64 b) {
    const u128 ab=(u128)a*b;
    const u64 q=(u64)ab*r->mp;
    const u64 t=(u64)((ab+(u128)q*r->p)>>64);
    return t>=r->p? t-r->p:t;
}
static inline u64 load(const ring *r, u64 a) { return mul(r,a,r->rr); }
static inline u64 copyout(const ring *r, u64 a) { return mul(r,a,1); }

static void roots(ring *r, u64 x, u64 *w) {
    unsigned H=r->N/2;
    u64 a=r->one;
    for (unsigned j=0;j<H;j++) {
        w[H+j]=a;
        a=mul(r,a,x);
    }
    for (unsigned h=H>>1;h;h>>=1)
        for (unsigned j=0;j<h;j++) w[h+j]=w[2*(h+j)];
}
static void forward(const ring *r, u64 *a) {
    for (unsigned h=r->N/2;h;h>>=1) {
        const u64 *w=r->tw+h;
        for (unsigned i=0;i<r->N;i+=2*h) {
            for (unsigned j=0;j<h;j++) {
                const u64 u=a[i+j], v=a[i+j+h];
                a[i+j]=add(r,u,v);
                a[i+j+h]=mul(r,sub(r,u,v),w[j]);
            }
        }
    }
}
static void inverse(const ring *r, u64 *a) {
    for (unsigned h=1;h<r->N;h<<=1) {
        const u64 *w=r->ti+h;
        for (unsigned i=0;i<r->N;i+=2*h) {
            for (unsigned j=0;j<h;j++) {
                const u64 u=a[i+j], v=mul(r,a[i+j+h],w[j]);
                a[i+j]=add(r,u,v);
                a[i+j+h]=sub(r,u,v);
            }
        }
    }
    for (unsigned k=0;k<r->L;k++) a[k]=mul(r,a[k],r->invN);
    memset(a+r->L,0,(r->N-r->L)*sizeof(u64));
}
/* Both inputs and the output are transforms. Permit a==b or z==a. */
static void truncated(const ring *r, const u64 *a, const u64 *b, u64 *z) {
    for (unsigned k=0;k<r->N;k++) z[k]=mul(r,a[k],b[k]);
    inverse(r,z);
    forward(r,z);
}
static void axis(const ring *r, const u64 *p, const u64 *q,
                 const u64 *C, u64 *z) {
    for (unsigned y=0;y<r->n;y++) {
        const u64 v=mul(r,p[y],q[y]);
        const unsigned first=y*r->B;
        for (unsigned j=first;j<first+r->B;j++) z[j]=mul(r,C[j],v);
    }
    memset(z+r->L,0,(r->N-r->L)*sizeof(u64));
    forward(r,z);
}

/* p,theta,e each have 9*n residues, C and W each n*B. W includes
   both the cumulative inserted fee and the upward price factor. */
int helmcert_residues(unsigned n, unsigned B, unsigned threshold, unsigned N,
        u64 m, u64 root, u64 iroot, u64 invN,
        const u64 *profile, const u64 *theta, const u64 *e,
        const u64 *Cinput, const u64 *Winput, u64 *out) {
    if(!n||n>1422||!B||B>128||threshold>=B||N<2*n*B||N>(1u<<20)||
        (N&(N-1))||m<3||!(m&1)||m>=(1ull<<61)) return 1;
    const unsigned L=n*B;
    ring h={.p=m,.n=n,.L=L,.B=B,.N=N};
    ring *r=&h;
    u64 t=1;
    for(int k=0;k<6;k++) t*=2-m*t;
    r->mp=0-t;
    r->one=(u64)(((u128)1<<64)%m);
    r->rr=(u64)((u128)r->one*r->one%m);
    r->invN=load(r,invN);
    u64 w=load(r,root),v=load(r,iroot),a=w;
    for (unsigned k=N/2;k>1;k>>=1) a=mul(r,a,a);
    if(m*t!=1 || copyout(r,a)!=m-1 || mul(r,w,v)!=r->one ||
        mul(r,load(r,N),r->invN)!=r->one) return 2;
    const size_t total=(size_t)20*N+27*n+2*L;
    u64 *raw=(u64 *)calloc(total,sizeof(u64));
    if(!raw) return 3;
    r->tw=raw;
    r->ti=raw+N;
    roots(r,w,r->tw); roots(r,v,r->ti);
    u64 *A[9];
    for (unsigned s=0;s<9;s++) A[s]=raw+(2+s)*N;
    u64 *H2=raw+11*N,*H34=raw+12*N,*H35=raw+13*N,*H36=raw+14*N;
    u64 *V36=raw+15*N,*V37=raw+16*N,*P=raw+17*N;
    u64 *G36=raw+18*N,*G37=raw+19*N;
    u64 *p=raw+20*N,*b=p+9*n,*c=b+9*n,*C=c+9*n,*W=C+L;
    for (unsigned k=0;k<9*n;k++) {
        p[k]=load(r,profile[k]); b[k]=load(r,theta[k]); c[k]=load(r,e[k]);
    }
    for (unsigned k=0;k<L;k++) {
        C[k]=load(r,Cinput[k]); W[k]=load(r,Winput[k]);
    }
    for (unsigned s=0;s<9;s++) axis(r,p+s*n,p,C,A[s]);
    truncated(r,A[0],A[0],H2);
    truncated(r,H2,H2,H34);
    for(unsigned k=0;k<3;k++) truncated(r,H34,H34,H34);
    truncated(r,H34,H2,H34);
    truncated(r,H34,A[0],H35);
    truncated(r,H35,A[0],H36);
    u64 I=0,J=0,K=0;
    const u64 c35=load(r,35), c36=load(r,36), c37=load(r,37);
    for(unsigned s=0;s<9;s++) {
        if(!s) {
            memcpy(V36,H35,N*sizeof(u64)); memcpy(V37,H36,N*sizeof(u64));
        } else {
            truncated(r,H34,A[s],V36); truncated(r,H35,A[s],V37);
        }
        for(unsigned l=0;l<=s;l++) {
            if(!l) {
                for(unsigned k=0;k<N;k++) {
                    G36[k]=mul(r,c36,mul(r,A[0][k],V36[k]));
                    G37[k]=mul(r,c37,mul(r,A[0][k],V37[k]));
                }
            } else {
                axis(r,p+s*n,p+l*n,C,P);
                for(unsigned k=0;k<N;k++) {
                    G36[k]=add(r,mul(r,P[k],H35[k]),
                                  mul(r,c35,mul(r,A[l][k],V36[k])));
                    G37[k]=add(r,mul(r,P[k],H36[k]),
                                  mul(r,c36,mul(r,A[l][k],V37[k])));
                }
            }
            inverse(r,G36); inverse(r,G37);
            u64 Ii=0, Ji=0, Ki=0;
            for(unsigned y=0;y<n;y++) {
                u64 a1=0,a2=0,a3=0;
                unsigned f=y*B;
                for(unsigned g=f+threshold;g<f+B;g++) {
                    a1=add(r,a1,G37[g]); a2=add(r,a2,G36[g]);
                }
                for(unsigned g=f;g<f+B;g++) a3=add(r,a3,mul(r,W[g],G36[g]));
                u64 uy=mul(r,b[s*n+y],b[l*n+y]);
                u64 vy=mul(r,c[s*n+y],c[l*n+y]);
                Ii=add(r,Ii,mul(r,a1,uy));
                Ji=add(r,Ji,mul(r,a2,vy));
                Ki=add(r,Ki,mul(r,a3,vy));
            }
            if(l<s) {Ii=add(r,Ii,Ii); Ji=add(r,Ji,Ji); Ki=add(r,Ki,Ki);}
            I=add(r,I,Ii); J=add(r,J,Ji); K=add(r,K,Ki);
        }
    }
    out[0]=copyout(r,I);out[1]=copyout(r,J);out[2]=copyout(r,K);
    free(raw);
    return 0;
}

