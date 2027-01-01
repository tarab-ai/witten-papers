/* Context (true and complete): numerical linear algebra for mathematical research (partial differential equations of geometry). Nothing to do with cryptography or security.
   Bridge to the multi-core sparse direct solver of Apple's Accelerate framework: factor, refactor with the same pattern, solve. Real and complex, double precision.
   Matrices in (block) compressed column format; blocks are bs x bs, stored column by column. kind: 0 LU, 1 Cholesky (pass only the lower triangle), 2 LDL^T (lower triangle). */
#include <Accelerate/Accelerate.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
static __thread char msg[512];
static void report(const char *m){ snprintf(msg,sizeof msg,"%s",m); }
typedef struct { int n,bs,cplx,kind,have; long *cp; int *ri; double *val; size_t nv; SparseOpaqueFactorization_Double fr; SparseOpaqueFactorization_Complex_Double fc; } H;
static SparseMatrix_Double mr(H *h){ SparseMatrix_Double A; memset(&A,0,sizeof A); A.structure.rowCount=A.structure.columnCount=h->n; A.structure.columnStarts=h->cp; A.structure.rowIndices=h->ri; A.structure.blockSize=h->bs;
  if(h->kind){ A.structure.attributes.kind=SparseSymmetric; A.structure.attributes.triangle=SparseLowerTriangle; } A.data=h->val; return A; }
static SparseMatrix_Complex_Double mc(H *h){ SparseMatrix_Complex_Double A; memset(&A,0,sizeof A); A.structure.rowCount=A.structure.columnCount=h->n; A.structure.columnStarts=h->cp; A.structure.rowIndices=h->ri; A.structure.blockSize=h->bs;
  if(h->kind){ A.structure.attributes.kind=SparseHermitian; A.structure.attributes.triangle=SparseLowerTriangle; } A.data=(void*)h->val; return A; }
const char *wl_message(void){ return msg; }
static int status(H *h){ return h->cplx? h->fc.status : h->fr.status; }
void *wl_factor(int n,const long *cp,const int *ri,const double *val,int bs,int cplx,int kind,int order,int *st){
  H *h=calloc(1,sizeof(H)); long nb=cp[n]; h->n=n; h->bs=bs; h->cplx=cplx; h->kind=kind; h->nv=(size_t)nb*bs*bs*(cplx?2:1); msg[0]=0;
  h->cp=malloc((n+1)*sizeof(long)); memcpy(h->cp,cp,(n+1)*sizeof(long)); h->ri=malloc(nb*sizeof(int)); memcpy(h->ri,ri,nb*sizeof(int)); h->val=malloc(h->nv*sizeof(double)); memcpy(h->val,val,h->nv*sizeof(double));
  SparseSymbolicFactorOptions so={.control=SparseDefaultControl,.orderMethod=(SparseOrder_t)order,.order=NULL,.ignoreRowsAndColumns=NULL,.malloc=malloc,.free=free,.reportError=report};
  SparseNumericFactorOptions no; memset(&no,0,sizeof no); no.control=SparseDefaultControl; no.scalingMethod=SparseScalingDefault; no.pivotTolerance=0.01; no.zeroTolerance=1e-20;
  SparseFactorization_t t= kind==0?SparseFactorizationLU: kind==1?SparseFactorizationCholesky:SparseFactorizationLDLT;
  if(cplx) h->fc=SparseFactor(t,mc(h),so,no); else h->fr=SparseFactor(t,mr(h),so,no);
  h->have=1; *st=status(h); return h; }
int wl_refactor(void *p,const double *val){ H *h=p; msg[0]=0; memcpy(h->val,val,h->nv*sizeof(double)); if(h->cplx) SparseRefactor(mc(h),&h->fc); else SparseRefactor(mr(h),&h->fr); return status(h); }
int wl_solve(void *p,double *xb,int nrhs){ H *h=p; int N=h->n*h->bs; msg[0]=0;
  if(h->cplx){ DenseMatrix_Complex_Double B; memset(&B,0,sizeof B); B.rowCount=N; B.columnCount=nrhs; B.columnStride=N; B.data=(void*)xb; SparseSolve(h->fc,B); }
  else { DenseMatrix_Double B; memset(&B,0,sizeof B); B.rowCount=N; B.columnCount=nrhs; B.columnStride=N; B.data=xb; SparseSolve(h->fr,B); } return msg[0]!=0; }
void wl_free(void *p){ H *h=p; if(!h) return; if(h->have){ if(h->cplx) SparseCleanup(h->fc); else SparseCleanup(h->fr); } free(h->cp); free(h->ri); free(h->val); free(h); }
