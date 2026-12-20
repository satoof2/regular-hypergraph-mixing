import random, itertools, math
random.seed(20261220)
def matmul(A,B): return [[sum(A[i][l]*B[l][j] for l in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def T(A): return [list(r) for r in zip(*A)]
def opnorm(M):
    # largest singular value by power iteration on M^T M (lower estimate, converges from below)
    G=matmul(T(M),M); k=len(G); v=[random.random()+0.1 for _ in range(k)]; lam=0
    for _ in range(400):
        w=[sum(G[i][j]*v[j] for j in range(k)) for i in range(k)]
        nw=math.sqrt(sum(x*x for x in w))
        if nw==0: return 0.0
        lam=nw/math.sqrt(sum(x*x for x in v)); v=[x/nw for x in w]
    return math.sqrt(lam)
worst={'schur':0,'count':0,'symrow':0,'trace4':0,'traceFour_vs_trace':0,'jensen':-1}
for t in range(1500):
    m=random.randint(1,7); k=random.randint(1,7)
    M=[[random.gauss(0,1) if random.random()<0.5 else 0.0 for _ in range(k)] for _ in range(m)]
    op=opnorm(M)
    R=max(sum(abs(x) for x in r) for r in M); C=max(sum(abs(M[i][j]) for i in range(m)) for j in range(k))
    if R*C>0: worst['schur']=max(worst['schur'],op/math.sqrt(R*C))
    c=max(abs(x) for r in M for x in r); a=max(sum(x!=0 for x in r) for r in M); b=max(sum(M[i][j]!=0 for i in range(m)) for j in range(k))
    if c>0: worst['count']=max(worst['count'],op/(c*math.sqrt(a*b)))
    n=random.randint(1,6); X=[[random.gauss(0,1) for _ in range(n)] for _ in range(n)]
    U=[[X[i][j]+X[j][i] for j in range(n)] for i in range(n)]
    opU=opnorm(U)
    worst['symrow']=max(worst['symrow'],opU/max(sum(abs(x) for x in r) for r in U))
    t4=sum(U[i][j]*U[j][kk]*U[kk][l]*U[l][i] for i,j,kk,l in itertools.product(range(n),repeat=4))
    U4=matmul(matmul(matmul(U,U),U),U)
    worst['traceFour_vs_trace']=max(worst['traceFour_vs_trace'],abs(t4-sum(U4[i][i] for i in range(n))))
    worst['trace4']=max(worst['trace4'],opU/t4**0.25)
    w=[random.random() for _ in range(6)]; s=sum(w); w=[x/s for x in w]; Z=[random.random()*10 for _ in range(6)]
    worst['jensen']=max(worst['jensen'],sum(wi*z**0.25 for wi,z in zip(w,Z))-sum(wi*z for wi,z in zip(w,Z))**0.25)
for key,v in worst.items(): print(key, v)
