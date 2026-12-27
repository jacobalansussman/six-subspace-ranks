"""Four ambient bounds on six subspaces. The displayed slacks are doubled."""
from itertools import product
def bounds(h):
    n=h[7]+h[56]-h[63]
    def meet(I,J):
        return h[I]+h[J]-h[I|J]
    L=[1,2,4];F=[8,16,32]
    a=[meet(i,56) for i in L]
    c=[n-meet(7,56^j) for j in F]
    r=[[a[i]-meet(L[i],56^F[j]) for j in range(3)] for i in range(3)]
    m=[[meet(7,F[j])-meet(7^L[i],F[j]) for j in range(3)] for i in range(3)]
    def lo(i,j):
        return a[i]+a[j]-meet(L[i],L[j])
    def hi(i,j):
        return c[i]+c[j]-(h[56]-n)
    s=sum(r[i][j] for i,j in product(range(2),repeat=2))
    u=sum(m[i][2]+m[2][i] for i in range(2))
    g=2*(s+3*n+m[2][2]-u-lo(0,1)-hi(0,1))
    A=a[0]+a[1];C=c[0]+c[1]
    D=A+lo(0,2)+lo(1,2)-2*(r[2][0]+r[2][1])
    E=C+hi(0,2)+hi(1,2)-2*(r[0][2]+r[1][2])
    return [g-x-y for x in [2*A,D]for y in [2*C,E]]

