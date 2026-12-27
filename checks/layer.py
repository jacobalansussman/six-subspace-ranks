"""One partial projection. Exact lifts to a two-by-two core and two radical dimensions."""
from itertools import combinations,product
from flow import table,B,sub,sm,bar
import json
K=(0,1)
def tbl(w):
 z=list(table(w[:17]))
 z[35]=2*w[0]+w[17]
 return tuple(z)
def four(t):
 # ranks of two independent axes, and two actual column images
 return [sum(t[(i,),K] for i in K if s>>i&1)+t[tuple(i for i in K if not s>>i&1),tuple(j for j in K if s>>(2+j)&1)] for s in range(16)]
def tests(h):
 for i in (1,2,4,8):yield h[15]-h[15-i]
 for i,j in combinations((1,2,4,8),2):
    for s in range(16):
        if s&(i|j)==0: yield h[s|i]+h[s|j]-h[s]-h[s|i|j]
    k,l=[z for z in (1,2,4,8) if z not in (i,j)]
    yield h[i|j]+h[i|k]+h[i|l]+h[j|k]+h[j|l]-h[i]-h[j]-h[k|l]-h[i|j|k]-h[i|j|l]
def inner(w):
 h=tbl(w);d=h[1];n=h[56]
 a=[n+d-h[56|1<<i]for i in B];c=[n-h[56^(8<<i)]for i in B]
 r=[[h[(56^(8<<j))|1<<i]-n+c[j]-d+a[i]for j in B]for i in B]
 return d,n,a,c,r,w[-1]
def core(r,N,b,e):
 t={(I,J):0 for I in sub(K)for J in sub(K)}
 for i in K:
    t[(i,),K]=b[i];t[K,(i,)]=e[i]
    for j in K:t[(i,),(j,)]=r[i][j]
 t[K,K]=N
 return t
def basic(w):
 d,n,a,c,r,q=inner(w)
 yield q;yield d-q
 for u in (a,c):
    yield n-sum(u)
    for i in B:
        yield u[i];yield n-d-sm(u,bar(i));yield 2*d-n+u[i]
 for i,j in product(B,repeat=2):
    yield r[i][j];yield a[i]-r[i][j];yield c[j]-r[i][j]
def lift(w,params):
 d,n,a,c,r,q=inner(w)
 N,b0,b1,e0,e1,x,y=params
 b=(b0,b1);e=(e0,e1)
 t=core(r,N,b,e)
 yield from basic(w)
 yield from tests(four(t))
 for i in K:
    yield a[i]-b[i];yield c[i]-e[i]
 def cap(I,J):
    return min(sm(a,set(I)-set(U))+sm(c,set(J)-set(V))+t[tuple(i for i in U if i in K),tuple(j for j in V if j in K)]+sum(r[i][j] for i,j in product(U,V)if i==2 or j==2)
                 for U,V in product(sub(I),sub(J)))
 yield n-sum(a)-sum(c)+cap(B,B)
 for i,j in product(B,repeat=2):
    I=bar(i);J=bar(j)
    if (i,j)!=(2,2):yield n-d-sm(a,I)-sm(c,J)+cap(I,J)
 p=n-sm(a,K)-sm(c,K)+N
 yield p-2*d+x+y+q
 for z,u,v,f,m in [(x,a,c,e,cap(B,K)),(y,c,a,b,cap(K,B))]:
    yield z;yield d-z-q;yield p-d+z;yield sm(v,K)-N-z;yield d-z+m-N-u[2]
    for j in K:yield v[j]-N+f[1-j]-z

def reconstruct(w):
    # The table inferred from the ranks of the bilinear pairings.
    d,n,a,c,r,q=inner(w)
    h=[]
    for S in range(64):
        I=tuple(i for i in B if not (S>>i)&1)
        J=tuple(j for j in B if (S>>(3+j))&1)
        if not I or not J:
            k=0
        elif min(len(I),len(J))==1:
            k=q if I==J==(2,) else d
        else:
            i=next((i for i in B if i not in I),None)
            j=next((j for j in B if j not in J),None)
            k=n-(a[i] if i!=None else 0)-(c[j] if j!=None else 0)
            if i!=None and j!=None:k+=r[i][j]
        h.append(k+(3-len(I))*d)
    return tuple(h)

