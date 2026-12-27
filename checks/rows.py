"""Independent integer checks. Run without -O. The ground set is ABCDEF in bit order."""
from itertools import combinations,product
if not __debug__:raise RuntimeError("Please enable assertions.")
def unit(n,i):return [int(i==j)for j in range(n)]
def dot(x,y):
    assert len(x)==len(y)
    return sum(a*b for a,b in zip(x,y))
def rank(rows,p=1009):
    # Exact lower bound over Q by reduction modulo the prime 1009.
    A={}
    for x in rows:
        x=[a%p for a in x]
        while any(x):
            j=next(j for j,a in enumerate(x)if a)
            if j in A:
                x=[(a-x[j]*b)%p for a,b in zip(x,A[j])]
            else:
                t=pow(x[j],-1,p);A[j]=[a*t%p for a in x];break
    return len(A)
def form(pos,neg):
    return tuple(pos.count(i)-neg.count(i) for i in range(1,64))
def shannon():
    for i in range(6):
        yield form([63],[63-(1<<i)])
    for i,j in combinations([1<<j for j in range(6)],2):
        for s in range(64):
            if s&(i|j)==0:yield form([i|s,j|s],[s,s|i|j])
def ingleton():
    for p in product(range(6),repeat=6):
        _,i,j,k,l,s=[sum(1<<a for a,t in enumerate(p)if t==b)for b in range(6)]
        if i<j or k<l or min(i,j,k,l)==0:continue
        i|=s;j|=s;k|=s;l|=s
        yield form([i|k,j|k,i|l,j|l,i|j],[i,j,k|l,i|j|k,i|j|l])
