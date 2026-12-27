from layer import *
from exact import DD,unit
from functools import lru_cache
def test(t):
 a,b,c,d,i,j,k,l,m=t
 r=((a,b),(c,d))
 yield from tests(four(core(r,m,(i,j),(k,l))))
def gens():
 return sorted(DD(list(zip(*(test(unit(9,i)) for i in range(9)))),9))
def coords(w,z):
 N,b0,b1,e0,e1,x,y=z
 r=inner(w)[4]
 return (r[0][0],r[0][1],r[1][0],r[1][1],b0,b1,e0,e1,N)

# Single cells, two cells of a single row or column, three cells, all
# four cells of rank one or two, and four expansions with one margin doubled.
def templates():
    G=set()
    for h in product((0,1),repeat=4):
        a,b,c,d=h
        if not any(h) or (sum(h)==2 and (a*d or b*c)):continue
        margins=(max(a,b),max(c,d),max(a,c),max(b,d))
        if a*d!=b*c or not (a*d or b*c):
            if a*d+b*c: n=2
            else:n=1
            G.add(h+margins+(n,))
        else:
            G.update([h+margins+(1,),h+margins+(2,)])
            for i in range(4):
                G.add(h+tuple(1+int(i==j)for j in range(4))+(2,))
    return sorted(G)
@lru_cache(None)
def decomp(t):
    if not any(t):return ()
    if min(t)<0 or min(test(t))<0:return None
    for i,g in enumerate(templates_cached):
        q=decomp(tuple(x-y for x,y in zip(t,g)))
        if q is not None:return (i,)+q
    return None
templates_cached=templates()
def corecheck(W):
    G=templates_cached
    assert G==gens() and len(G)==18
    T={coords(w,z)for w,z in W}
    for t in T:
        inds=decomp(t)
        assert inds!=None and t==tuple(sum(G[j][i]for j in inds)for i in range(9))
    print("Two-by-two core. Verified 18 templates and",len(T),"integral decompositions.")

