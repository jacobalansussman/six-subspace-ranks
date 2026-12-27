"""Exact replay of One-Corner. Run from this directory with assertions enabled."""
from layer import tbl, lift, reconstruct, inner
from templates import corecheck
from ambient import bounds
from rows import unit, shannon, ingleton, rank, dot
from itertools import product
from math import gcd
from collections import Counter
from pathlib import Path
import os, tempfile, subprocess, json

if not __debug__:raise RuntimeError("enable assertions")
def enumerate_rays(A):
    with tempfile.TemporaryDirectory() as tmp:
        token=str(Path(tmp)/'calc')
        subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++17","calc.cpp","-o",token],check=True)
        inp=f'18 {len(A)}\n'+'\n'.join(' '.join(map(str,x))for x in A)
        rows=subprocess.run([token],input=inp,text=True,capture_output=True,check=True).stdout.splitlines()
    return [tuple(map(int,x.split()))for x in rows]

def images(v):
 q=[v[4*i+2:4*i+5]+(v[4*i+1],) for i in (2,1,0,3)]
 for i,j in product(((0,1),(1,0)),repeat=2):
    t=[tuple(q[a][b]for b in j+(2,3))for a in i+(2,3)]
    for T in (t,list(zip(*t))):
        yield (v[0],)+sum(((r[3],)+r[:3]for r in (T[2],T[1],T[0],T[3])),())+(v[-1],)

def basis():
    A=list(map(tuple,json.load(open("facets.json"))))
    assert len(A)==len(set(A))==79 and rank(A)==18
    T=[tbl(unit(18,i)) for i in range(18)]
    assert rank(T)==18
    Z=[t[1:]for t in T]
    S=list(shannon());I=list(ingleton())
    def rest(g):return tuple(dot(g,t)for t in Z)
    tight=[g for g in S if not any(rest(g))]
    assert rank(tight)==45
    E={rest(g)for g in S}
    G={rest(g)for g in I}
    D=list(zip(*(bounds(t)for t in T)))
    assert all(x%2==0 for d in D for x in d)
    D=[tuple(x//2 for x in d)for d in D]
    assert set(A)-(E|G)==set(D[1:]) and D[0] in set(A)&(E|G)
    print("Tight Shannon rank 45. Facets from Shannon, additional grouped Ingleton, and the shared space:",len(set(A)&E),len((set(A)-E)&G),len(set(A)-(E|G)),flush=True)
    X=[[4,3,1,2,2,3,2,2,1,3,2,2,3,6,3,4,3,2],
       [4,2,1,2,1,4,2,2,2,4,2,2,2,6,3,3,3,2],
       [3,2,1,1,2,3,2,2,1,3,2,2,2,5,3,3,3,1]]
    for i,w in enumerate(X,1):
        assert min(dot(w,g) for g in E|G)>=0
        assert [k for k,g in enumerate(D) if dot(w,g)<0]==[i]
    print("Each of the last three bounds is separately necessary.",flush=True)
    return A
def replay():
    A=basis()
    W=json.load(open("lifts.json"))
    assert len(W)==8211
    corecheck(W)
    R=set()
    for w,z in W:
        assert len(w)==18 and len(z)==7 and all(type(x)==int for x in w+z)
        assert min(lift(w,z))>=0 and reconstruct(w)==tbl(w)
        O=set(images(tuple(w)))
        assert tuple(w)==min(O) and R.isdisjoint(O)
        R.update(O)
    assert len(R)==56207 and rank(R)==18
    assert all(min(x)>=0 and gcd(*x)==1 for x in R)
    print("Verified 8211 lifts including 5970 of intermediate rank. All 63 predicted ranks agree.",flush=True)
    assert sum(0<w[-1]<w[0] for w,z in W)==5970
    print("Enumerating the outer cone by exact double description.",flush=True)
    V=enumerate_rays(A)
    assert len(V)==len(R) and set(V)==R
    print("All 56207 rays agree. Primitive d counts",sorted(Counter(x[0]for x in V).items()),flush=True)
    # A facet has 17 independent tight rays. Work modulo 1009 for a lower bound.
    T=[[] for a in A]
    for v in V:
        for j,f in enumerate(A):
            k=dot(v,f)
            assert k>=0
            if k==0 and len(T[j])<17 and rank(T[j]+[v])>len(T[j]):T[j].append(v)
    assert all(len(t)==17 for t in T)
    print("All 79 facets verified. Counts for q=0, intermediate q, q=d",sum(v[-1]==0 for v in V),sum(0<v[-1]<v[0] for v in V),sum(v[-1]==v[0] for v in V))
    print("PASS")
if __name__=="__main__":replay()

