from itertools import combinations,product,permutations
import json
from collections import Counter
B=(0,1,2)
M=[s for s in range(1,64)if (s&7).bit_count()<=1 and (s>>3).bit_count()>=2]
def table(w):
 d=w[0]
 return tuple(min(3,s.bit_count())*d if s not in M else d*(1+(s&7).bit_count())+w[M.index(s)+1]for s in range(64))
def sub(t):
 return [tuple(v)for i in range(len(t)+1)for v in combinations(t,i)]
def bar(i):return tuple(j for j in B if i!=j)
def sm(a,S):return sum(a[i]for i in S)
def conditions(w):
 h=table(w);d=h[1];n=h[56]
 a=[n+d-h[56|1<<i]for i in B];c=[n-h[56^(8<<i)]for i in B]
 r=[[h[(56^(8<<j))|1<<i]-n+c[j]-d+a[i] for j in B]for i in B]
 yield d
 for u in (a,c):
    yield n-sum(u)
    for i in B:
        yield u[i]
        yield n-d-sm(u,bar(i))
        yield 2*d-n+u[i]
 for i,j in product(B,repeat=2):
    t=r[i][j]
    yield t;yield a[i]-t;yield c[j]-t
 for I,J,k in [(B,B,0)]+[(bar(i),bar(j),d)for i,j in product(B,repeat=2)]:
    for U,V in product(sub(I),sub(J)):
        yield n-k-sm(a,U)-sm(c,V)+sum(r[i][j]for i,j in product(U,V))
