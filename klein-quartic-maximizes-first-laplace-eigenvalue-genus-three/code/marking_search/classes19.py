from itertools import combinations as C
from collections import Counter
def ip(a,b):return (((a>>3)&b)^((b>>3)&a)).bit_count()%2
def graph(X):return {a:{b for b in X if ip(a,b)} for a in X}
def labels(G):
 col={a:len(G[a]) for a in G}
 for _ in range(3):col={a:hash((col[a],tuple(sorted(col[b] for b in G[a])))) for a in G}
 return col
def iso(G,H,A,B):
 c=Counter(A.values()); order=sorted(G,key=lambda a:c[A[a]])
 f={}
 def rec():
  if len(f)==len(G):return True
  x=order[len(f)]
  for y in H:
   if A[x]!=B[y] or y in f.values() or any((z in G[x])!=(f[z] in H[y]) for z in f):continue
   f[x]=y
   if rec():return True
   del f[x]
  return False
 return f if rec() else None
def independent(G,T=(),V=None):
 if V is None:V=sorted(G)
 if len(T)>=6:yield T
 for i,x in enumerate(V):
  yield from independent(G,T+(x,),[v for v in V[i+1:] if v not in G[x]])
classes=[]
for i in range(1,5):
 for line in open(f'out{i}'):
  X=list(map(int,line.split()))
  if len(X)!=19: continue
  G=graph(X); A=labels(G)
  for H,B,group in classes:
   if Counter(A.values())==Counter(B.values()) and iso(G,H,A,B):group.append(X);break
  else:classes.append((G,A,[X]))
print('classes',len(classes))
for i,(G,A,L) in enumerate(classes):
 ind=list(independent(G))
 if max(map(len,ind))==7:continue
 I=list(map(set,ind))
 mx=max(min(len(J.intersection(B)) for J in I) for B in C(G,4))
 print(i,len(L),len(ind),mx,sorted(G),sorted(len(G[a]) for a in G))
