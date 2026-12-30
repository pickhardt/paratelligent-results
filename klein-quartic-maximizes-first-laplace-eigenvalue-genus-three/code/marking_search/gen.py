from classes19 import *
from functools import lru_cache
from pathlib import Path
def generate(ii,X):
 G=graph(X)
 def bit(a,b):return 1<<(1+min(a,b)*64+max(a,b))
 @lru_cache(None)
 def pf(t):
  if not t:return [0]
  a=t[0];r=[]
  for i,b in enumerate(t[1:]):
   if b in G[a]:
    s=bit(a,b)^(i%2)
    r.extend(x^s for x in pf(t[1:i+1]+t[i+2:]))
    if len(r)>2:break
  return r
 piv={};use=[]
 def red(v,u=0):
  while v>1 and v.bit_length() in piv:
   w,m=piv[v.bit_length()];v^=w;u^=m
  return v,u
 for t in C(sorted(G),8):
  m=pf(t)
  if len(m)!=2:continue
  v,u=red(m[0]^m[1]^1,1<<len(use))
  if v:
   use.append(t)
   if v==1:break
   piv[v.bit_length()]=(v,u)
 def ids(m):return [i for i in range(len(use)) if (m>>i)&1]
 path=Path('Klein')/f'Case{ii}.lean'
 def head(ts):return f"""import Pfaffian
namespace Klein.Pf.C{ii}
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def g : List Nat := {X}
def ts : List (List Nat) := {list(map(list,ts))}
"""
 if ii>=7:
  sel=[use[i] for i in ids(u)]
  path.write_text(head(sel)+f"""theorem excluded : ∀ s, ¬ RankSix g s :=
  reject ts {list(range(len(sel)))} (by decide +kernel) (by decide +kernel)
#print axioms excluded
end Klein.Pf.C{ii}
""")
  print(ii,len(sel));return
 pot={X[0]:0};q=[X[0]];flip=None
 for i in q:
  for j in sorted(G[i]):
   if j not in pot:pot[j]=pot[i]^bit(i,j);q.append(j)
   cycle=pot[i]^pot[j]^bit(i,j)
   if cycle.bit_count()%2:flip=cycle
 pot={i:r^(flip if r.bit_count()%2 else 0) for i,r in pot.items()}
 def witness(i,j):
  if j not in G[i]:return []
  a,b=red(pot[i]^pot[j]^flip^bit(i,j));assert a<=1
  return ids(b)
 def fun(n,x):return f'def {n} : Nat → {x} \n'
 txt=head(use)+fun('p','Nat')+''.join(f'  | {i} => {v}\n' for i,v in pot.items())+'  | _ => 0\n'
 txt+=f'def f : Nat := {flip}\n'
 for i in X:
  txt+=fun('w'+str(i),'List Nat')+''.join(f'  | {j} => {witness(i,j)}\n' for j in sorted(G[i]))+'  | _ => []\n'
 txt+=fun('w','Nat → List Nat')+''.join(f'  | {i} => w{i}\n' for i in X)+'  | _ => fun _ => []\n'
 txt+=f"""theorem rigid : UniqueSigns g :=
  unique ts p f w (by decide +kernel) (by decide +kernel)
#print axioms rigid
end Klein.Pf.C{ii}
"""
 path.write_text(txt)
 print(ii,len(use))
F=[8*p+x for p in range(1,8) for x in range(1,8) if not ip(8*p,x)]
for ii in [7,8]:generate(ii,sorted(classes[ii][0]))
for ii,omit in enumerate([(10,17),(10,20),(10,12)]):generate(ii,sorted(set(F)-set(omit)))
