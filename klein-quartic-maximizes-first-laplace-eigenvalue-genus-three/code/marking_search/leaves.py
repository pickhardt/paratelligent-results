from classes19 import *
from pathlib import Path
flags=[8*p+x for p in range(1,8) for x in range(1,8) if not ip(8*p,x)]
targets=[sorted(set(flags)-set(d)) for d in [(10,17),(10,20),(10,12)]]+[sorted(classes[ii][0]) for ii in [7,8]]
hs=[(graph(g),labels(graph(g))) for g in targets]
groups=[[] for _ in range(6)]
for G,A,L in classes:
 for leaf in L:
  g=graph(leaf)
  seven=next((v for v in independent(g) if len(v)==7),None)
  if seven:
   groups[5].append(list(seven)+sorted(set(g)-set(seven)));continue
  for i,(h,b) in enumerate(hs):
   m=iso(h,g,b,labels(g))
   if m:
    groups[i].append([m[x] for x in targets[i]]);break
  else:raise AssertionError
print("distinct",len({tuple(sorted(v)) for l in groups for v in l}));assert sum(map(len,groups))==1160
for k,l in enumerate(groups):
 i=[0,1,2,7,8,9][k]
 header='import Leaf\n'+(f'import Case{i}\n' if i!=9 else '')+'namespace Klein.Pf\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536\n'
 name='[]' if i==9 else f'C{i}.g'
 print(i,len(l))
 lines=[]
 for j in range(0,len(l),32):
  b=f'block{i}_{j}'
  lines.append(f'def {b} : List (List Nat) := {l[j:j+32]}\ntheorem {b}_ok : Checked {name} {b} = true := by decide +kernel\n')
 s=header+''.join(lines)
 blocks=[f'block{i}_{j}' for j in range(0,len(l),32)]
 s+=f'def leaves{i} := ' + ' ++ '.join(blocks)+'\n'
 z=blocks[0]+"_ok"
 for b in blocks[1:]:z="(join "+z+" "+b+"_ok)"
 s+=f"theorem leaves{i}_ok : Checked {name} leaves{i} = true := {z}\n"
 Path(f'Klein/Leaves{i}.lean').write_text(s+'end Klein.Pf\n')
