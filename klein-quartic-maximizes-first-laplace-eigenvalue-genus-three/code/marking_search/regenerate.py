"""Regenerate certificates in a temporary directory and compare every declaration."""
from pathlib import Path
import subprocess as sp, tempfile, sys, shutil, ast
from collections import Counter
assert __debug__
root=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as temp:
 p=Path(temp)
 (p/'Klein').mkdir()
 for f in root.iterdir():
  if f.is_file():shutil.copy(f,p/f.name)
 def run(*args):return sp.check_output(args,cwd=p,text=True)
 leaves=[]
 for idx,(prog,extra) in enumerate([('find19',[8,10,12]),('find19',[24,27,28]),('find19cap',[24,27]),('find19cap',[24,31])],1):
  if not (p/prog).exists():run('c++','-std=c++17','-O3',prog+'.cpp','-o',prog)
  s=run('./'+prog,*map(str,[1,2,3,4,5,6]+extra))
  (p/f'out{idx}').write_text(s)
  rows=[tuple(sorted(map(int,l.split()))) for l in s.splitlines() if len(l.split())==19]
  assert len(rows)==[816,24,16,304][idx-1]
  print('Seed',extra,'rows',len(rows))
  leaves.extend(rows)
 for f in ['gen.py','leaves.py']:run(sys.executable,f)
 actual=[]
 for f in sorted((p/'Klein').glob('*.lean')):
  assert f.read_bytes()==(root.parents[1]/'lean'/'Klein'/f.name).read_bytes(),f
  if f.stem.startswith('Leaves'):
   for line in f.read_text().splitlines():
    if line.startswith('def block'):
     actual.extend(tuple(sorted(t)) for t in ast.literal_eval(line.split(':=')[1]))
 assert Counter(leaves)==Counter(actual)
 assert len(set(leaves))==1158
 print(len(leaves),'rows;',len(set(leaves)),'distinct. All five case files and six leaf files match.')
