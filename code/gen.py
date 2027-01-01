from pathlib import Path
from hashlib import sha256
import os,sys,subprocess,time
seeds=[208351351,648847665,881772167,365453041,675821069,219798870]
ids={'ins':'05','del':'06A','half':'06B','mix':'07','big':'08A','pair':'12','warm':'warm'}
def run(g):
 while not Path('meta/'+g+'.normal').is_file():
  if Path('logs/norm.exit').exists():raise RuntimeError(g)
  time.sleep(5)
 n=int(Path('meta/'+g+'.normal').read_text().split()[1])
 for si,seed in enumerate(seeds):
  subdir=Path('data')/g/str(si)
  if (subdir/'SHA256').is_file():continue
  subdir.mkdir(exist_ok=True,parents=True)
  pairs=[]
  for op,num in ids.items():
   for den in (1000,10000,100,10):
    for tag in ('type','id','check'):
     key=f'topk14/v1/{g}/{seed}/{num}/{den}-{tag}';r=int.from_bytes(sha256(key.encode()).digest()[:8],'big')
     pairs.append(f'{op}-{den}-{tag} {r}')
  s='\n'.join(pairs)+'\n'
  (subdir/'seeds.txt').write_text(s)
  a=subprocess.run(['bin/generate',g,str(n),str(si),str(seed)],text=True,input=s,stdout=subprocess.PIPE,check=True)
  (subdir/'inputs.csv').write_text(a.stdout)
  sha=''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p}\n' for p in sorted(subdir.rglob('*')) if p.is_file() and p.name!='SHA256')
  (subdir/'SHA256.tmp').write_text(sha);(subdir/'SHA256.tmp').rename(subdir/'SHA256')
  print(g,si,n,len(sha.splitlines()),flush=True)
if __name__=='__main__':
 for name in sys.argv[1:] or 'USA CTR NY LKS W E CAL NE NW FLA COL BAY'.split():run(name)
