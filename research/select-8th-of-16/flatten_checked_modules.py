"""Build a single-file scratch proof from local research modules.
Strip diagnostics and convert global heartbeat/depth options to local
numeric in-options, as required by the official linter. No theorem is
manufactured: final target still needs proof, statement import & guard."""
import pathlib,re,sys
seen=set();order=[];imports=set();root=pathlib.Path('.')
def source(m):
 p=root/(m.replace('.','/')+'.lean')
 if p.exists():return p
 p=root/'lb-compat'/(m.replace('.','/')+'.lean')
 if p.exists():return p
 return None
def visit(m):
 if m in seen:return
 seen.add(m);p=source(m)
 if not p:
  assert m.startswith(('Mathlib','FormalConjectures','OMAStatements','OMAReductions')),m
  imports.add(m);return
 s=p.read_text()
 for k in re.findall(r'^import\s+(\S+)',s,re.M):visit(k)
 order.append((m,s))
for m in sys.argv[2:]:visit(m)
def transform(s):
 lines=s.splitlines();out=[];opts=[];comments=0
 for line in lines:
  if re.match(r'^import\s+',line):continue
  if re.match(r'^#(print|check|eval|reduce|guard_msgs)\b',line):continue
  q=re.fullmatch(r'set_option\s+([\w.]+)\s+(\S+)\s*',line)
  if q:
   if q[1] in ('maxHeartbeats','maxRecDepth','synthInstance.maxHeartbeats','synthInstance.maxSize'):
    opts=[x for x in opts if x[0]!=q[1]]+[(q[1],q[2])]
   continue
  if comments==0 and opts and re.match(r'^(?:private |protected |local |noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\b',line):
   # Insert before a contiguous attribute statement, and before doc comment if
   # it immediately precedes the declaration.
   j=len(out)
   while j and out[j-1].startswith('@['):j-=1
   if j and out[j-1].rstrip().endswith('-/'):
    k=j-1
    while k>=0 and not out[k].lstrip().startswith('/--'):k-=1
    if k>=0 and not any(re.match(r'^(?:theorem|lemma|def|end|namespace|section)\b',x) for x in out[k:j]):j=k
   out[j:j]=[f'set_option {k} {v} in' for k,v in opts]
  out.append(line)
  comments+=line.count('/-')-line.count('-/')
 return '\n'.join(out)
out=['import '+m for m in sorted(imports)]
for m,s in order:
 # A few imported-proof tactics were made robust to the extra simp
 # lemmas / extra reducibility visible when all files are elaborated together.
 if m=='WeightedRankTwo':
  s=s.replace('simp [term,loseChild,hD]; omega','simp [term,loseChild,hD] <;> omega').replace('simp [term,loseChild,Function.update_of_ne h]; omega','simp [term,loseChild,Function.update_of_ne h] <;> omega')
 if m in ('WordReference','MaskReference'):
  s=s.replace('    rw [hc]\n    simp only [Bool.and_eq_true]', '    try rw [hc]\n    simp only [Bool.and_eq_true]')
 out += ['',f'/- Inlined research module {m}; see repository for sources and credits. -/',transform(s)]
pathlib.Path(sys.argv[1]).write_text('\n'.join(out)+'\n')
print('modules',len(order),'imports',len(imports),'bytes',pathlib.Path(sys.argv[1]).stat().st_size)
