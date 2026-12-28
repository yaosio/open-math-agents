"""Local-only replay of modulus closure with data proofs split into small modules."""
from pathlib import Path
import re
p=Path('intcomplexity/lean/prepared243-modules')
s=(p/'Prepared243Common.lean').read_text()
a=s.index('def v0 :');b=s.index('set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\ndef gd0');c=s.index('set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\ndef pd0');d=s.index('lemma checked_raw_zero');e=s.index('lemma masked_low')
(p/'PreparedCore.lean').write_text(s[:a]+'end PackedPeriodic\n')
names=['PreparedCore']
def emit(name,content):
 (p/(name+'.lean')).write_text('import '+names[-1]+'\nnamespace PackedPeriodic\nopen PackedBounds CyclicThree GroupedMod PeriodicMasked\n'+content+'\nend PackedPeriodic\n')
 names.append(name)
def split(text,pat,step,prefix):
 loc=[m.start() for m in re.finditer(pat,text,re.M)]
 assert loc[0]==0,(prefix,repr(text[:100]))
 loc.append(len(text))
 for j in range(0,len(loc)-1,step):
  emit(prefix+str(j//step),text[loc[j]:loc[min(j+step,len(loc)-1)]])
split(s[a:b],r'^def v\d+ :',240,'PreparedVec')
split(s[b:c],r'^set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\ndef gd\d+ :',16,'PreparedGroup')
split(s[c:d],r'^set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\ndef pd\d+ :',16,'PreparedProj')
# strip leading/trailing blanks, keep actual declarations grouped with preceding option
txt=s[d:e].strip()+'\n'
# prefix checked_raw_zero has no scoped options; req/meq have one each; peq no option
loc=[0]+[m.start() for m in re.finditer(r'(?m)^set_option maxRecDepth 24000 in\nlemma (?:req|meq)\d+ :|^lemma peq\d+ :',txt)]+[len(txt)]
for j in range(0,len(loc)-1,32):emit('PreparedEq'+str(j//32),txt[loc[j]:loc[min(j+32,len(loc)-1)]])
# final common name differs from source to preserve generator input
last='import '+names[-1]+'\nnamespace PackedPeriodic\nopen PackedBounds CyclicThree GroupedMod PeriodicMasked\n'+s[e:]
(p/'Prepared243CommonSplit.lean').write_text(last)
names.append('Prepared243CommonSplit')
for j in range(6):
 f=p/f'Prepared243Part{j}.lean'; f.write_text(f.read_text().replace('import Prepared243Common\n','import Prepared243CommonSplit\n'))
(p/'build-list.txt').write_text('\n'.join(names+[f'Prepared243Part{j}' for j in range(6)])+'\n')
print('modules',len(names),names)
