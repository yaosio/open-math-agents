import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
def pack(m):
 n,k,b=map(int,m.group(1,2,3));P=list(map(int,re.findall(r'\d+',m.group(4))))
 assert len(P)==n and n<32 and k<32 and b<64 and all(x<65536 for x in P)
 w=n+(k<<5)+(b<<10)+sum(x<<(16+16*i)for i,x in enumerate(P))
 return str(w)
s=re.sub(r'(def cblock\d+ : List) PackedClaim := \[(.*?)\]',lambda m:m.group(0),s,flags=re.S) if False else s
# Match definition boundaries, preserving the final goal's ordinary claim.
s=re.sub(r'def (cblock\d+) : List PackedClaim := \[(.*?)\](?=\ndef|\n theorem|\Z)',lambda m:'def '+m.group(1)+' : List ℕ := ['+re.sub(r'⟨(\d+),(\d+),(\d+),#\[([^\]]*)\]⟩',pack,m.group(2))+']',s,flags=re.S)
s=s.replace('cTree : LookupTree (List PackedClaim)','cTree : LookupTree (List ℕ)').replace('def C : ClaimLookup := treeBlockLookup','def C : ClaimLookup := packedClaimLookup')
s=s.replace('import LookupTree','import LookupTree\nimport PackedClaimData')
Path(sys.argv[2]).write_text(s)
