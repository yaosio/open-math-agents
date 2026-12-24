"""Combine previously checked contract indices without rechecking their
proofs. Each input must already have been verified independently.
Use max for lower and min for upper bounds; retain provenance."""
import argparse,json
from checkpoint_merge import read_index,write_index
p=argparse.ArgumentParser();p.add_argument('--output',required=True);p.add_argument('prefixes',nargs='+');a=p.parse_args()
L={};U={}
for s in a.prefixes:
 for q,(v,src) in read_index(s+'-lower.json').items():
  if v>L.get(q,(-1,''))[0]:L[q]=v,src
 for q,(v,src) in read_index(s+'-upper.json').items():
  if v<U.get(q,(999,''))[0]:U[q]=v,src
for q,(v,_) in U.items():assert L.get(q,(-1,''))[0]<=v
write_index(L,a.output+'-lower.json',a.output+'-lower.bin','forward-combined.bin')
write_index(U,a.output+'-upper.json',a.output+'-upper.bin','combined-upper.bin')
print('Merged checked contract indices',a.prefixes,'lower',len(L),'upper',len(U))
