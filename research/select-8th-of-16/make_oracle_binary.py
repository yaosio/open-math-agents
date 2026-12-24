"""Convert public groundtruth_table.tsv.xz into a compact fixed-record file.
No claims of truth beyond the source. Verify all records on loading.
"""
import lzma,struct,sys
path='upstream-cremer/data/groundtruth_table.tsv.xz'
out='oracle.bin'
nrows=0
with lzma.open(path,'rt') as f,open(out,'wb') as g:
 for line in f:
  n,k,v,ss,_,__,kind,*_=line.rstrip().split('\t')
  if kind!='exact':continue
  n,k,v=map(int,(n,k,v));P=tuple(int(s,16) for s in ss.split(','))
  assert len(P)==n
  g.write(struct.pack('<BBB12H',n,k,v,*P,*([0]*(12-n))))
  nrows+=1
print('records',nrows)
