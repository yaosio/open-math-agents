"""Offline dominance index for unions of intervals on fixed independent tracks.
A union W is a subset of C iff its interval starts are >=, and ends <= C's.
Index each endpoint threshold as a Python integer bitset over candidate IDs.
"""
def minimal(raw,span,tracks):
 raw=list(raw);N=len(raw);MASK=(1<<span)-1
 # empty track coordinates (start=span,end shifted to 0)
 A=[[[0]*(span+1)for _ in range(2)]for _ in range(tracks)];coord=[]
 # Packed bytearrays avoid quadratic Python big-int OR in bucket creation.
 B=[[[bytearray((N+7)//8)for _ in range(span+1)]for _ in range(2)]for _ in range(tracks)]
 for i,c in enumerate(raw):
  row=[];byte=i>>3;bit=1<<(i&7)
  for t in range(tracks):
   x=(c>>(t*span))&MASK
   if x:
    lo=(x&-x).bit_length()-1;hi=x.bit_length()
    assert x==((1<<(hi-lo))-1)<<lo
   else:lo=span;hi=0
   row.append((lo,hi));B[t][0][lo][byte]|=bit;B[t][1][hi][byte]|=bit
  coord.append(row)
 for t in range(tracks):
  for d in range(2):A[t][d]=[int.from_bytes(x,'little')for x in B[t][d]]
  for k in range(span-1,-1,-1):A[t][0][k]|=A[t][0][k+1]
  for k in range(1,span+1):A[t][1][k]|=A[t][1][k-1]
 out=[]
 for i,row in enumerate(coord):
  lo,hi=row[0];possible=A[0][0][lo]&A[0][1][hi]
  if possible&(possible-1)==0:out.append(raw[i]);continue
  for t in range(1,tracks):
   lo,hi=row[t];possible&=A[t][0][lo]&A[t][1][hi]
   if possible&(possible-1)==0:break
  if possible&(possible-1)==0:out.append(raw[i])
 return out
