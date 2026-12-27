from verify_astra_cap3_rank0 import rm
rows=[]
for m in range(-1,4):
 for k in range(1024):
  n1=195+32*m+3*k;n3=545-48*m-3*k;n5=283+16*m-k
  if min(n1,n3,n5)<0:continue
  assert n1+n3+n5+k==1023 and 25+n1-3*n3+5*n5-7*k==256*m
  assert 625+n1+9*n3+25*n5+49*k==12800
  v=202**2+484*n1+36*n3+676*n5+5476*k
  D,rem=divmod(v-202*1024,2048);R=n1+k+1
  if rem or not 0<=D<=101 or D%3!=2 or not rm(R,10):continue
  if 0<R<256 and 256-R<16:continue
  rows.append((D,R,k,m))
assert set(rows)=={(77,192,7,-1),(89,224,7,0),(89,240,3,1),(95,264,1,2),(101,224,15,-1),(101,240,11,0),(101,256,7,1),(101,272,3,2)}
print('PASS exact eight rank2 spectra')
