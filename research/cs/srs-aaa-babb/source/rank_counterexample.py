"""Independent replay of a rank-falsifying single 0-edge in G16.
Not a cyclic loop, and not a disproof of termination."""
W=['0','0001','11102','202021','0010012','0011021102','11020212021','202100120012','121102001102','22021001102021','1211020210012','2202100121102','1211022021','22021012','12102','221','2']
start=[0,0,1,0,1,0,1,2,1,1,1,1,1,1,1,2]
end=[0,0,1,0,1,1,0,1,1,0,1,1,0,1,1,0]
def image(w,s,extra=0):
 z=s;out=''
 for b in map(int,w):
  if b==2:z=(z+1)%3
  else:
   a=(b-z)%3+extra;extra=0;out+='0'*a+str(b+1);z=0
 return out,z
for i in range(16):
 out,t=image(W[i],start[i],3 if i==0 else 0)
 assert (out,t)==(W[i+1],end[i]),(i,out,t,W[i+1],end[i])
 assert W[i+1]!=''
assert set(W[-1])=={'2'}
i=next(j for j,(x,y) in enumerate(zip(start,end)) if x!=y)
t=0 if i<2 else 1 if i%2==0 else 0
assert end[i]!=t and start[i]==t
print('exact 16-level 0-edge; first differing digit',i,'from',start[i],'to',end[i],'preferred',t)
print('source',''.join(map(str,start)),'target',''.join(map(str,end)))
print('NOT a cycle')
W2=['0','1','02','001','1102','2021','012','102','21','2']
s2=[0,0,1,0,1,1,0,1,0]
t2=[0,0,1,0,1,0,1,1,0]
for i in range(9):
 assert image(W2[i],s2[i])==(W2[i+1],t2[i])
# Extend by processing the terminal single 2; subsequent levels have empty
# emitted words and hence identical arbitrary digits. This is an actual G16 edge.
s2 += [0]+[0]*6
t2 += [1]+[0]*6
assert len(s2)==len(t2)==16
assert next(j for j,(x,y) in enumerate(zip(s2,t2)) if x!=y)==5
assert s2[:5]==start[:5] and t2[:5]==end[:5]
assert (s2[5],t2[5])==(end[5],start[5])
print('opposite first difference at identical prefix and depth:', ''.join(map(str,s2)),'->',''.join(map(str,t2)))
print('No strict total digit order depending only on prefix can orient both edges.')
