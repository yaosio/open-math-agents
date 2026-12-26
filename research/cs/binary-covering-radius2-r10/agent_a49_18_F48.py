from itertools import product
V=[]
for a,b,u,v in product(range(-12,13,2),range(-6,7,2),range(-20,21,2),range(-12,13,2)):
    if (a+b)%4!=2 or (a-b)%4!=2 or (u+v)%4 or (u-v)%4:continue
    if max(abs(a+b)+abs(u+v-1),abs(a-b)+abs(u-v-1))>13:continue
    if abs(a*v+b*(u-1))>2:continue
    V.append((a,b,u,v))
assert len(V)==86
assert all(u%4==0 and v==0 for a,b,u,v in V if b==0)
assert all(u%4==2 for a,b,u,v in V if abs(b)==4)
assert all(abs(a)==abs(u)==abs(v)==4 for a,b,u,v in V if abs(b)==6 and u%4==0)
print('86 types; all necessary assertions passed')
