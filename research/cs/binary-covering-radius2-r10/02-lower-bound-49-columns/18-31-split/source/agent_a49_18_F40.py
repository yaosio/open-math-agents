from itertools import product
V=[]
for a,b,u,v in product(range(-14,15,2),range(-4,5,2),range(-18,19,2),range(-14,15,2)):
    x,y=a+b,a-b;z,w=u+v,u-v
    if x%4!=2 or y%4!=2 or z%4 or w%4:continue
    if max(abs(x)+abs(z-1),abs(y)+abs(w-1))>13:continue
    if max(abs(x*z),abs(y*w))>40:continue
    E=a*v+b*(u-1)
    if abs(E)>8:continue
    V.append((a,b,u,v,E))
assert len(V)==202
assert all(abs(E)==4 for a,b,u,v,E in V if abs(b)==4 and u%4==0)
assert all(abs(E) in (0,8) for a,b,u,v,E in V if abs(b)==4 and u%4==2)
print('202 types; |b|4,u=0 mod4 always |Ehat|4')
