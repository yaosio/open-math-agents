"""Small independent sanity check of the closed-form theorem versus the trellis."""
from free_distance import free_distance
from itertools import combinations

def bad(n, exps):
    a,b,c,d=sorted(exps)
    return b-a==n and d-c==n and c-a>=2*n and (c-a)%n==0

if __name__=='__main__':
    total=exceptional=0
    for n in range(1,8):
        for ss in combinations(range(11),4):
            expected=4 if bad(n,ss) else 6
            measured=free_distance([1+(1<<n),sum(1<<i for i in ss)])['minimum']
            assert measured==expected,(n,ss,measured)
            total+=1
            exceptional+=expected==4
    print(total,'small cases;',exceptional,'exceptional; all match')
