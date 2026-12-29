"""All symmetric F2 principal determinants by involution recurrence, O(m*2^m)."""
from ribbon_twins import rank
import random,time
class Principal:
    def __init__(self,R):
        self.R=R;n=len(R);self.dense=n<=20
        if self.dense:self.dp=bytearray([2])*(1<<n);self.dp[0]=1
        else:self.dp={0:1}
    def __call__(self,s):
        dp=self.dp
        if self.dense:v=dp[s]
        else:v=dp.get(s,2)
        if v!=2:return v
        i=s&-s;r=self.R[i.bit_length()-1];t=s^i
        v=self(t) if r&i else 0
        e=r&t
        while e:
            j=e&-e;e^=j;v^=self(t^j)
        dp[s]=v;return v
if __name__=='__main__':
    rng=random.Random(124);nchecks=0;t=time.monotonic()
    for n in range(1,12):
        for _ in range(50):
            R=[0]*n
            for i in range(n):
                for j in range(i+1):
                    if rng.randrange(2):R[i]|=1<<j;R[j]|=1<<i
            P=Principal(R)
            for s in range(1<<n):assert P(s)==(rank(R,s)==s.bit_count());nchecks+=1
    print(nchecks,'determinant identities checked',time.monotonic()-t,'sec')
