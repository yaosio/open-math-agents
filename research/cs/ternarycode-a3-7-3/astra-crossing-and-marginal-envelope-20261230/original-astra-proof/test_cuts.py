"""Check the adapter against direct arithmetic on synthetic threshold tables.

Synthetic inputs test only the clauses added here. They do not describe codes.
"""
from itertools import combinations, product
from random import Random
from cuts import add_cuts


class Mock:
    def __init__(self):
        self.bits = [False]
        self.clauses = []

    def var(self, value=False):
        self.bits.append(value)
        return len(self.bits) - 1

    def add(self, *clause):
        self.clauses.append(clause)

    def merge_unary(self, left, right, cap):
        n = sum(self.bits[j] for j in left + right)
        return [self.var(n >= k) for k in range(1, cap+1)]

    def accepts(self, flags):
        for j in flags:
            self.bits[j] = False
        for j in flags:
            self.bits[j] = True
            if all(any(self.bits[abs(t)] == (t > 0) for t in clause) for clause in self.clauses):
                return True
            self.bits[j] = False
        return False


R = Random(71)
keys = [(T, y) for T in combinations(range(7),3) for y in product(range(3), repeat=3)]
for trial in range(32):
    n = [[34, 33, 33] for _ in range(7)]
    if trial % 2:
        n = [[(m := R.randrange(34,39)), 33, 67-m] for _ in range(7)]
    t = dict.fromkeys(keys,4)
    for _ in range(R.randrange(0,64)):
        T,y = R.choice(keys)
        t[T, (0,0,0)] = R.randrange(5,9)
    if trial % 7 == 0:
        t[keys[0]]=0
    if trial % 11 == 0:
        t[keys[-1]]=9
    q = [[0]*3 for _ in range(7)]
    ok = max(t.values())<=8
    for (T,y),v in t.items():
        for i,a in zip(T,y):
            q[i][a]+=max(0,v-4)
            ok &= bool(v or n[i][a]<36)
    for weighted,published in product((False,True),repeat=2):
        c=Mock()
        occ={k:[c.var(v>=h) for h in range(1,10)] for k,v in t.items()}
        for i in range(7):
            for a in range(3):
                occ[(i,),(a,)]=[c.var(n[i][a]>=h) for h in range(1,39)]
        flags=add_cuts(c,occ,weighted=weighted,published=published)
        bad=sum(any(n[i][a]>=34 and q[i][a] < (n[i][a]-33 if weighted else 1)
                    for a in range(3)) for i in range(7))
        assert c.accepts(flags)==(bad<=1 and (ok or not published))
print("128 adapter tests passed")
