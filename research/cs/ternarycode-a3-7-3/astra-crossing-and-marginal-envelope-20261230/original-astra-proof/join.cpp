#include <bits/stdc++.h>
using namespace std;
using U = __uint128_t;
inline U bit(int i) { return U(1) << i; }
inline int pop(U x) {
  return __builtin_popcountll(x) + __builtin_popcountll(x >> 64);
}
inline int fst(U x) {
  return uint64_t(x) ? __builtin_ctzll(x) : 64 + __builtin_ctzll(x >> 64);
}
constexpr U ALL = (U(1) << 81) - 1;
U ok[81], near2[81];
struct Square {
  U a[4] = {}, h[4];
  int size, id;
};
vector<Square> sq;
void init() {
  for (int i = 0; i < 81; i++)
    for (int j = 0; j < 81; j++) {
      int d = 0;
      for (int k = 1; k < 81; k *= 3)
        d += i / k % 3 != j / k % 3;
      if (d >= 3)
        ok[i] |= bit(j);
      if (d >= 2)
        near2[i] |= bit(j);
    }
  for (int s : {22, 21}) {
    ifstream in("s" + to_string(s), ios::binary);
    while (in.peek() != EOF) {
      Square b;
      b.size = s;
      b.id = in.get();
      for (int j = 0; j < 4; j++) {
        b.h[j] = ALL;
        int n = in.get();
        while (n--) {
          int v = in.get();
          b.a[j] |= bit(v);
          b.h[j] &= near2[v];
        }
      }
      for (int j = 0; j < 4; j++)
        b.h[j] &= ~(b.a[j ^ 1] | b.a[j ^ 2]);
      sq.push_back(b);
    }
  }
}
int cap(U m) {
  int c = 0;
  while (m) {
    int i = fst(m);
    m &= m - 1;
    if (pop(m) < c)
      break;
    c = max(c, 1 + cap(m & ok[i]));
  }
  return c;
}
bool pairtest(const Square &A, const Square &B, U *h) {
  if (((A.a[0] | A.a[2]) & (B.a[0] | B.a[2])) |
      ((A.a[1] | A.a[3]) & (B.a[1] | B.a[3])))
    return false;
  for (int j = 0; j < 8; j++)
    h[j] = A.h[j & 3] & B.h[(j & 1) + (j >> 2) * 2];
  return true;
}
int paircap(U x, U y, int limit = 0) {
  int r = limit;
  while (x) {
    if (pop(x) + pop(y) <= r)
      break;
    int i = fst(x);
    x &= x - 1;
    r = max(r, 1 + paircap(x & ok[i], y & near2[i], r - 1));
  }
  return max(r, cap(y));
}
int faces(U *h, int goal) {
  int best = 100;
  for (int m : {1, 2, 4}) {
    int u = 0;
    for (int k = 0; k < 8; k++)
      if (!(k & m))
        u += paircap(h[k], h[k + m]);
    best = min(best, u);
    if (best < goal)
      break;
  }
  return best;
}
int main() {
  init();
  assert(sq.size() == 677376);
  ifstream reps("reps");
  int ai, ii = -1;
  while (reps >> ai) {
    ++ii;
    auto A = sq[ai], At = A;
    swap(At.a[1], At.a[2]);
    swap(At.h[1], At.h[2]);
    long long ct[8] = {};
    vector<int> B, C;
    int first = ai;
    while (first > 0 && sq[first - 1].size == A.size &&
           sq[first - 1].id == A.id)
      first--;
    for (int i = first; i < (int)sq.size(); i++) {
      auto &X = sq[i];
      U h[8];
      if (!pairtest(A, X, h))
        continue;
      ct[0]++;
      int need = 91 - 2 * A.size - X.size;
      int v = 0;
      for (U m : h)
        v += cap(m);
      if (v < need)
        continue;
      ct[1]++;
      if (faces(h, need) < need)
        continue;
      ct[2]++;
      B.push_back(i);
    }
    // transposition on A means reindexing B gives the same compatibility scan
    // if also permuting A's values only for symmetric A. Use separate C list.
    for (int i = first; i < (int)sq.size(); i++) {
      auto &X = sq[i];
      U h[8];
      if (!pairtest(At, X, h))
        continue;
      int need = 91 - 2 * A.size - X.size;
      int v = 0;
      for (U m : h)
        v += cap(m);
      if (v < need)
        continue;
      if (faces(h, need) >= need)
        C.push_back(i);
    }
    ct[3] = C.size();
    assert(B.empty() || C.empty());
    cout << ii << " " << ai << " " << A.size << " " << A.id;
    for (int j = 0; j < 4; j++)
      cout << " " << ct[j];
    cout << endl;
  }
  assert(ii == 196);
}
