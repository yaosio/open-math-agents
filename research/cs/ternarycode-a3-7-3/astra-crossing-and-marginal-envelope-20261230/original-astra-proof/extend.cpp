#include <bits/stdc++.h>
using namespace std;
using U = __uint128_t;
int d[729][729];
int low(U x) {
  return uint64_t(x) ? __builtin_ctzll(x) : 64 + __builtin_ctzll(x >> 64);
}
int pop(U x) { return __builtin_popcountll(x) + __builtin_popcountll(x >> 64); }
struct Pool {
  U v[3];
};
Pool adj[3][128], edge[3][128];
long long nodes;
vector<int> W[3], picked;
long long counts[40];
int target;
bool place(Pool P, int todo, int cap, int mask, int i = -1, int r = 0,
           int prev = -1, Pool other = {}, bool second = false) {
  nodes++;
  if (!todo) {
    if (second)
      return true;
    counts[target]++;
    return place(other, 64 - target, 18, 7, -1, 0, -1, {}, true);
  }
  if (!r) {
    int n = pop(mask);
    for (int j = 0; j < 3; j++)
      if ((mask >> j) & 1)
        for (int t = cap; t * n >= todo; t--)
          if (t <= todo && (t != cap || j > prev) &&
              place(P, todo, t, mask ^ (1 << j), j, t, j, other, second))
            return true;
    return false;
  }
  U &v = P.v[i];
  if (pop(v) < r)
    return false;
  U u = v;
  for (int j = 1; j < r; j++) {
    U w = u;
    while (w) {
      int a = low(w);
      u ^= U(1) << a;
      w &= ~edge[i][a].v[i];
      w &= u;
    }
    if (!u)
      return false;
  }
  while (u) {
    int a = low(u);
    u &= u - 1;
    v ^= U(1) << a;
    Pool Q;
    for (int k = 0; k < 3; k++)
      Q.v[k] = P.v[k] & edge[i][a].v[k];
    Pool R = {};
    if (!second)
      for (int k = 0; k < 3; k++)
        R.v[k] = other.v[k] & adj[i][a].v[k];
    if (place(Q, todo - 1, cap, mask, i, r - 1, prev, R, second)) {
      picked.push_back(W[i][a]);
      return true;
    }
  }
  return false;
}
void test(vector<int> A, int idx) {
  vector<int> H, X;
  for (int t = 0; t < 729; t++) {
    int m = 7;
    for (int x : A)
      m = min(m, d[x][t]);
    if (m >= 2)
      H.push_back(t);
    if (m >= 3)
      X.push_back(t);
  }
  assert(H.size() == 729 - 13 * A.size());
  assert(X.empty());
  int best = 100000, p = 0;
  for (int q = 1; q < 729; q *= 3) {
    int s[3] = {};
    for (int t : H)
      s[t / q % 3]++;
    int v = s[0] * s[0] + s[1] * s[1] + s[2] * s[2];
    if (v < best) {
      best = v;
      p = q;
    }
  }
  Pool P = {};
  for (auto &v : W)
    v.clear();
  for (int x : H)
    W[x / p % 3].push_back(x);
  for (int i = 0; i < 3; i++) {
    assert(W[i].size() <= 128);
    for (int j = 0; j < int(W[i].size()); j++) {
      P.v[i] |= U(1) << j;
      auto &e = edge[i][j];
      e = {};
      adj[i][j] = {};
      for (int k = 0; k < 3; k++)
        for (int l = 0; l < int(W[k].size()); l++) {
          if (d[W[i][j]][W[k][l]] >= 3)
            e.v[k] |= U(1) << l;
          if (d[W[i][j]][W[k][l]] >= 2)
            adj[i][j].v[k] |= U(1) << l;
        }
    }
  }
  nodes = 0;
  picked.clear();
  bool hit = false;
  for (target = 35; target >= 32; target--) {
    counts[target] = 0;
    hit = place(P, target, 18, 7, -1, 0, -1, P, false);
    cout << counts[target] << " ";
    if (hit || (target == 35 && counts[35]))
      abort();
  }
  if (hit) {
    for (int t : picked)
      cerr << t << " ";
    cerr << endl;
  }
  cout << idx << " " << A.size() << " " << X.size() << " " << p << " " << nodes
       << " " << hit << " " << double(clock()) / CLOCKS_PER_SEC << endl;
}
int main(int argc, char **argv) {
  for (int i = 0; i < 729; i++)
    for (int j = 0; j < 729; j++)
      for (int p = 1; p < 729; p *= 3)
        d[i][j] += i / p % 3 != j / p % 3;
  vector<int> A(36);
  int idx = 0;
  while (cin >> A[0]) {
    for (int i = 1; i < 36; i++)
      cin >> A[i];
    test(A, idx++);
  }
}
