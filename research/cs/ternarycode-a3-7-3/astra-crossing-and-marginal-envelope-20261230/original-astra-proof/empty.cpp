#include <bits/stdc++.h>
using namespace std;
using M = bitset<243>;
M far3[243], far2[243], avoid[15];
int lengthB;
int a[18], b[18], c[19], s, idx, small;
long long nb, nc, nodes;
void finish(M v, int r) {
  if (!r) {
    nc++;
    vector<int> z;
    for (int i = 0; i < s; i++)
      z.push_back(a[i]);
    for (int i = 0; i < lengthB; i++)
      z.push_back(243 + b[i]);
    for (int i = 1; i <= 36 - s - lengthB; i++)
      z.push_back(486 + c[i]);
    assert(z.size() == 36);
    for (int i : z)
      for (int j : z)
        if (i != j)
          assert((i / 243 == j / 243 ? far3 : far2)[i % 243][j % 243]);
    for (int i : z)
      cout << i << " ";
    cout << "\n";
    return;
  }
  if (v.count() < r)
    return;
  M u = v;
  for (int k = 1; k < r; k++) {
    M w = u;
    while (w.any()) {
      int i = w._Find_first();
      u.reset(i);
      w &= ~far3[i];
      w.reset(i);
    }
    if (u.none())
      return;
  }
  while (u.any()) {
    int i = u._Find_first();
    u.reset(i);
    v.reset(i);
    c[r] = i;
    finish(v & far3[i], r - 1);
  }
}
void go(M v, M t, int r, int k) {
  nodes++;
  if (!r) {
    lengthB = k;
    nb++;
    if (small) {
      for (int j = 0; j < 15; j++) {
        finish(t & avoid[j], 36 - s - k);
      }
    } else
      finish(t, 36 - s - k);
    return;
  }
  if (v.count() < r)
    return;
  M u = v;
  for (int l = 1; l < r; l++) {
    M w = u;
    while (w.any()) {
      int i = w._Find_first();
      u.reset(i);
      w &= ~far3[i];
      w.reset(i);
    }
    if (u.none())
      return;
  }
  while (u.any()) {
    int i = u._Find_first();
    u.reset(i);
    v.reset(i);
    b[r - 1] = i;
    go(v & far3[i], t & far2[i], r - 1, k);
  }
}
int main(int argc, char **argv) {
  for (int i = 0; i < 243; i++)
    for (int j = 0; j < 243; j++) {
      int d = 0;
      for (int p = 1; p < 243; p *= 3)
        d += i / p % 3 != j / p % 3;
      far3[i][j] = d >= 3;
      far2[i][j] = d >= 2;
    }
  for (int j = 0, p = 1; j < 5; j++, p *= 3)
    for (int k = 0; k < 3; k++)
      for (int i = 0; i < 243; i++)
        avoid[3 * j + k][i] = i / p % 3 != k;
  small = atoi(argv[1]);
  for (s = atoi(argv[2]); s >= atoi(argv[3]); s--) {
    ifstream f((small ? "seed" : "axis") + to_string(s));
    int n, l, m;
    f >> n >> l >> m;
    assert(f);
    for (idx = 0; idx < n; idx++) {
      M v;
      v.set();
      f >> l;
      assert(l == s);
      for (int i = 0; i < s; i++) {
        f >> a[i];
        v &= far2[a[i]];
      }

      nb = nc = nodes = 0;
      for (int k = small ? 27 - s : (37 - s) / 2;
           k <= (small ? min(33 - s, s) : 18); k++)
        go(v, v, k, k);
      cerr << s << " " << idx << " " << nodes << " " << nb << " " << nc << " "
           << double(clock()) / CLOCKS_PER_SEC << endl;
    }
  }
}
