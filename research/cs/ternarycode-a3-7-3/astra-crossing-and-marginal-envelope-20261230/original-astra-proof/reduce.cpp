#include <bits/stdc++.h>
using namespace std;
int main() {
  vector<array<int, 243>> G;
  array<int, 5> p = {1, 3, 9, 27, 81};
  do {
    for (int b = 0; b < 32; b++) {
      array<int, 243> m;
      for (int i = 0; i < 243; i++) {
        int x = 0;
        for (int j = 0; j < 5; j++)
          x = x * 3 + i / p[j] % 3 * (1 + ((b >> j) & 1)) % 3;
        m[i] = x;
      }
      G.push_back(m);
    }
  } while (next_permutation(p.begin(), p.end()));
  int dif[243][243] = {};
  for (int i = 0; i < 243; i++)
    for (int j = 0; j < 243; j++)
      for (int q = 1; q < 243; q *= 3)
        dif[i][j] += q * ((i / q % 3 + 3 - j / q % 3) % 3);
  set<array<int, 12>> seen;
  array<int, 12> A;
  while (cin >> A[0]) {
    for (int i = 1; i < 12; i++)
      cin >> A[i];
    array<int, 12> best;
    best.fill(243);
    for (int a : A) {
      array<int, 12> B;
      for (int i = 0; i < 12; i++)
        B[i] = dif[A[i]][a];
      for (auto &g : G) {
        array<int, 12> C;
        for (int i = 0; i < 12; i++)
          C[i] = g[B[i]];
        sort(C.begin(), C.end());
        best = min(best, C);
      }
    }
    if (seen.insert(best).second) {
      for (int x : best)
        cout << x << " ";
      cout << endl;
    }
  }
}
