#include <bits/stdc++.h>
using namespace std;
using Mask = bitset<243>;
struct Split {
  int size;
  vector<int> core, wing;
};
int diff5[243][243];
int main(int argc, char **argv) {
  vector<Split> input;
  for (int i = 0; i < 243; i++)
    for (int j = 0; j < 243; j++)
      for (int p = 1; p < 243; p *= 3)
        diff5[i][j] += p * ((i / p % 3 + 3 - j / p % 3) % 3);
  for (string line; getline(cin, line);) {
    istringstream in(line);
    vector<int> A;
    int x;
    while (in >> x)
      A.push_back(x);
    for (int p = 1; p < 729; p *= 3)
      for (int a = 0; a < 3; a++) {
        Split z;
        z.size = A.size();
        for (int x : A)
          (x / p % 3 == a ? z.core : z.wing)
              .push_back(x % p + p * (x / (3 * p)));
        if (z.core.size())
          input.push_back(z);
      }
  }
  // Root the target at every possible core point. The source root will be
  // fixed.
  using Key = array<unsigned char, 13>;
  map<Key, vector<pair<Mask, int>>> index;
  for (auto &s : input)
    for (int b : s.core) {
      Key k;
      k.fill(255);
      assert(s.core.size() <= 13);
      for (int i = 0; i < (int)s.core.size(); i++)
        k[i] = diff5[s.core[i]][b];
      sort(k.begin(), k.end());
      Mask m;
      for (int x : s.wing)
        m.set(diff5[x][b]);
      index[k].emplace_back(m, s.size);
    }
  array<int, 5> perm = {1, 3, 9, 27, 81};
  vector<array<int, 243>> G;
  do {
    for (int sign = 0; sign < 32; sign++) {
      array<int, 243> g;
      for (int x = 0; x < 243; x++) {
        int y = 0;
        for (int j = 0; j < 5; j++)
          y = 3 * y + (x / perm[j] % 3) * (1 + (sign >> j & 1)) % 3;
        g[x] = y;
      }
      G.push_back(g);
    }
  } while (next_permutation(perm.begin(), perm.end()));
  map<tuple<int, int, int>, array<long long, 37>> results;
  for (auto &s : input) {
    int a = s.core[0];
    for (auto &g : G) {
      Key k;
      k.fill(255);
      for (int i = 0; i < (int)s.core.size(); i++)
        k[i] = g[diff5[s.core[i]][a]];
      sort(k.begin(), k.end());
      auto it = index.find(k);
      if (it == index.end())
        continue;
      Mask m;
      for (int x : s.wing)
        m.set(g[diff5[x][a]]);
      for (auto &[n, t] : it->second)
        results[{s.size, t, s.core.size()}][(m & n).count()]++;
    }
  }
  long long sum = 0, hits = 0;
  for (auto &[k, c] : results) {
    auto [a, b, r] = k;
    cout << a << " " << b << " " << r << " "
         << find_if(c.begin(), c.end(), [](auto v) { return v > 0; }) -
                c.begin()
         << " " << accumulate(c.begin(), c.end(), 0LL) << " " << c[0] << "\n";
    sum += accumulate(c.begin(), c.end(), 0LL);
    hits += c[0];
  }
  cout << "total " << sum << " disjoint " << hits << endl;
  if (argc == 1)
    assert(sum > 0 && !hits);
  else
    assert(hits > 0);
}
