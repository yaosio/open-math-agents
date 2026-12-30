#include <bits/stdc++.h>
using namespace std;
using M = bitset<243>;
M far3[243], far2[243];
int A[12], mc[15], mp[90], one[243][5], two[243][10];
long long nb, nc;
bool add(int x) {
  for (int j : one[x])
    if (mc[j] >= 4)
      return false;
  for (int j : two[x])
    if (mp[j] >= 4)
      return false;
  for (int j : one[x])
    mc[j]++;
  for (int j : two[x])
    mp[j]++;
  return true;
}
int n;

using U = __uint128_t;
U ok[81], adj[81], pool[6];
inline int low(U x) {
  return uint64_t(x) ? __builtin_ctzll(x) : 64 + __builtin_ctzll(x >> 64);
}
inline int pop(U x) {
  return __builtin_popcountll(x) + __builtin_popcountll(x >> 64);
}

int sel[6][4], t[6], singles[2][15];
int order[6], over, budget;

// Rows 1 and 2 have addresses a/3 and columns a%3. Commit a
// whole cell before intersecting the pools of the unfilled cells.
// singles tracks row vs tail marginals. mp counts the other ten pairs.
// Necessary marker patterns derived from ALL 24 known-compatible physical
// five-five R5 label assignments, with one omitted fixed and one root axis.
// Rows are the three marked pair cells; canonicalize row permutation,
// symbol equality independently per coordinate, and axis permutation.

bool allow1[90],allow2[90][90];static bool allow3[90][90][90];
array<int,7> marker_shape(array<int,3> ids){
 array<int,7> best;best.fill(INT_MAX);
 array<array<int,5>,3> m;
 for(int z=0;z<3;z++){
  m[z].fill(-1);int h=ids[z]/9,t=ids[z]%9,k=0;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)if(k++==h){m[z][i]=t/3;m[z][j]=t%3;}
 }
 array<int,3> p{0,1,2};do{
 array<int,7> s{};
 for(int i=0;i<5;i++){int lab[3]{},n=0;for(int z:p){int v=m[z][i],y=0;if(v>=0){if(!lab[v])lab[v]=++n;y=lab[v];}s[i]=5*s[i]+y;}}
 sort(s.begin(),s.end());best=min(best,s);
 }while(next_permutation(p.begin(),p.end()));return best;
}
void precompute_shapes(){
 set<array<int,7>> S={{0,0,0,0,1,30,36},{0,0,0,0,6,26,35},{0,0,0,1,5,25,31},{0,0,0,1,5,26,30}};
 long long n=0;
 for(int a=0;a<90;a++)for(int b=a+1;b<90;b++)for(int c=b+1;c<90;c++)if(S.count(marker_shape({a,b,c}))){
  allow3[a][b][c]=true;allow2[a][b]=allow2[a][c]=allow2[b][c]=true;allow1[a]=allow1[b]=allow1[c]=true;n++;
 }
 cerr<<"allowed marker triplets "<<n<<endl;
}
int active_marks[3];
bool markerok(int over){int p[3];copy(active_marks,active_marks+over,p);sort(p,p+over);if(over==1)return allow1[p[0]];if(over==2)return allow2[p[0]][p[1]];if(over==3)return allow3[p[0]][p[1]][p[2]];return true;}
void put(int r, int i, U v) {
  int a = order[r];
  if (i == t[a]) {
    if (r == 5) {
      if(over!=3)return; for(int j=0;j<90;j++)if(mp[j]<3)return; for(int rr=0;rr<2;rr++)for(int j=0;j<15;j++)if(singles[rr][j]<3)return;
      nc++;
      for (int x : A)
        cout << x << " ";
      for (int j = 0; j < 6; j++)
        for (int l = 0; l < t[j]; l++)
          cout << sel[j][l] + (j + 3) * 81 << " ";
      cout << "\n";
      return;
    }
    int rem=0,rowrem[2]={0,0};for(int z=r+1;z<6;z++){int j=order[z];rem+=t[j];rowrem[j/3]+=t[j];}for(int k=0;k<10;k++){int need=0;for(int j=0;j<9;j++)need+=max(0,3-mp[k*9+j]);if(need>rem)return;}for(int rr=0;rr<2;rr++)for(int k=0;k<5;k++){int need=0;for(int j=0;j<3;j++)need+=max(0,3-singles[rr][k*3+j]);if(need>rowrem[rr])return;}
    U tmp[6];
    for (int z = r + 1; z < 6; z++) {
      int j = order[z];
      U w = pool[j];
      for (int l = 0; l < t[a]; l++) {
        int x = sel[a][l];
        if (j / 3 == a / 3 || j % 3 == a % 3)
          w &= adj[x];
        else
          w &= ~(U(1) << x);
      }
      if (pop(w) < t[j])
        return;
      tmp[j] = w;
    }
    for (int z = r + 1; z < 6; z++) {
      int j = order[z];
      swap(tmp[j], pool[j]);
    }
    if (r == 1)
      nb++;
    put(r + 1, 0, pool[order[r + 1]]);
    for (int z = r + 1; z < 6; z++) {
      int j = order[z];
      swap(tmp[j], pool[j]);
    }
    return;
  }
  while (pop(v) >= t[a] - i) {
    int x = low(v);
    v &= v - 1;
    int y = x + 81 * (a % 3);
    bool invalid = false;
    for (int j : one[y])
      if (singles[a / 3][j] >= 4)
        invalid = true;
    if (invalid)
      continue;
    int c = 0;
    for (int j : two[y])
      {c += mp[j] >= 4; if(mp[j]>=5)invalid=true;}
    if (over + c > budget)
      invalid = true;
    if (invalid)
      continue;
    for (int j : one[y])
      singles[a / 3][j]++;
    for (int j : two[y])
      mp[j]++;
    int z=over;for(int j:two[y])if(mp[j]==5){assert(z<3);active_marks[z++]=j;}assert(z==over+c);over += c;
    sel[a][i] = x;
    if(!c||markerok(over))put(r, i + 1, v & ok[x]);
    over -= c;
    for (int j : one[y])
      singles[a / 3][j]--;
    for (int j : two[y])
      mp[j]--;
  }
}
int main(int argc, char **argv) {
  n = atoi(argv[2]);
  budget = atoi(argv[1]);assert(budget==3);precompute_shapes();
  for (int i = 0; i < 243; i++) {
    int j = 0, h = 0;
    for (int p = 1; p < 243; p *= 3) {
      one[i][j] = j * 3 + i / p % 3;
      j++;
      for (int q = 3 * p; q < 243; q *= 3) {
        two[i][h] = 9 * h + 3 * (i / p % 3) + i / q % 3;
        h++;
      }
    }
    for (j = 0; j < 243; j++) {
      int d = 0;
      for (int p = 1; p < 243; p *= 3)
        d += i / p % 3 != j / p % 3;
      far3[i][j] = d >= 3;
      far2[i][j] = d >= 2;
    }
  }
  for (int i = 0; i < 81; i++)
    for (int j = 0; j < 81; j++) {
      if (far3[i][j])
        ok[i] |= U(1) << j;
      if (far2[i][j])
        adj[i] |= U(1) << j;
    }
  int id = 0;
  while (cin >> A[0]) {
    M v;
    v.set();
    memset(mp, 0, sizeof mp);
    memset(mc, 0, sizeof mc);
    for (int i = 0; i < 12; i++) {
      if (i)
        cin >> A[i];
      v &= far2[A[i]];
      if (!add(A[i]))
        abort();
    }
    memset(mc, 0, sizeof mc);
    memset(pool, 0, sizeof pool);
    for (int x = 0; x < 243; x++)
      if (v[x])
        pool[x / 81] |= U(1) << (x % 81);
    for (int j = 0; j < 3; j++)
      pool[j + 3] = pool[j];
    for (int m = 0; m < 64; m++) {
      int u = m, s = 0;
      for (int j = 0; j < 6; j++) {
        t[j] = 4 - u % 2;
        s += t[j];
        u /= 2;
      }
      if (s != n - 12 || 2 * (t[0] + t[1] + t[2]) < s)
        continue;
      int p[3] = {0, 1, 2};
      sort(p, p + 3,
           [](int x, int y) { return t[x] + t[x + 3] > t[y] + t[y + 3]; });
      for (int j = 0; j < 3; j++) {
        order[2 * j] = p[j];
        order[2 * j + 1] = p[j] + 3;
      }
      put(0, 0, pool[order[0]]);
    }
    if (++id % 20 == 0)
      cerr << id << " " << nb << " " << nc << " "
           << double(clock()) / CLOCKS_PER_SEC << endl;
  }
  cerr << id << " " << nb << " " << nc << " "
       << double(clock()) / CLOCKS_PER_SEC << endl;
}
