// Precomputed direct-shortcut avoidance patterns on 4-bit simple paths.
// A candidate graph with a geodesic P must hit every enabling clause of
// P after removing every guard that induces a direct forward shortcut.
// Pattern absence implies an upper bound. Length15 is exact (all vertices
// visited); shorter lengths relaxation ignores off-path shortcuts.
struct Cube4Catalog{
 struct Group {vector<uint8_t>len;vector<array<vector<uint8_t>,8>>cl;int words=0;vector<uint64_t>bits;};
 array<Group,16> g;
 unordered_map<uint64_t,uint8_t> cache;
 long long queries=0,hits=0,improved=0;
 bool ready=false;
 void init(string const&file){
  ifstream f(file);int l,v;while(f>>l>>v){array<int,8>a;for(int&i:a)f>>i;array<vector<uint8_t>,8>c;for(int e=0;e<8;e++){int k;f>>k;while(k--){int q;f>>q;c[e].push_back(q);}}g[v].len.push_back(l);g[v].cl.push_back(move(c));}
  if(!f.eof())abort();
  for(auto&z:g){z.words=(z.len.size()+63)/64;z.bits.assign(size_t(8)*256*z.words,0);
   for(int e=0;e<8;e++)for(int a=0;a<256;a++){
    auto*row=z.bits.data()+(size_t(e)*256+a)*z.words;
    for(int i=0;i<(int)z.len.size();i++){bool ok=true;for(int c:z.cl[i][e])if(!(a&c)){ok=false;break;}if(ok)row[i/64]|=1ULL<<(i%64);}
   }
   z.cl.clear();z.cl.shrink_to_fit();
  }
  ready=true;
 }
 int cap(array<uint8_t,8>const&A,int goal){
  if(!goal)return 0;queries++;
  uint64_t key=uint64_t(goal)<<56;for(int e=0;e<8;e++){unsigned a=A[e],lo=a&((1u<<e)-1),hi=(a>>(e+1))<<e;key|=uint64_t(lo|hi)<<(7*e);}
  auto it=cache.find(key);if(it!=cache.end()){hits++;return it->second;}
  auto&z=g[goal];int result=7;
  // Catalog sorted descending length; scan words from best lengths.
  for(int w=0;w<z.words;w++){
   uint64_t b=~0ULL;for(int e=0;e<8&&b;e++)b&=z.bits[(size_t(e)*256+A[e])*z.words+w];
   if(b){int j=w*64+__builtin_ctzll(b);result=z.len[j];break;}
  }
  if(cache.size()<500000)cache.emplace(key,result);if(result<15)improved++;return result;
 }
};
