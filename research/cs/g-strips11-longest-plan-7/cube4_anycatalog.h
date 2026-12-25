// Any-start/end phase capacity from all 4-bit path patterns.
// Translate the start of each normalized path by all 16 bit masks;
// deduplicate guard-clause families. Query once per projected phase
// rather than once per entry/exit pair.
struct Cube4AnyCatalog{
 struct Group {int words=0;vector<array<vector<uint8_t>,8>>cl;vector<uint64_t>bits;};
 array<Group,16>g;unordered_map<uint64_t,uint8_t>cache;long long queries=0,hits=0,improved=0;bool ready=false;
 void init(string const&file){
  ifstream f(file);int l,v;array<set<vector<uint8_t>>,16>seen;
  while(f>>l>>v){array<int,8>a;for(int&i:a)f>>i;array<vector<uint8_t>,8>c;for(int e=0;e<8;e++){int k;f>>k;while(k--){int q;f>>q;c[e].push_back(q);}}
   // Lower caps beyond 10 are rarely needed at >=51 with 3 monotone bits.
   if(l<11)continue;
   for(int start=0;start<16;start++){array<vector<uint8_t>,8>b;auto ren=[&](int p){return p^((start>>(p/2))&1);};
    for(int e=0;e<8;e++)for(int x:c[e]){uint8_t y=0;for(int p=0;p<8;p++)if(x>>p&1)y|=1u<<ren(p);b[ren(e)].push_back(y);}
    vector<uint8_t>z;for(auto&q:b){sort(q.begin(),q.end());z.push_back(q.size());z.insert(z.end(),q.begin(),q.end());}
    if(seen[l].insert(z).second)g[l].cl.push_back(move(b));
   }
  }
  if(!f.eof())abort();
  for(int l=11;l<=15;l++){auto&z=g[l];z.words=(z.cl.size()+63)/64;z.bits.assign(size_t(8)*256*z.words,0);
   for(int e=0;e<8;e++)for(int a=0;a<256;a++){auto*row=z.bits.data()+(size_t(e)*256+a)*z.words;for(int i=0;i<(int)z.cl.size();i++){bool ok=true;for(int c:z.cl[i][e])if(!(a&c)){ok=false;break;}if(ok)row[i/64]|=1ULL<<(i%64);}}
   cout<<"catalog any length "<<l<<" patterns "<<z.cl.size()<<endl;z.cl.clear();z.cl.shrink_to_fit();
  }
  ready=true;
 }
 int cap(array<uint8_t,8>const&A){
  queries++;uint64_t key=0;for(int e=0;e<8;e++){unsigned a=A[e],lo=a&((1u<<e)-1),hi=(a>>(e+1))<<e;key|=uint64_t(lo|hi)<<(7*e);}auto it=cache.find(key);if(it!=cache.end()){hits++;return it->second;}
  int result=10;for(int l=15;l>=11;l--){auto&z=g[l];bool yes=false;for(int w=0;w<z.words;w++){uint64_t b=~0ULL;for(int e=0;e<8&&b;e++)b&=z.bits[(size_t(e)*256+A[e])*z.words+w];if(b){yes=true;break;}}if(yes){result=l;break;}}
  if(cache.size()<500000)cache.emplace(key,result);if(result<15)improved++;return result;
 }
};
