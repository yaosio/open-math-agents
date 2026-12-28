// Palette16380 = C6 × {0,1}; reversal-loop macro search.
// Each reversal-loop a0a is followed by monotone steps to next loop.
#define main oldmain
#include "verify_projected_scc.cpp"
#undef main
string norm(string w){array<char,4>m{};char k='0';for(char&c:w){if(!m[c-'0'])m[c-'0']=k++;c=m[c-'0'];}return w;}
string typ(string w){string a=norm(w);reverse(w.begin(),w.end());return min(a,norm(w));}
bool appendok(string& w,const string& s){for(char c:s){w+=c;if(!free_extension(w))return false;}return true;}
struct Mac{string w;int d;};
vector<Mac> gen(){
 vector<Mac>M;vector<string>F{"101"}; // high count2, next high 2, direction+
 for(int d=2;d<=27;d++){
  char c='1'+((d-1)%3); // at high count d, next index a+s*(d-1)
  if(d>=3)for(auto&w:F){string z=w;string loop;loop+=c;loop+='0';loop+=c;if(appendok(z,loop))M.push_back({w,d});}
  vector<string>G;if(d<27)for(auto&w:F)for(int b=0;b<=1;b++){if(d==2&&b)continue;string z=w,s;if(b)s+='0';s+=c;if(appendok(z,s))G.push_back(move(z));}
  F.swap(G);cout<<"MAC high "<<d<<" partial "<<F.size()<<" total "<<M.size()<<endl;if(F.empty())break;
 }
 return M;
}
string render(const string&s,const vector<Mac>&M,int&f,int&l){
 string w;int a=0,dir=1;f=0;l=0;for(int i=0;i<(int)s.size();i++){auto&m=M[(unsigned char)s[i]];if(i==(int)s.size()-1)l=w.size();
  for(char c:m.w){if(c=='0')w+=c;else w+='1'+((a+dir*(c-'1')+6)%3);}
  if(!i)f=w.size();a=(a+dir*(m.d-1)+300)%3;dir=-dir;
 }
 return w;
}
int main(int argc,char**argv){
 int maxk=argc>1?atoi(argv[1]):20,cap=argc>2?atoi(argv[2]):100000;
 auto M=gen();assert(M.size()<256);cout<<"MACRO TYPES "<<M.size()<<endl;for(int i=0;i<(int)M.size();i++)cout<<"TYPE "<<i<<" "<<M[i].d<<" "<<M[i].w<<endl;
 vector<string>F{""};
 for(int k=1;k<=maxk;k++){
  auto t=chrono::steady_clock::now();unordered_map<string,int>id;unordered_map<string,vector<unsigned char>>ext;
  for(int i=0;i<(int)F.size();i++){id[F[i]]=i;if(k>1)ext[F[i].substr(0,k-2)].push_back((unsigned char)F[i].back());}
  vector<tuple<int,int,string>>E;unordered_map<string,bool>cache;uint64_t tests=0,actual=0,candidates=0,skip=0;
  for(int i=0;i<(int)F.size();i++){auto&u=F[i];vector<unsigned char>A;if(k==1){for(int j=0;j<(int)M.size();j++)A.push_back(j);}
   else{auto it=ext.find(u.substr(1));if(it!=ext.end())A=it->second;}
   for(auto a:A){string z=u+char(a);int j=k==1?0:id.at(z.substr(1));candidates++;
    int first,last;string w=render(z,M,first,last);int n=w.size();vector<int>par(n+1);for(int p=0;p<n;p++)par[p+1]=par[p]^(1<<(w[p]-'0'));
    bool good=true;
    // For k>1, any new forbidden factor meets the first and last macros.
    // For k=1, gen already checks literal word.
    if(k>1)for(int a=0;a<first&&good;a++)for(int b=last+1;b<=n;b++)if(par[a]==par[b]){
      if(b-a>128){skip++;continue;}tests++;auto key=typ(w.substr(a,b-a));auto[it,fresh]=cache.emplace(key,false);if(fresh){actual++;it->second=ss(key);}if(it->second){good=false;break;}
    }
    if(good)E.emplace_back(i,j,move(z));
   }
  }
  int V=F.size();vector<vector<int>>g(V),r(V);for(auto&[a,b,w]:E){g[a].push_back(b);r[b].push_back(a);}
  vector<char>seen(V);vector<int>order,comp(V,-1),sizes;
  for(int v=0;v<V;v++)if(!seen[v]){vector<pair<int,int>>s{{v,0}};seen[v]=1;while(!s.empty()){auto&[i,j]=s.back();if(j<(int)g[i].size()){int y=g[i][j++];if(!seen[y]){seen[y]=1;s.emplace_back(y,0);}}else{order.push_back(i);s.pop_back();}}}
  reverse(order.begin(),order.end());for(int v:order)if(comp[v]<0){int c=sizes.size(),s=0;vector<int>st{v};comp[v]=c;while(!st.empty()){int x=st.back();st.pop_back();s++;for(int y:r[x])if(comp[y]<0){comp[y]=c;st.push_back(y);}}sizes.push_back(s);}
  F.clear();set<int>C;for(auto&[a,b,w]:E)if(comp[a]==comp[b]){F.push_back(move(w));C.insert(comp[a]);}
  cout<<"K "<<k<<" candidates "<<candidates<<" tests "<<tests<<" actual "<<actual<<" skip128 "<<skip<<" SCC "<<F.size()<<" comps "<<C.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
  if(k==2){ofstream out("/tmp/shuffle4-c6pairs.txt");for(auto&w:F)out<<(int)(unsigned char)w[0]<<" "<<(int)(unsigned char)w[1]<<"\n";}if(F.empty()||F.size()>cap)break;
 }
}
