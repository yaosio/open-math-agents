#define main orig_main
#include "projected_free.cpp"
#undef main
bool witness(const string&w,int i,U q,int len,unordered_set<Key,Hash>&seen,string&mask){
 int n=w.size();if(i==n)return len==0;if(len>n-i)return false;Key key{q,i,len};if(seen.count(key))return false;
 U z=q;int k=0;for(int h=i;h<n&&k<len;h++)if((z&3)==w[h]-'0'){z>>=2;k++;}if(k<len){seen.insert(key);return false;}
 int a=w[i]-'0';if(len&&(q&3)==a&&witness(w,i+1,q>>2,len-1,seen,mask)){mask[i]='0';return true;}
 if(witness(w,i+1,q|(U(a)<<(2*len)),len+1,seen,mask)){mask[i]='1';return true;}
 seen.insert(key);return false;
}
int main(int argc,char**argv){
 set<string>W;for(int i=1;i<argc;i++){ifstream in(argv[i]);string w;while(in>>w)W.insert(w);}
 for(auto&w:W){if(w.size()>128){cerr<<"too long"<<endl;return 1;}unordered_set<Key,Hash>seen;string m(w.size(),'?');if(!witness(w,0,0,0,seen,m)){cerr<<"NOT SQ "<<w<<endl;return 2;}string a,b;for(int i=0;i<(int)w.size();i++)(m[i]=='1'?a:b)+=w[i];if(a!=b){cerr<<"bad mask"<<endl;return 3;}cout<<w<<" "<<m<<"\n";}
 cerr<<"Verified "<<W.size()<<" literal shuffle witnesses"<<endl;
}
