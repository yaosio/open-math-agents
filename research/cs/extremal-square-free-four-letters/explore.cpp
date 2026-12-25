#include "bitslib.hpp"
// Changing one character can create squares only at that index.
// Check each half-length by maximal equality runs around changed comparisons.
bool localSF(string const&w,int pos){int n=w.size();for(int l=1;2*l<=n;l++){for(int g:{pos,pos-l}){if(g<0||g+l>=n||w[g]!=w[g+l])continue;int a=1,b=g-1,c=g+1;while(a<l&&b>=0&&w[b]==w[b+l]){a++;b--;}while(a<l&&c+l<n&&w[c]==w[c+l]){a++;c++;}if(a>=l)return false;}}return true;}
int main(int argc,char**argv){int n=argc>1?atoi(argv[1]):200,seed=argc>2?atoi(argv[2]):1,it=argc>3?atoi(argv[3]):10000;mt19937_64 r(seed);for(int j=0;j<1000;j++){auto w=gen(r,1+r()%100);int p=r()%w.size();w[p]='0'+r()%4;if(sf(w)!=localSF(w,p)){cerr<<"localSF FAIL\n";return 1;}}
 string w;if(argc>4&&string(argv[4])=="interleave"){string t="1"; while((int)t.size()<(n+1)/2){string u; for(char c:t)u+=c=='1'?"123":c=='2'?"13":"2";t=move(u);}t.resize((n+1)/2); if(!sf(t)){cerr<<"morphism failed\n";return 2;}
 for(char c:t){w+='0';w+=c;}w.resize(n);
 }else w=gen(r,n);
 int s=score(bitfast(w,n)),best=s;cout<<"start "<<n<<" score "<<s<<endl;
 auto t=chrono::steady_clock::now();int good=0;
 for(int j=0;j<it;j++){int p=r()%n;char old=w[p];w[p]='0'+(old-'0'+1+r()%3)%4;if(!localSF(w,p)){w[p]=old;continue;}good++;int z=score(bitfast(w,n));double T=0.4+1.4*(1.0-(j%10000)/10000.0);if(z<=s||generate_canonical<double,53>(r)<exp((s-z)/T)){s=z;}else w[p]=old;
 if(s<best){best=s;cout<<"best "<<j<<" "<<best<<" "<<double(best)/n<<" "<<w<<endl;if(!best)break;}}
 cout<<"final "<<best<<" accepted candidates "<<good<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
