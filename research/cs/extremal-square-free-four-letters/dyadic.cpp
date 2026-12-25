#include "halllib.hpp"
struct Rank{
 int n;vector<vector<int>>r;vector<vector<vector<int>>> groups;
 Rank(string const&w):n(w.size()){r.emplace_back(n);for(int i=0;i<n;i++)r[0][i]=w[i]-'0';for(int k=1;2*k<=n;k*=2){int j=r.size()-1;vector<pair<pair<int,int>,int>>a;for(int i=0;i+2*k<=n;i++)a.push_back({{r[j][i],r[j][i+k]},i});sort(a.begin(),a.end());vector<int>v(n-2*k+1);int id=-1;pair<int,int>prev{-1,-1};for(auto[x,i]:a){if(x!=prev){id++;prev=x;}v[i]=id;}r.push_back(move(v));}
 for(auto&v:r){int k=*max_element(v.begin(),v.end())+1;groups.emplace_back(k);for(int i=0;i<(int)v.size();i++)groups.back()[v[i]].push_back(i);}}
 int right(int a,int b)const{int q=0;for(int k=(int)r.size()-1;k>=0;k--){int h=1<<k;if(a+h<=n&&b+h<=n&&r[k][a]==r[k][b]){a+=h;b+=h;q+=h;}}return q;}
 int left(int a,int b)const{int q=0;for(int k=(int)r.size()-1;k>=0;k--){int h=1<<k;if(a-h+1>=0&&b-h+1>=0&&a<n&&b<n&&r[k][a-h+1]==r[k][b-h+1]){a-=h;b-=h;q+=h;}}return q;}
};
struct Stats{uint64_t matches=0,runs=0,gaps=0;};
void ddir(string const&w,int cap,Mask&m,Stats&st){int n=w.size();for(int g=0;g<n;g++)m[g]|=1u<<(w[g]-'0');if(n<3||cap<2)return;Rank R(w);
 auto test=[&](int l,int g){if(g<0||g>n-l)return;unsigned f=1u<<(w[g+l-1]-'0');if(m[g]&f)return;int a=R.left(g-1,g+l-2),b=R.right(g,g+l);if(a+b>=l-1)m[g]|=f;};
 for(int l=2;l<=min(3,cap)&&2*l<=n+1;l++)for(int g=0;g<=n-l;g++)test(l,g);
 for(int k=1,j=0;4*k<=cap&&8*k<=n+1;k*=2,j++){ // may need final bin even when 8*k>n+1: fixed below
  set<tuple<int,int,int>>seen;for(int p=0;p+k<=n;p+=k){auto &v=R.groups[j][R.r[j][p]];
   for(auto it=lower_bound(v.begin(),v.end(),p+4*k-1);it!=v.end()&&*it<=p+8*k-1;it++){int q=*it,d=q-p;st.matches++;int s=p-R.left(p-1,q-1),e=p+R.right(p,q);if(!seen.emplace(d,s,e).second)continue;st.runs++;
    int l=d+1;if(l>=4*k&&l<=8*k-1&&l<=cap&&2*l<=n+1){int h=l/2;for(int g=s+h;g<=e&&g<=n-l;g++){st.gaps++;test(l,g);}}
    l=d;if(l>=4*k&&l<=8*k-1&&l<=cap&&2*l<=n+1){int h=l/2;for(int g=s;g<=e-h&&g<=n-l;g++){st.gaps++;test(l,g);}}
   }}
 }
}
Mask dyadic(string const&w,int cap,Stats&st){int n=w.size();Mask a(n+1),b(n+1);ddir(w,cap,a,st);string rev(w.rbegin(),w.rend());ddir(rev,cap,b,st);for(int g=0;g<=n;g++)a[g]|=b[n-g];return a;}
string morph(int n){string t="1";while((int)t.size()<(n+1)/2){string u;for(char c:t)u+=c=='1'?"123":c=='2'?"13":"2";t=move(u);}string w;for(char c:t){w+='0';w+=c;}w.resize(n);return w;}
int main(){mt19937_64 r(23417);for(int i=0;i<1000;i++){int n=1+r()%1000,cap=1+r()%n;auto w=i%2?safeGen(r,n):morph(n);Stats st;auto a=dyadic(w,cap,st),b=bitfast(w,cap);if(a!=b){cerr<<"FAIL "<<n<<" cap "<<cap<<" "<<w<<endl;return 1;}}cout<<"1000 comparisons exact\n";for(int n:{1000,4000,16000,64000,256000}){auto w=morph(n);Stats st;auto t=chrono::steady_clock::now();auto a=dyadic(w,n,st);double sec=chrono::duration<double>(chrono::steady_clock::now()-t).count();cout<<n<<" "<<score(a)<<" dyadic "<<sec<<" matches "<<st.matches<<" intervals "<<st.runs<<" gaps "<<st.gaps; if(n<=16000){t=chrono::steady_clock::now();auto b=bitfast(w,n);double bsec=chrono::duration<double>(chrono::steady_clock::now()-t).count();cout<<" bitset "<<bsec<<" ratio "<<bsec/sec;if(a!=b)return 2;}cout<<endl;}}
