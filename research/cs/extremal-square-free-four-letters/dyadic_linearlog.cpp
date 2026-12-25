#include "halllib.hpp"
#include <sys/resource.h>
struct Group{vector<int>offset,pos;};
struct Rank{
 int n;vector<vector<int>>r;vector<Group>groups;
 Rank(string const&w):n(w.size()){r.emplace_back(n);vector<int>sa(n),tmp(n),order(n),cnt(max(4,n)+1);
  for(int i=0;i<n;i++){r[0][i]=w[i]-'0';cnt[r[0][i]+1]++;}for(int i=1;i<=4;i++)cnt[i]+=cnt[i-1];for(int i=0;i<n;i++)sa[cnt[r[0][i]]++]=i;
  int classes=4;
  for(int h=1;h<n;h*=2){int j=r.size()-1,t=0;for(int i=n-h;i<n;i++)tmp[t++]=i;for(int i:sa)if(i>=h)tmp[t++]=i-h;fill(cnt.begin(),cnt.begin()+classes+1,0);for(int i:tmp)cnt[r[j][i]+1]++;for(int i=1;i<=classes;i++)cnt[i]+=cnt[i-1];for(int i:tmp)order[cnt[r[j][i]]++]=i;vector<int>v(n);int id=-1,prev1=-2,prev2=-2;for(int i:order){int a=r[j][i],b=i+h<n?r[j][i+h]:-1;if(a!=prev1||b!=prev2){id++;prev1=a;prev2=b;}v[i]=id;}classes=id+1;sa.swap(order);r.push_back(move(v));}
  // Exact suffix ranks from the final doubling round. Kasai LCP and sparse RMQ.
  inv=r.back();vector<int>lcp(n);int q=0;for(int i=0;i<n;i++){int k=inv[i];if(!k){q=0;continue;}int j=sa[k-1];while(i+q<n&&j+q<n&&w[i+q]==w[j+q])q++;lcp[k]=q;if(q)q--;}
  rmq.push_back(move(lcp));for(int h=1;2*h<=n;h*=2){auto&v=rmq.back();vector<int>t(n-2*h+1);for(int j=0;j<(int)t.size();j++)t[j]=min(v[j],v[j+h]);rmq.push_back(move(t));}
  for(int j=0;(1<<j)<=n;j++){auto&v=r[j];int k=1<<j,cl=*max_element(v.begin(),v.end())+1;Group a;a.offset.resize(cl+1);a.pos.resize(n-k+1);for(int i=0;i+k<=n;i++)a.offset[v[i]+1]++;for(int i=1;i<=cl;i++)a.offset[i]+=a.offset[i-1];auto p=a.offset;for(int i=0;i+k<=n;i++)a.pos[p[v[i]]++]=i;groups.push_back(move(a));}
 }
 vector<int>inv;vector<vector<int>>rmq;
 int right(int a,int b)const{if(a>=n||b>=n)return 0;if(a==b)return n-a;int x=inv[a],y=inv[b];if(x>y)swap(x,y);int len=y-x,k=31-__builtin_clz((unsigned)len),h=1<<k;return min(rmq[k][x+1],rmq[k][y-h+1]);}
 int left(int a,int b)const{int q=0;for(int k=(int)r.size()-1;k>=0;k--){int h=1<<k;if(a-h+1>=0&&b-h+1>=0&&a<n&&b<n&&r[k][a-h+1]==r[k][b-h+1]){a-=h;b-=h;q+=h;}}return q;}
};
struct Stats{uint64_t matches=0,runs=0,gaps=0;};
void ddir(string const&w,int cap,Mask&m,Stats&st,Rank const&R,Rank const&Rev){int n=w.size();for(int g=0;g<n;g++)m[g]|=1u<<(w[g]-'0');if(n<3||cap<2)return;auto left=[&](int a,int b){return Rev.right(n-1-a,n-1-b);};
 auto test=[&](int l,int g){if(g<0||g>n-l)return;unsigned f=1u<<(w[g+l-1]-'0');if(m[g]&f)return;int a=left(g-1,g+l-2),b=R.right(g,g+l);if(a+b>=l-1)m[g]|=f;};
 for(int l=2;l<=min(3,cap)&&2*l<=n+1;l++)for(int g=0;g<=n-l;g++)test(l,g);
 for(int k=1,j=0;4*k<=cap&&8*k<=n+1;k*=2,j++){ // may need final bin even when 8*k>n+1: fixed below
  unordered_set<U>seen;seen.reserve(4*n/k);for(int p=0;p+k<=n;p+=k){auto &gr=R.groups[j];int id=R.r[j][p];auto begin=gr.pos.begin()+gr.offset[id],end=gr.pos.begin()+gr.offset[id+1];
   for(auto it=lower_bound(begin,end,p+4*k-1);it!=end&&*it<=p+8*k-1;it++){int q=*it,d=q-p;st.matches++;int s=p-left(p-1,q-1),e=p+R.right(p,q);if(!seen.emplace((U(d)<<32)|unsigned(s)).second)continue;st.runs++;
    int l=d+1;if(l>=4*k&&l<=8*k-1&&l<=cap&&2*l<=n+1){int h=l/2;for(int g=s+h;g<=e&&g<=n-l;g++){st.gaps++;test(l,g);}}
    l=d;if(l>=4*k&&l<=8*k-1&&l<=cap&&2*l<=n+1){int h=l/2;for(int g=s;g<=e-h&&g<=n-l;g++){st.gaps++;test(l,g);}}
   }}
 }
}
Mask dyadic(string const&w,int cap,Stats&st){int n=w.size();Mask a(n+1),b(n+1);string rev(w.rbegin(),w.rend());Rank A(w),B(rev);ddir(w,cap,a,st,A,B);ddir(rev,cap,b,st,B,A);for(int g=0;g<=n;g++)a[g]|=b[n-g];return a;}
string morph(int n){string t="1";while((int)t.size()<(n+1)/2){string u;for(char c:t)u+=c=='1'?"123":c=='2'?"13":"2";t=move(u);}string w;for(char c:t){w+='0';w+=c;}w.resize(n);return w;}
int main(){mt19937_64 r(23417);for(int i=0;i<1000;i++){int n=1+r()%1000,cap=1+r()%n;auto w=i%2?safeGen(r,n):morph(n);Stats st;auto a=dyadic(w,cap,st),b=bitfast(w,cap);if(a!=b){cerr<<"FAIL "<<n<<" cap "<<cap<<" "<<w<<endl;return 1;}}cout<<"1000 comparisons exact\n";for(int n:{1000,4000,16000,64000,256000}){auto w=morph(n);Stats st;auto t=chrono::steady_clock::now();auto a=dyadic(w,n,st);double sec=chrono::duration<double>(chrono::steady_clock::now()-t).count();cout<<n<<" "<<score(a)<<" dyadic "<<sec<<" matches "<<st.matches<<" intervals "<<st.runs<<" gaps "<<st.gaps; if(n<=64000){t=chrono::steady_clock::now();auto b=bitfast(w,n);double bsec=chrono::duration<double>(chrono::steady_clock::now()-t).count();cout<<" bitset "<<bsec<<" ratio "<<bsec/sec;if(a!=b)return 2;}struct rusage u;getrusage(RUSAGE_SELF,&u);cout<<" peak_kb "<<u.ru_maxrss<<endl;}}
