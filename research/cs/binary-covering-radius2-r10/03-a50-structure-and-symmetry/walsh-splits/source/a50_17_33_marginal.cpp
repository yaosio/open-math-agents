#include<bits/stdc++.h>
using namespace std;using V=vector<int>;using VS=vector<V>;vector<int>sg[512];
bool verify(const V&n,int k){int m=1<<k,L=512/m;
 for(int h=0;h<m;h++){
 int a=0,b=0;for(int x=0;x<m;x++){a+=n[x]*n[m+(x^h)];b+=n[x]*n[x^h]+n[m+x]*n[m+(x^h)];}
 if(a<L||b<2*L-(h==0?2-50:0))return false;
 }
 for(int u=1;u<m;u++){int t=0,b=0;for(int x=0;x<m;x++){int s=1-2*(__builtin_popcount(u&x)&1);t+=s*n[x];b+=s*n[m+x];}if(abs(t)+abs(b)>16||abs(t*b)>49)return false;}
 return true;
}
V margin(const V&n,int k,int j){int m=1<<k,h=m/2;V v(m);for(int i=0;i<2;i++)for(int a=0;a<m;a++)v[i*h+((a&((1<<j)-1))|((a>>(j+1))<<j))]+=n[i*m+a];return v;}
int comp(int a,int b){return (a&((1<<b)-1))|((a>>(b+1))<<b);}
int main(int argc,char**argv){int k=atoi(argv[1]); if(k==1){for(int a=0;a<=8;a++)for(int b=0;b<=16;b++){V n={17-a,a,33-b,b};if(verify(n,k)){for(int z:n)cout<<z<<' ';cout<<'\n';}}return 0;}
 int m=1<<(k-1);VS p;while(true){V v(2*m);if(!(cin>>v[0]))break;for(int j=1;j<2*m;j++)cin>>v[j];p.push_back(v);}
 vector<VS> marg;map<V,vector<int>>idx;for(int i=0;i<(int)p.size();i++){VS a;for(int j=0;j<k-1;j++)a.push_back(margin(p[i],k-1,j));marg.push_back(a);idx[a.back()].push_back(i);}
 set<V> out;long long joins=0,full=0;for(int i=0;i<(int)p.size();i++){const V&h=p[i];if(argc>2 && h[1]>atoi(argv[2]) && k==2)continue;int ch[10];vector<int>cand[10];for(int j=0;j<k-1;j++)cand[j]=idx[marg[i][j]];
 function<void(int)> rec=[&](int a){if(a<k-1){for(int z:cand[a]){bool ok=true;for(int b=0;b<a;b++)if(marg[z][b]!=marg[ch[b]][a-1])ok=false;if(ok){ch[a]=z;rec(a+1);}}return;}joins++;
 VS opts[2]; for(int c=0;c<2;c++)for(int root=0;root<=h[c*m];root++){V x(m,-1);x[0]=root;bool ok=true;for(int u=0;u<m;u++){if(x[u]<0||x[u]>h[c*m+u]){ok=false;break;}for(int j=0;j<k-1;j++){int v=u^(1<<j),q=p[ch[j]][c*m+comp(u,j)]-x[u];if(q<0||q>h[c*m+v]||(x[v]>=0&&x[v]!=q)){ok=false;break;}x[v]=q;}if(!ok)break;}if(ok){V v(2*m);for(int u=0;u<m;u++){v[u]=x[u];v[u+m]=h[c*m+u]-x[u];}opts[c].push_back(v);}}
 for(auto&a:opts[0])for(auto&b:opts[1]){V v=a;v.insert(v.end(),b.begin(),b.end());full++;if(verify(v,k))out.insert(move(v));}
 };rec(0);}
 cerr<<"k "<<k<<" parent "<<p.size()<<" joins "<<joins<<" full "<<full<<" valid "<<out.size()<<endl;for(auto&v:out){for(int z:v)cout<<z<<' ';cout<<'\n';}
}
