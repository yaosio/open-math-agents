#include "bitslib.hpp"
struct Inc{
 string w,v;int n;vector<array<int,4>> cnt;vector<int> stamp;int serial=0,total=0;
 Inc(string s):w(s),v(s.rbegin(),s.rend()),n(s.size()),cnt(n+1),stamp(n+1,-1){
  total=4*(n+1);for(int k=0;k<2;k++){auto &q=k?v:w;for(int g=0;g<n;g++)charge(k,g,q[g]-'0',1);for(int l=2;2*l<=n+1;l++)for(int g=0;g<=n-l;g++){int c=block(q,l,g);if(c>=0)charge(k,g,c,1);}}
 }
 int block(string const&q,int l,int g){int L=0,R=0;while(L<l-1&&g-L>0&&q[g-L-1]==q[g-L+l-2])L++;while(L+R<l-1&&g+R+l<n&&q[g+R]==q[g+R+l])R++;return L+R>=l-1?q[g+l-1]-'0':-1;}
 void charge(int rev,int g,int c,int d){if(c<0)return;int &a=cnt[rev?n-g:g][c];bool was=a>0;a+=d;if(a<0){cerr<<"negative count"<<endl;abort();}total+=was-(a>0);}
 void change_dir(int rev,string&old,int p,char c){string neu=old;neu[p]=c;
  charge(rev,p,old[p]-'0',-1);charge(rev,p,c-'0',+1);
  for(int l=2;2*l<=n+1;l++){
   serial++;auto eval=[&](int g){if(g<0||g>n-l||stamp[g]==serial)return;stamp[g]=serial;int a=block(old,l,g),b=block(neu,l,g);if(a!=b){charge(rev,g,a,-1);charge(rev,g,b,1);}};
   eval(p-l+1);
   int d=l-1;
   for(int x:{p,p-d})if(x>=0&&x+d<n&&(old[x]==old[x+d])!=(neu[x]==neu[x+d])){
    for(int g=x+1;g<=n-l;g++){eval(g);if(g+d>=n||(!(old[g]==old[g+d])&&!(neu[g]==neu[g+d])))break;}
   }
   d=l;
   for(int x:{p,p-d})if(x>=0&&x+d<n&&(old[x]==old[x+d])!=(neu[x]==neu[x+d])){
    for(int g=x;g>=0;g--){eval(g);if(g==0||(!(old[g-1]==old[g-1+d])&&!(neu[g-1]==neu[g-1+d])))break;}
   }
  }
  old=move(neu);
 }
 void change(int p,char c){if(w[p]==c)return;change_dir(0,w,p,c);change_dir(1,v,n-1-p,c);}
 Mask mask()const{Mask a(n+1);for(int g=0;g<=n;g++)for(int c=0;c<4;c++)if(cnt[g][c])a[g]|=1u<<c;return a;}
};
bool localSF(string const&w,int pos){int n=w.size();for(int l=1;2*l<=n;l++)for(int g:{pos,pos-l}){if(g<0||g+l>=n||w[g]!=w[g+l])continue;int a=1,b=g-1,c=g+1;while(a<l&&b>=0&&w[b]==w[b+l]){a++;b--;}while(a<l&&c+l<n&&w[c]==w[c+l]){a++;c++;}if(a>=l)return false;}return true;}
string thue(int n){string t="1";while((int)t.size()<(n+1)/2){string u;for(char c:t)u+=c=='1'?"123":c=='2'?"13":"2";t=move(u);}string w;for(char c:t){w+='0';w+=c;}w.resize(n);return w;}
int main(){mt19937_64 r(39917);int checks=0;for(int trial=0;trial<50;trial++){int n=20+r()%200;auto w=trial%2?gen(r,n):thue(n);Inc a(w);if(a.mask()!=fast(w,n))return 1;for(int j=0;j<200;j++){int p=r()%n;char old=w[p];w[p]='0'+r()%4;if(!localSF(w,p)){w[p]=old;continue;}a.change(p,w[p]);if(a.mask()!=fast(w,n)||a.total!=score(fast(w,n))){cerr<<"FAIL "<<n<<" "<<p<<"\n";return 2;}checks++;}}cout<<"passed "<<checks<<" exact successful edits against scalar checker\n";
 for(int n:{100,250,500,1000,2000,4000}){auto w=gen(r,n);Inc a(w);vector<pair<int,char>> edits;auto cur=w;for(int j=0;edits.size()<200;j++){int p=r()%n;char old=cur[p];cur[p]='0'+(old-'0'+1+r()%3)%4;if(localSF(cur,p))edits.emplace_back(p,cur[p]);else cur[p]=old;}auto t=chrono::steady_clock::now();int i=0;for(auto[p,c]:edits){w[p]=c;i+=score(bitfast(w,n));}double old=chrono::duration<double>(chrono::steady_clock::now()-t).count();t=chrono::steady_clock::now();int z=0;for(auto[p,c]:edits){a.change(p,c);z+=a.total;}double now=chrono::duration<double>(chrono::steady_clock::now()-t).count();if(i!=z)return 3;cout<<n<<" bitset total "<<old<<" incremental total "<<now<<" ratio "<<old/now<<endl;}
}
