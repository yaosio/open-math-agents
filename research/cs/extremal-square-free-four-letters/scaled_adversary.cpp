#include "bitslib.hpp"
struct PrefixInc{
 string w,v;int n,B;vector<array<int,4>> cnt;vector<int> stamp;int serial=0,total=0;
 PrefixInc(string s,int b):w(s),v(s.rbegin(),s.rend()),n(s.size()),B(b),cnt(n+1),stamp(n+1,-1){
  total=4*(B+1);for(int k=0;k<2;k++){auto &q=k?v:w;for(int g=0;g<n;g++)charge(k,g,q[g]-'0',1);for(int l=2;l<=(k?B:2*B)&&2*l<=n+1;l++)for(int g=k?n-B:0;g<=min(n-l,k?n:B);g++){int c=block(q,l,g);if(c>=0)charge(k,g,c,1);}}
 }
 int block(string const&q,int l,int g){int L=0,R=0;while(L<l-1&&g-L>0&&q[g-L-1]==q[g-L+l-2])L++;while(L+R<l-1&&g+R+l<n&&q[g+R]==q[g+R+l])R++;return L+R>=l-1?q[g+l-1]-'0':-1;}
 void charge(int rev,int g,int c,int d){if(c<0||(rev?n-g:g)>B)return;int &a=cnt[rev?n-g:g][c];bool was=a>0;a+=d;if(a<0){cerr<<"negative count"<<endl;abort();}total+=was-(a>0);}
 void change_dir(int rev,string&old,int p,char c){string neu=old;neu[p]=c;
  charge(rev,p,old[p]-'0',-1);charge(rev,p,c-'0',+1);
  for(int l=2;l<=(rev?B:2*B)&&2*l<=n+1;l++){
   serial++;auto eval=[&](int g){if(g<0||g>n-l||(rev?n-g:g)>B||stamp[g]==serial)return;stamp[g]=serial;int a=block(old,l,g),b=block(neu,l,g);if(a!=b){charge(rev,g,a,-1);charge(rev,g,b,1);}};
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

int direct(string const&w,int B){auto a=bitfast(w,2*B);return score(Mask(a.begin(),a.begin()+B+1));}
int main(int argc,char **argv){mt19937_64 r(723924);int B=atoi(argv[1]),attempts=atoi(argv[2]),steps=atoi(argv[3]),n=5*B-1;
 int best=1000000,accepts=0;string bestw;
 auto start=chrono::steady_clock::now();
 for(int a=0;a<attempts;a++){
  string w=a%3==0?thue(n):gen(r,n);PrefixInc p(w,B);
  assert(p.total==direct(w,B));int sc=p.total;
  for(int j=0;j<steps;j++){
   int i=r()%n;char old=w[i],c='0'+(old-'0'+1+r()%3)%4;
   w[i]=c;if(!localSF(w,i)){w[i]=old;continue;}
   int before=p.total;p.change(i,c);int after=p.total;
   double temp=0.15+0.85*(1.0-(double)(j%1000)/1000);
   if(after<=before||generate_canonical<double,53>(r)<exp((before-after)/temp)){accepts++;sc=after;}else{w[i]=old;p.change(i,old);}
   if(j%100==0)assert(p.total==direct(w,B));
   if(sc<best){best=sc;bestw=w;assert(sf(w));assert(best==direct(w,B));cout<<"B "<<B<<" best "<<best<<" attempt "<<a<<" step "<<j<<endl;}
   if(best<2){cout<<"COUNTEREXAMPLE "<<bestw<<endl;return 1;}
  }
 }
 cout<<"B "<<B<<" min_observed "<<best<<" accepted "<<accepts<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" word "<<bestw<<endl;
}
