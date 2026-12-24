// Try removing a cover of target Q. If a stronger-budget parent P is
// already hard earlier, and both P outcomes entail Q, Q can be proved
// via one pattern-forcing comparison rather than all of its first moves.
#define main fast_search_main
#include "fast_search.cpp"
#undef main
struct Row{P p;int sid,id,b,g,e;};
int edges(const P&p){int e=0;for(int i=0;i<p.n;i++)e+=pc(p.a[i]);return e;}
bool embRec(const P&p,const P&q,U left,array<U,16> cand){
 if(!left)return true;int i=-1,best=100;U all=0;
 for(U z=left;z;z&=z-1){int x=low(z);all|=cand[x];int c=pc(cand[x]);if(c<best){best=c;i=x;}}
 if(pc(all)<pc(left)||i<0)return false;
 U rest=left^bit(i);
 for(U z=cand[i];z;z&=z-1){int y=low(z);auto cc=cand;bool ok=true;
  for(U w=rest;w;w&=w-1){int k=low(w);cc[k]&=~bit(y);if(p.a[i]&bit(k))cc[k]&=q.a[y];if(p.b[i]&bit(k))cc[k]&=q.b[y];if(!cc[k]){ok=false;break;}}
  if(ok&&embRec(p,q,rest,cc))return true;
 }
 return false;
}
bool embeds(const P&p,const P&q){
 if(p.n!=q.n||p.k!=q.k||edges(p)>edges(q))return false;array<U,16>cand{};
 for(int i=0;i<p.n;i++){for(int j=0;j<q.n;j++)if(pc(p.a[i])<=pc(q.a[j])&&pc(p.b[i])<=pc(q.b[j]))cand[i]|=bit(j);if(!cand[i])return false;}
 return embRec(p,q,p.full(),cand);
}
P removeHasse(P q,int x,int y,bool full){
 if(!full){q.a[x]&=~bit(y);q.transpose();return q;}
 P p;p.n=q.n;p.k=q.k;
 for(int i=0;i<q.n;i++)for(U z=q.a[i];z;z&=z-1){int j=low(z);if(!(q.a[i]&q.b[j])&&(i!=x||j!=y))p.a[i]|=bit(j);}
 for(int j=0;j<p.n;j++)for(int i=0;i<p.n;i++)if(p.a[i]&bit(j))p.a[i]|=p.a[j];
 p.transpose();return p;
}
int main(){
 ifstream in("forcing-all-rows.txt");vector<Row>A;unordered_map<H,vector<int>>idx;int sid,id,n,k,b,g,x;
 while(in>>sid>>id>>n>>k>>b>>g){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){in>>x;p.a[i]=x;}p.transpose();int i=A.size();A.push_back({p,sid,id,b,g,edges(p)});idx[hashp(p)].push_back(i);}
 long long tries=0,founds=0,earlier=0,later=0,hits=0,groups=0,noniso=0;auto start=chrono::steady_clock::now();
 for(int i=0;i<int(A.size());i++){
  auto&r=A[i];auto&q=r.p;if(!r.g||q.n<9)continue;bool found=false;
  for(int x=0;x<q.n&&!found;x++)for(U z=q.a[x];z&&!found;z&=z-1){
   int y=low(z);if(q.a[x]&q.b[y])continue;
   for(bool full:{false,true}){
    P p=removeHasse(q,x,y,full);tries++;
    if(p.child(x,y).a!=q.a)continue;
    auto it=idx.find(hashp(p));if(it==idx.end())continue;
    int prev=-1,laterId=-1;
    for(int j:it->second)if(A[j].b>=r.b+1&&equiv(p,A[j].p)){founds++;if(j<i){prev=j;break;}else laterId=j;}
    if(prev<0&&laterId<0)continue;
    P other=p.child(y,x);bool exact=equiv(q,other);
    if(!exact&&!embeds(q,other)&&!(q.n+1==2*q.k&&embeds(q.dual(),other)))continue;
    if(prev>=0){earlier++;hits++;groups+=r.g;noniso+=!exact;found=true;
      cout<<"hit target "<<r.sid<<" "<<r.id<<" source "<<A[prev].sid<<" "<<A[prev].id<<" n "<<q.n<<" b "<<r.b<<" g "<<r.g<<" x "<<x<<" y "<<y<<" full "<<full<<" exact "<<exact<<endl;
      break;
    }else {later++;cout<<"later target "<<r.sid<<" "<<r.id<<" source "<<A[laterId].sid<<" "<<A[laterId].id<<" n "<<q.n<<" b "<<r.b<<" g "<<r.g<<" x "<<x<<" y "<<y<<" full "<<full<<" exact "<<exact<<endl;}
   }
  }
 }
 cout<<"rows "<<A.size()<<" tries "<<tries<<" candidates "<<founds<<" earlier hits "<<hits<<" groups "<<groups<<" noniso "<<noniso<<" later candidates "<<later<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
