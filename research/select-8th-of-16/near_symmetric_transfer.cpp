// For a hard state P and query x,y, each child entails the intersection
// Q=A ∩ swap(x,y,C), where A=P+x<y and C=P+y<x. Thus Q is hard with
// one fewer allowed comparison. Probe exact isomorphism hits in later
// graph nodes; chronological restriction rules out circular use.
#define main fast_search_main
#include "fast_search.cpp"
#undef main
struct Row{P p;int sid,id,b,g,e;};
P permuteSwap(P p,int x,int y){
 auto f=[&](int i){return i==x?y:i==y?x:i;};
 P q;q.n=p.n;q.k=p.k;for(int i=0;i<p.n;i++)for(U z=p.a[i];z;z&=z-1)q.a[f(i)]|=bit(f(low(z)));q.transpose();return q;
}
int edges(const P&p){int e=0;for(int i=0;i<p.n;i++)e+=pc(p.a[i]);return e;}
int main(){
 ifstream in("forcing-all-rows.txt");assert(in);vector<Row>A;unordered_map<H,vector<int>>idx;
 int sid,id,n,k,b,g,x;while(in>>sid>>id>>n>>k>>b>>g){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){in>>x;p.a[i]=x;}p.transpose();int i=A.size();A.push_back({p,sid,id,b,g,edges(p)});idx[hashp(p)].push_back(i);}
 long long tries=0,cands=0,iso=0,hits=0,groups=0,sym=0;vector<int>hit(A.size(),-1);auto start=chrono::steady_clock::now();
 for(int i=0;i<int(A.size());i++){
  auto&r=A[i];auto&p=r.p;if(r.b<1||p.n<9)continue;
  for(int x=0;x<p.n;x++)for(int y=x+1;y<p.n;y++){
    if((p.a[x]|p.b[x])&bit(y))continue;tries++;
    P a=p.child(x,y),c=permuteSwap(p.child(y,x),x,y),q=a;
    for(int k=0;k<q.n;k++)q.a[k]&=c.a[k];
    int e=edges(q);if(e<=r.e)continue;cands++;q.transpose();
    bool exactSym=q.a==a.a&&q.a==c.a;if(exactSym)sym++;
    auto it=idx.find(hashp(q));if(it==idx.end())continue;
    for(int j:it->second){auto&t=A[j];if(j<=i||t.b>r.b-1||hit[j]>=0||!t.g)continue;
      if(equiv(q,t.p)){iso++;hit[j]=i;hits++;groups+=t.g;
       cout<<"hit target "<<t.sid<<" "<<t.id<<" source "<<r.sid<<" "<<r.id<<" n "<<p.n<<" targetb "<<t.b<<" sourceb "<<r.b<<" groups "<<t.g<<" x "<<x<<" y "<<y<<" exactSym "<<exactSym<<endl;}
    }
  }
 }
 cout<<"rows "<<A.size()<<" tries "<<tries<<" candidates "<<cands<<" exactSym "<<sym<<" hits "<<hits<<" groups "<<groups<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
