// Fixed A positions -> exact globally optimal B interval stabbing.
// The two-symbol interval clauses are exact. A-gap count 1 places A at
// middle slot, 2 at outer slots, allowing ABA/BAB order patterns.
#include<bits/stdc++.h>
using namespace std;struct Cl{int al,ar,bl,br;};int L,a,b,nc;vector<int>base,init;vector<Cl>C;
struct Result{int score,bad,A,B;vector<int>word;};
bool valid(vector<int> const&w){int L=w.size();if(L>120)return false;uint8_t N[128][11],F[2048]{};fill(N[L],N[L]+11,L+1);fill(N[L+1],N[L+1]+11,L+1);for(int p=L-1;p>=0;p--){memcpy(N[p],N[p+1],11);N[p][w[p]-1]=p+1;}for(int m=1;m<2048;m++){int v=0;for(int q=m;q;q&=q-1){int x=__builtin_ctz(q);v=max(v,int(N[F[m^(1<<x)]][x]));}F[m]=v;}return F[2047]<=L;}
Result eval(vector<uint8_t> const&X,bool build=false){int slots=3*(L+1),lastA[384],prevFree[384];uint8_t AA[384]{},BB[384]{};int ac=0,bc=0,bad=0;
 for(int g=0;g<=L;g++){ac+=X[g];if(X[g]==1)AA[3*g+1]=1;else if(X[g]==2)AA[3*g]=AA[3*g+2]=1;}
 int la=-1,pf=-1;for(int p=0;p<slots;p++){if(AA[p])la=p;else pf=p;lastA[p]=la;prevFree[p]=pf;}
 int hit=-1;
 for(auto c:C){if(c.al<=c.ar&&lastA[c.ar]>=c.al)continue;if(c.bl>c.br){bad++;continue;}if(hit>=c.bl)continue;int q=prevFree[c.br];if(q<c.bl){bad++;continue;}hit=q;BB[q]=1;bc++;}
 Result Z{bad*500+L+ac+bc,bad,ac,bc,{}};
 if(build&&!bad){for(int g=0;g<=L;g++){for(int j=0;j<3;j++){int p=3*g+j;if(AA[p])Z.word.push_back(a);if(BB[p])Z.word.push_back(b);}if(g<L)Z.word.push_back(base[g]);}
  assert(valid(Z.word));}
 return Z;
}
int main(int ac,char**av){int seed=atoi(av[1]),steps=atoi(av[2]),trials=atoi(av[3]);ifstream f(av[4]);f>>L>>a>>b>>nc;base.resize(L);init.resize(L+1);for(auto&x:base)f>>x;for(auto&x:init)f>>x;C.resize(nc);for(auto&c:C)f>>c.al>>c.ar>>c.bl>>c.br;
 mt19937 rng(seed);vector<uint8_t>X(init.begin(),init.end()),bestX=X;auto Z=eval(X,true);int best=Z.score,btot=Z.bad?999:Z.score,stall=0;long long ev=1;auto st=chrono::steady_clock::now();
 if(!Z.bad&&Z.score<=100){ofstream o("answer-greedy-b-"+to_string(seed)+".txt");for(int x:Z.word)o<<x<<" ";o<<"\n";cout<<"FOUND initial "<<Z.score<<endl;return 0;}
 auto randomMove=[&](vector<uint8_t>&Y){int type=rng()%8;int p=rng()%(L+1),q=rng()%(L+1);if(type<6){int tries=0;while(!Y[p]&&++tries<30)p=rng()%(L+1);tries=0;while(Y[q]>=2&&++tries<30)q=rng()%(L+1);if(Y[p]&&Y[q]<2&&p!=q){Y[p]--;Y[q]++;}}else if(type==6){if(Y[p]<2)Y[p]++;}else if(Y[p])Y[p]--;};
 for(int i=0;i<steps;i++){
  int val=INT_MAX;vector<uint8_t>Ybest;int ties=0;
  for(int j=0;j<trials;j++){
   auto Y=X;randomMove(Y);if(j%8==0)randomMove(Y);if(Y==X)continue;auto Q=eval(Y);ev++;
   if(Q.score<val|| (Q.score==val&&rng()%++ties==0)){Ybest=Y;if(Q.score<val){val=Q.score;ties=1;}}
   if(!Q.bad&&Q.score<btot){btot=Q.score;if(btot<=100){auto W=eval(Y,true);ofstream o("answer-greedy-b-"+to_string(seed)+".txt");for(int x:W.word)o<<x<<" ";o<<"\n";cout<<"FOUND "<<btot<<" step "<<i<<" eval "<<ev<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;return 0;}}
  }
  if(Ybest.empty())continue;X=move(Ybest);
  if(val<best){best=val;bestX=X;stall=0;}else stall++;
  if(stall>100||val>best+1000){X=bestX;for(int j=0;j<3;j++)randomMove(X);stall=0;}
 }
 cout<<"END "<<av[4]<<" best valid "<<btot<<" eval "<<ev<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
