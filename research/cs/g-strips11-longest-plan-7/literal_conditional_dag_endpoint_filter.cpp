// Exact endpoint-aware order-only caps for acyclic conditional literal graph.
// Unconditional rows have no causal parent and may occur at any position.
#include<bits/stdc++.h>
using namespace std;using A=array<int,14>;
int main(int argc,char**argv){ifstream in(argv[1]);ofstream out(argv[2]);A mate,v,sg;int k,z;long long n=0,pairs=0,coarse=0,dualcut=0,remaining=0,orders=0;auto t0=chrono::steady_clock::now();
 while(in>>mate[0]){for(int j=1;j<14;j++)in>>mate[j];in>>k;int at=0;for(int j=0;j<14;j++)if(j<mate[j]){v[j]=v[mate[j]]=at++;sg[j]=0;sg[mate[j]]=1;}bool any=false;
  while(k--){in>>z;int C[14],s=0;for(int j=13;j>=0;j--){s+=z>>j&1;C[j]=s;}
   int terminal=0;for(int j=0;j<14;j++)if(z>>j&1&&sg[j])terminal|=1<<v[j];
   int caps[7][2]{};for(int i=0;i<14;i++)if(i<mate[i]){
    int j=mate[i],t=z>>i&1?i:j,u=t==i?j:i,a=v[i];for(int d=0;d<2;d++){
     int x=min(C[u],C[t]-d);if(x<1-d){caps[a][d]=-1000;continue;}int sum=2*x+d;if(j==i+1){int q=C[i];if((q&1)!=d)q--;sum=min(sum,q);}if(i==0&&j==1)sum=d?1:-1000;caps[a][d]=sum;
    }
   }
   int lam[7]{};
   auto val=[&](){int b1=0,b2=0,who=-1,ans=0;for(int j=0;j<14;j++){
    int w=4+((z>>j&1)?-lam[v[j]]:lam[v[j]]),d=w+(who==mate[j]?b2:b1);
    if(d>b1){b2=b1;b1=d;who=j;}else if(d>b2)b2=d;
    if(z>>j&1)ans+=d;
   }return ans;};
   vector<int>D;for(int d=1;d<128;d++)if(__builtin_popcount((unsigned)d)&1){pairs++;int u=0;for(int j=0;j<7;j++)u+=caps[j][d>>j&1];if(u<51)coarse++;else D.push_back(d);}
   // Optimize exact affine dual for a representative surviving endpoint,
   // transfer the resulting inequality to every endpoint in this term.
   vector<int>alive=D;
   for(int round=0;round<3&&!alive.empty();round++){
    int d=alive[alive.size()/2];fill(lam,lam+7,0);auto value=[&](){int q=val();for(int j=0;j<7;j++)if(d>>j&1)q+=lam[j];return q;};int best=value();
    for(int sweep=0;sweep<2;sweep++){int prev=best;for(int j=0;j<7;j++){int c=lam[j];for(int q=-8;q<=8;q++){lam[j]=q;int v=value();if(v<best){best=v;c=q;}}lam[j]=c;}if(best==prev)break;}
    int b=val();vector<int>next;for(int d:alive){int q=b;for(int j=0;j<7;j++)if(d>>j&1)q+=lam[j];if(q<204)dualcut++;else next.push_back(d);}if(next.size()==alive.size())break;alive.swap(next);
   }
   for(int d:alive){out<<n<<" "<<z<<" "<<(terminal^d)<<"\n";remaining++;any=true;}
  }orders+=any;n++;if(n%5000==0)cout<<"PROGRESS "<<n<<" endpoint reps "<<pairs<<" coarse "<<coarse<<" dual "<<dualcut<<" remaining "<<remaining<<" orders "<<orders<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 cout<<"DONE "<<n<<" endpoint reps "<<pairs<<" coarse "<<coarse<<" dual "<<dualcut<<" remaining "<<remaining<<" orders "<<orders<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
