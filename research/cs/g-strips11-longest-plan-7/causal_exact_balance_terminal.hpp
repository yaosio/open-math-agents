// Include after prefix_collect and before dfs: n,N,L,full,goal and S.
// Necessary bounds for any all-variable-use shortest L-prefix.
// Exclusive excursion chains, feedback-set counting, exact sign balance.
long long balancecapCut=0,balancefeedbackCut=0,balanceWindowCut=0,balanceTest=0;
bool generalbalance(S const&s){
 balanceTest++;const int P=2*n;int terminal=0;for(int i=0;i<n;i++)terminal|=1<<(2*i+(goal>>i&1));
 int out[14]{},reach[14]{},b[14]{},mate[14];int edges=0,cyc=0;
 for(int e=0;e<P;e++){unsigned q=s.a[e]&~(1u<<(e^1));while(q){int p=__builtin_ctz(q);q&=q-1;out[p]|=1<<e;edges++;}}
 auto closure=[&](int blocked,int*R){for(int i=0;i<P;i++)R[i]=(blocked>>i&1)?0:out[i]&~blocked;for(int j=0;j<P;j++)if(!(blocked>>j&1))for(int i=0;i<P;i++)if(R[i]>>j&1)R[i]|=R[j];};
 closure(0,reach);for(int p=0;p<P;p++){mate[p]=p^1;bool cycle=reach[p]>>p&1;cyc+=cycle;int tc=__builtin_popcount((unsigned)((reach[p]|1<<p)&terminal));b[p]=(!s.a[p]||!tc)?0:cycle?L:tc;}
 auto balance=[&](){bool changed=false;for(int i=0;i<n;i++){int t=2*i+(goal>>i&1),u=t^1,d=goal>>i&1,x=min(b[u],b[t]-d);if(x<b[u]){b[u]=x;changed=true;}if(x+d<b[t]){b[t]=x+d;changed=true;}}return changed;};
 auto reject=[&](){int B[7],sum=0;for(int i=0;i<n;i++){int t=2*i+(goal>>i&1),u=t^1,d=goal>>i&1;if(b[u]<1-d)return true;int q=b[t]+b[u];
  if(!(reach[t]>>u&1)&&!(reach[u]>>t&1)){int m=__builtin_popcount((unsigned)((reach[t]|reach[u]|1<<t|1<<u)&terminal));if((m&1)!=d)m--;q=min(q,m);}
  if(q<2-d)return true;sum+=q;B[i]=q;}
  if(sum<L)return true;
  if(n==7){sort(B,B+7);constexpr int M[8]={0,1,3,7,15,29,39,127};int q=0;for(int k=1;k<=7;k++){q+=B[k-1];if((q+1)*M[7-k]+q<L){balanceWindowCut++;return true;}}}
  return false;
 };
 balance();if(reject()){balancecapCut++;return true;}
 // Dense strongly cyclic domains tend to have no finite anchors;
 // skip expensive tests if nothing can be gained.
 int anchored=0;for(int i=0;i<P;i++)anchored+=b[i]<L;
 if(!anchored||!cyc||edges>55)return false;
 int R[14][14]{};bool made[14]{};
 for(int round=0;round<P;round++){
  bool change=false;
  for(int q=0;q<P;q++)if(b[q]<L&&(reach[q]>>q&1)){
   if(!made[q]){closure(1<<q,R[q]);made[q]=true;}
   for(int p=0;p<P;p++)if(p!=q&&(reach[p]>>p&1)&&(reach[p]>>q&1)&&(reach[q]>>p&1)&&!(R[q][p]>>p&1)){
    int cap=b[q]+__builtin_popcount((unsigned)((R[q][p]|1<<p)&terminal));if(cap<b[p]){b[p]=cap;change=true;}
   }
  }
  change|=balance();if(!change)break;
  if(reject()){balancefeedbackCut++;return true;}
 }
 return false;
}
