// Given a hypothetical new rule, if each possible early attainment of
// some reachable seed would then have a guaranteed <=50 complete path,
// this rule is impossible in an exact-51 completion.
long long seedLookCalls=0,seedLookDeleted=0,seedLookCuts=0;
void seed_bad_rules(int target,int const*F,int const*J,uint16_t *bad,bool reverse,int threshold=51,int cap1=7,int cap2=28){
 U A[2]{},B[2]{};for(int s=0;s<N;s++){if(F[s]<=cap1&&J[s]>threshold-1-cap1)A[0]|=bit(s);if(F[s]<=cap2&&J[s]>threshold-1-cap2)A[1]|=bit(s);if(J[s]<=threshold-2-cap1)B[0]|=bit(s);if(J[s]<=threshold-2-cap2)B[1]|=bit(s);}
 vector<U>need[2];auto add=[&](int k,U v){if(!v)return;for(U w:need[k])if((w&v)==w)return;auto&z=need[k];z.erase(remove_if(z.begin(),z.end(),[&](U w){return (w&v)==v;}),z.end());z.push_back(v);};
 for(int i=0;i<7;i++){U a=T[2*i+(target>>i&1)];add(0,a&A[0]);for(int j=i+1;j<7;j++)add(1,a&T[2*j+(target>>j&1)]&A[1]);}
 for(int k=0;k<2;k++)for(int e=0;e<14;e++){
  int sh=1<<(e/2);U b=OLD[e]&((e&1)?B[k]>>sh:B[k]<<sh);if(!b)continue;
  for(U w:need[k])if((w&b)==w){unsigned guards=0x3fff;for(U v=w;v;v&=v-1)guards&=truth[first(v)];guards&=~(1u<<e);
   if(!reverse)bad[e]|=guards;else {for(unsigned x=guards;x;x&=x-1){int p=__builtin_ctz(x);bad[e^1]|=1u<<(p/2==e/2?p^1:p);}}
  }
 }
}
int seed_lookahead(S&s,Mask const&a,Mask const&m,int const*F){
 if(n!=7||L!=51)return 0;seedLookCalls++;int R[128],H[128],J[128];distances(a,goal,R,true);distances(m,0,H);distances(m,goal,J,true);
 uint16_t bad[14]{};seed_bad_rules(goal,F,J,bad,false);seed_bad_rules(0,R,H,bad,true);
 bool changed=false;for(int e=0;e<14;e++)if(bad[e]&s.a[e]){seedLookDeleted+=__builtin_popcount(bad[e]&s.a[e]);if(!del(s,e,bad[e])){seedLookCuts++;return -1;}changed=true;}return changed;
}
