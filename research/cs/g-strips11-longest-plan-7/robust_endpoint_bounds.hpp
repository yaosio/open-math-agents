// Included after Mask/U/helpers. Only for n=7 and L=51; conditional
// on actual target reachable. A is the available supergraph, M guaranteed.
long long endpointCalls=0,endpointCuts=0,blockCalls=0,blockCuts=0;
bool seed_endpoint_refute(int target,int const*F,int const*J,int threshold=51,int cap1=7,int cap2=28){
 endpointCalls++;U bad1=0,bad2=0;
 for(int s=0;s<N;s++){if(F[s]<=cap1&&J[s]>threshold-1-cap1)bad1|=bit(s);if(F[s]<=cap2&&J[s]>threshold-1-cap2)bad2|=bit(s);}
 for(int i=0;i<7;i++){U a=T[2*i+(target>>i&1)];if(!(a&bad1))return true;for(int j=i+1;j<7;j++)if(!(a&T[2*j+(target>>j&1)]&bad2))return true;}return false;
}
int robust_blocks(Mask const&m,int target,int const*F,bool reverse=false){
 blockCalls++;U reachable=0;for(int s=0;s<N;s++)if(F[s]!=255)reachable|=bit(s);
 U sub[128];sub[0]=reachable;for(int s=1;s<128;s++){int i=__builtin_ctz(s);sub[s]=sub[s^(1<<i)]&T[2*i+(target>>i&1)];}
 int C[128];fill(C,C+128,255);C[127]=0;
 for(int s=126;s>=0;s--){int k=__builtin_popcount(s),free=7-k;unsigned rest=127^s;
 auto activation=[&](int B){U seen=sub[s|B],fr=seen;int width=__builtin_popcount((unsigned)B),cap=width==1?free:free*(free+1)/2;
 for(int d=0;fr;d++){if(seen==sub[s])return min(d,cap);U q=0;for(unsigned x=rest;x;x&=x-1){int i=__builtin_ctz(x),h=1<<i;if(!reverse)q|=((fr>>h)&m[2*i+1])|((fr<<h)&m[2*i]);else q|=((fr<<h)&m[2*i+1]<<h)|((fr>>h)&m[2*i]>>h);}
 fr=q&sub[s]&~seen;seen|=fr;}return 255;};
 for(unsigned i=rest;i;i&=i-1){int a=i&-i;if(C[s|a]<255){int d=activation(a);if(d<255)C[s]=min(C[s],d+C[s|a]);}
 for(unsigned j=i&(i-1);j;j&=j-1){int B=a|(j&-j);if(C[s|B]<255){int d=activation(B);if(d<255)C[s]=min(C[s],d+C[s|B]);}}}
 if(k<=2&&C[s]<255){int seed=k==0?0:k==1?7:28;if(seed+C[s]<51)return seed+C[s];}
 }return 255;
}
