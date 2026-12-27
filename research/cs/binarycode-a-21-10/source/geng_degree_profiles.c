// Exact hereditary pruning by permitted final degree multisets.
// The interval of any already-present vertex's final degree is [d,d+maxn-n].
// A sorted greedy interval matching to a subset of a target degree multiset
// is necessary; if no target can match the current vertices, reject.
#include "nauty.h"
#include <stdlib.h>
#include <stdio.h>
static int loaded=0,N=0,cnt=0,profiles[2000][32];
int geng_degree_prune(graph*g,int n,int maxn){
 if(!loaded){loaded=1;N=maxn;const char*fn=getenv("A21_DEGREE_PROFILES");if(!fn){fprintf(stderr,"A21_DEGREE_PROFILES required\n");exit(1);}FILE*f=fopen(fn,"r");if(!f)exit(1);while(cnt<2000&&fscanf(f,"%d",&profiles[cnt][0])==1){for(int j=1;j<N;j++)if(fscanf(f,"%d",&profiles[cnt][j])!=1)exit(1);cnt++;}fclose(f);if(!cnt)exit(1);}
 int d[32],r=maxn-n;for(int i=0;i<n;i++){d[i]=POPCOUNT(g[i]);for(int j=i;j>0&&d[j]<d[j-1];j--){int v=d[j];d[j]=d[j-1];d[j-1]=v;}}
 for(int p=0;p<cnt;p++){int j=0,i=0;for(;i<n;i++){while(j<N&&profiles[p][j]<d[i])j++;if(j==N||profiles[p][j]>d[i]+r)break;j++;}if(i==n)return 0;}return 1;
}
