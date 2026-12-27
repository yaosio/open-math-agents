/* Hereditary exact d16 graph necessary conditions for a binary length21
 * distance>=10 code. Compile as PREPRUNE=geng_code_prune with nauty geng. */
#include "nauty.h"
int geng_code_prune(graph *g,int n,int maxn){(void)maxn;int d[32],sum=0;for(int i=0;i<n;i++){d[i]=POPCOUNT(g[i]);sum+=d[i];}if(12*sum>n*n+20*n-21*(n%2))return 1;for(int i=0;i<n;i++)if(d[i]>=4)for(int j=0;j<n;j++)if(d[j]>=3&&ISELEMENT(&g[i],j))return 1;return 0;}
