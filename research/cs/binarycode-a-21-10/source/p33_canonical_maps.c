#include <stdio.h>
#include <string.h>
#include "nauty.h"
int main(int argc,char**argv){FILE*f=fopen(argv[1],"r"),*o=fopen(argv[2],"w");char s[128];int n=23,m=SETWORDSNEEDED(n);graph G[23],H[23];int lab[23],ptn[23],orbits[23];static DEFAULTOPTIONS_GRAPH(options);statsblk stats;options.getcanon=TRUE;
while(fscanf(f,"%127s",s)==1){EMPTYGRAPH(G,m,n);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if(((s[1+k/6]-63)>>(5-k%6))&1)ADDONEEDGE(G,i,j,m);densenauty(G,lab,ptn,orbits,&options,&stats,m,n,H);
fputc(63+n,o);int z=0,b=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){z=(z<<1)|ISELEMENT(GRAPHROW(H,i,m),j);if(++b==6){fputc(63+z,o);z=b=0;}}if(b)fputc(63+(z<<(6-b)),o);for(int i=0;i<n;i++)fprintf(o," %d",lab[i]);fputc('\n',o);
}fclose(f);fclose(o);}
