#include <bits/stdc++.h>
using namespace std;string w;int m;long long total=0,nodes=0;bool sf_append(){int n=w.size();for(int l=1;2*l<=n;l++)if(w.compare(n-2*l,l,w,n-l,l)==0)return false;return true;}
bool check(){int count=0;for(int g=0;g<=m;g++)for(char c='0';c<='3';c++){if(g&&w[g-1]==c||w[g]==c)continue;string t=w;t.insert(t.begin()+g,c);bool ok=false;for(int a=0;a<=g&&!ok;a++)for(int l=max(2,g-a+1);a+l-1<=m&&a+2*l<=(int)t.size();l++)if(t.compare(a,l,t,a+l,l)==0){ok=true;break;}count+=ok;}return count<=m;}
bool rec(int k){nodes++;if((int)w.size()==2*m+1){total++;return check();}for(int c=0;c<min(4,k+1);c++){w+='0'+c;if(sf_append()&&!rec(max(k,c+1)))return false;w.pop_back();}return true;}
int main(int argc,char**argv){m=atoi(argv[1]);auto t=chrono::steady_clock::now();bool ok=rec(0);cout<<"m "<<m<<" result "<<ok<<" full "<<total<<" nodes "<<nodes<<" duration "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
