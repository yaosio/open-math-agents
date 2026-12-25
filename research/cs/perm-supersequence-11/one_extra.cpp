#define main insertion_profile_main
#include "insertion_profile.cpp"
#undef main
int main(int ac,char**av){for(int i=1;i<ac;i++){ifstream f(av[i]);vector<int>w;for(int v;f>>v;)w.push_back(v-1);U m=profile(w);I best=0;int x0=-1,p0=-1;
 for(int x=0;x<N;x++)for(int p=0;p<=int(w.size());p++)if(rescue[x][p]>best){best=rescue[x][p];x0=x;p0=p;}
 cout<<av[i]<<" missing "<<m<<" best rescue "<<best<<" at "<<p0<<" symbol "<<x0+1<<endl;if(best==m&&m){w.insert(w.begin()+p0,x0);save(string("one-extra-")+to_string(i)+".txt",w,0);}}
}
