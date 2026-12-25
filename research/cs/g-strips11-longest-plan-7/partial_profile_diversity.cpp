// Constructive heuristic: evolve hard partial-goal distances rather
// than only endpoint diameter, using exact ternary min transform.
#define main prefix_main
#include "prefix_collect.cpp"
#undef main
struct Rec{Node a;array<int,8>D{};int g=0,size=0;};
int P3[8],fullcode[128],nz[2187],lo[2187],hi[2187],kids[2187];vector<int>order;
void init(){n=7;N=128;L=51;full=~U(0);P3[0]=1;for(int i=1;i<=7;i++)P3[i]=3*P3[i-1];
 for(int u=0;u<128;u++)for(int p=0;p<14;p++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<14;e++)OLD[e]=T[e^1];
 for(int s=0;s<128;s++)for(int i=0;i<7;i++)if(s>>i&1)fullcode[s]+=P3[i];
 for(int z=0;z<2187;z++){int c=z,free=0,first=-1;for(int i=0;i<7;i++){if(c%3==2){free++;if(first<0)first=i;}c/=3;}nz[z]=7-free;if(first>=0){lo[z]=z-2*P3[first];hi[z]=z-P3[first];order.push_back(z);}}
 sort(order.begin(),order.end(),[](int a,int b){return nz[a]>nz[b];});
}
Rec eval(Node const&a){Rec r;r.a=a;auto m=masks(a);int d[128];r.D[7]=distances(m,0,d);uint8_t z[2187];fill(z,z+2187,255);for(int s=0;s<128;s++){z[fullcode[s]]=d[s];if(d[s]!=255){r.size++;if(d[s]==r.D[7])r.g=s;}}
 for(int i:order){z[i]=min(z[lo[i]],z[hi[i]]);if(z[i]!=255)r.D[nz[i]]=max(r.D[nz[i]],int(z[i]));}return r;}
void mutate(Node&a,mt19937&rng,int k){for(int i=0;i<k;i++){int e=rng()%14,p=rng()%14;if(e==p)continue;
 if(rng()%2==0&&a.a[e]){unsigned q=a.a[e];int j=rng()%__builtin_popcount(q);while(j--)q&=q-1;a.a[e]&=~(1u<<__builtin_ctz(q));}else if(rng()%3==0&&a.a[e]){unsigned q=a.a[e];int j=rng()%__builtin_popcount(q);while(j--)q&=q-1;a.a[e]&=~(1u<<__builtin_ctz(q));add(a,p,e);}else add(a,p,e);
 }}
int main(int argc,char**argv){init();int target=atoi(argv[1]),trials=atoi(argv[2]),seed=atoi(argv[3]);mt19937 rng(seed);vector<Rec>pool;unordered_set<string>seen;map<array<int,5>,int>classes;
 auto score=[&](Rec const&r){return tuple(r.D[target],r.D[7],r.D[4],r.D[3],r.D[2]);};Rec best;int maxfull=0;long long tested=0;
 auto save=[&](Rec const&x){if(x.D[7]>=51){output(x.a,x.g,x.D[7]);return true;}if(x.D[7]>maxfull){maxfull=x.D[7];cout<<"FULLBEST "<<maxfull<<" k "<<target<<" tested "<<tested<<endl;}
  if(score(x)>score(best)){best=x;cout<<"PROFILE "<<target<<" value "<<x.D[target]<<" full "<<x.D[7]<<" D ";for(int i=1;i<=7;i++)cout<<x.D[i]<<" ";cout<<"tested "<<tested<<endl;ofstream f("partial-profile-best-"+to_string(seed)+".rules");for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(x.a.a[e]>>p&1)f<<p<<" "<<e<<"\n";}
  array<int,5>c={x.D[2],x.D[3],x.D[4],x.D[7]/3,x.size/8};auto[it,fresh]=classes.emplace(c,pool.size());if(fresh){pool.push_back(x);}else if(score(x)>score(pool[it->second])||rng()%20==0){pool[it->second]=x;}
  return false;
 };
 auto check=[&](Node const&a){if(!seen.insert(key(a)).second)return false;tested++;return save(eval(a));};
 for(int i=4;i<argc;i++){ifstream f(argv[i]);Node a;int p,e;while(f>>p>>e)add(a,p,e);if(check(a))return 0;}
 assert(!pool.empty());int cursor=0;auto t=chrono::steady_clock::now();
 for(int j=0;j<trials;j++){Node a;if(rng()%4==0)a=best.a;else if(rng()%3==0)a=pool[cursor].a;else a=pool[rng()%pool.size()].a;
  if(rng()%20==0){int s=rng()%128;Node b;for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(a.a[e]>>p&1)add(b,p^(s>>(p/2)&1),e^(s>>(e/2)&1));a=b;}
  else mutate(a,rng,1+(rng()%3==0)+(rng()%10==0)+2*(rng()%50==0));
  if(check(a))return 0;cursor=classes.size()>0?rng()%pool.size():0;
  if(j&&j%50000==0)cout<<"PROGRESS "<<j<<" tested "<<tested<<" categories "<<pool.size()<<" best target "<<best.D[target]<<" full "<<maxfull<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"HEURISTIC DONE tested "<<tested<<" categories "<<pool.size()<<" best D"<<target<<" "<<best.D[target]<<" full "<<maxfull<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
