// Exact enumeration of all local radial profiles satisfying sphere capacity.
// Floating pricing for candidate columns; integer pricing for exact dual audit.
#include<bits/stdc++.h>
using namespace std;int S[8]={1,14,84,280,560,672,448,128};int d[8];vector<array<uint8_t,7>> P;
int h(int i){return S[i]-(i+1)*d[i]-(i?2*(8-i)*d[i-1]:0)-(i<7?(i+1)*d[i+1]:0);}
void make(){for(int cat=0;cat<3;cat++){d[0]=cat==0;d[1]=cat==1;for(d[2]=0;d[2]<=7-7*d[0]-d[1];d[2]++)for(d[3]=0;d[3]<=28;d[3]++){if(h(1)<0||h(2)<0)continue;for(d[4]=0;d[4]<=70;d[4]++){if(h(3)<0)continue;for(d[5]=0;d[5]<=100;d[5]++){if(h(4)<0)continue;int rem=100-accumulate(d,d+6,0);for(d[6]=max(0,rem-16);d[6]<=rem;d[6]++){d[7]=rem-d[6];if(h(5)<0||h(6)<0||h(7)<0)continue;int t=0;for(int i=0;i<8;i++)t+=i*d[i];if(t<441||t>490)continue;array<uint8_t,7>v;v[0]=cat;for(int i=0;i<6;i++)v[i+1]=d[i+2];P.push_back(v);}}}}}}
template<class T>struct Score{
 T lin[3][6],q[6][6],constant[3],hist[50];T fast[3][8][29][71]; // precompute first triple of radii
 Score(){for(int c=0;c<3;c++)cin>>constant[c];for(auto&v:lin)for(T&x:v)cin>>x;for(int i=0;i<6;i++)for(int j=i;j<6;j++)cin>>q[i][j];for(T &x:hist)cin>>x;
 for(int c=0;c<3;c++)for(int a=0;a<8;a++)for(int b=0;b<29;b++)for(int z=0;z<71;z++)fast[c][a][b][z]=constant[c]+lin[c][0]*a+lin[c][1]*b+lin[c][2]*z+q[0][0]*a*a+q[0][1]*a*b+q[0][2]*a*z+q[1][1]*b*b+q[1][2]*b*z+q[2][2]*z*z;}
 inline T val(const array<uint8_t,7>&p)const{int c=p[0],a=p[1],b=p[2],z=p[3],u=p[4],v=p[5],w=p[6];int t=(c==1)+2*a+3*b+4*z+5*u+6*v+7*w;return hist[t-441]+fast[c][a][b][z]+u*(lin[c][3]+q[0][3]*a+q[1][3]*b+q[2][3]*z+q[3][3]*u+q[3][4]*v+q[3][5]*w)+v*(lin[c][4]+q[0][4]*a+q[1][4]*b+q[2][4]*z+q[4][4]*v+q[4][5]*w)+w*(lin[c][5]+q[0][5]*a+q[1][5]*b+q[2][5]*z+q[5][5]*w);}
};
void print(int i){cout<<i;for(int x:P[i])cout<<" "<<x;cout<<"\n";}
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);make();cout<<"READY "<<P.size()<<endl;string tag;while(cin>>tag){if(tag=="Q")break;if(tag=="S"){int n;cin>>n;mt19937 r(20261229);for(int i=0;i<n;i++)print(r()%P.size());cout<<"END"<<endl;}
 else if(tag=="D"){int count;cin>>count;auto score=make_unique<Score<double>>();priority_queue<pair<double,int>,vector<pair<double,int>>,greater<pair<double,int>>>best;for(int i=0;i<(int)P.size();i++){double v=score->val(P[i]);if(v<=1e-9)continue;if((int)best.size()<count)best.push({v,i});else if(v>best.top().first){best.pop();best.push({v,i});}}cout<<"COUNT "<<best.size()<<endl;while(!best.empty()){auto[v,i]=best.top();best.pop();cout<<setprecision(17)<<v<<" ";print(i);}cout<<"END"<<endl;}
 else if(tag=="F"){long long lim;cin>>lim;auto score=make_unique<Score<long long>>();long long n=0;for(int i=0;i<(int)P.size();i++)if(score->val(P[i])>=-lim){print(i);n++;}cout<<"TOTAL "<<n<<endl;}
 else if(tag=="T"){auto score=make_unique<Score<long long>>();long long mx[3][50];for(auto &r:mx)fill(r,r+50,LLONG_MIN);for(auto&p:P){int t=(p[0]==1);for(int j=1;j<=6;j++)t+=(j+1)*p[j];mx[p[0]][t-441]=max(mx[p[0]][t-441],score->val(p));}cout<<"TMAX";for(auto&r:mx)for(long long x:r)cout<<" "<<x;cout<<endl;}
 else if(tag=="I"){auto score=make_unique<Score<long long>>();long long mx[3]={LLONG_MIN,LLONG_MIN,LLONG_MIN};for(auto&p:P)mx[p[0]]=max(mx[p[0]],score->val(p));cout<<"MAX "<<mx[0]<<" "<<mx[1]<<" "<<mx[2]<<endl;}else return 2;}}
