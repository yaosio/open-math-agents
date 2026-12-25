#define main saved_mass_main
#include "literal_acyclic_toposort_mass.cpp"
#undef main
long long ncontrol=0,ngraph=0;
void verify(A const&mate,int n){
 int var[14]{},m=0;for(int i=0;i<n;i++)if(i<mate[i])var[i]=var[mate[i]]=m++;
 vector<vector<int>>rows(n);for(int j=0;j<n;j++){for(int a=0;a<(1<<j);a++){
  bool ok=true;for(int p=0;p<j;p++)if(a>>p&1){if(var[p]==var[j]||(mate[p]<j&&(a>>mate[p]&1)))ok=false;}if(ok)rows[j].push_back(a);
 }if(mate[j]<j)rows[j].push_back(1<<mate[j]);}
 long long H=1;for(int i=1;i<=n;i++)H=lcm(H,(long long)i);U den=1;for(int i=0;i<n;i++)den*=H;
 U raw=0;int parents[14];auto rec=[&](auto&&self,int i)->void{if(i==n){U p=den;for(int k=0;k<n;k++){int a=0;for(int j=k;j<n;j++)a+=(parents[j]>>k)==0;assert(a>0&&p%a==0);p/=a;}raw+=p;ngraph++;return;}for(int b:rows[i]){parents[i]=b;self(self,i+1);}};rec(rec,0);
 auto[L,Hh]=mass(mate,n);U S=U(1)<<24;assert(L*den<=raw*S&&raw*S<=Hh*den);ncontrol++;
}
int main(){for(int n:{2,4,6,8}){A a{};auto rec=[&](auto&&self,int used)->void{if(used==(1<<n)-1){verify(a,n);return;}int i=0;while(used>>i&1)i++;for(int j=i+1;j<n;j++)if(!(used>>j&1)){a[i]=j;a[j]=i;self(self,used|1<<i|1<<j);}};rec(rec,0);cout<<n<<" literal vertices cumulative "<<ncontrol<<" orders "<<ngraph<<" explicit graphs PASS"<<endl;}}
