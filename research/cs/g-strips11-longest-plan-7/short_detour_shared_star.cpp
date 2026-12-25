// Two helper row pairs shared by all two-auxiliary repairs. Conditional on
// those four full rows the remaining aux rows are disjoint. Group full rows
// by vector of projected guard codes; count exactly with multiplicities.
// Selected helper required effect rows exclude full empty function.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using W=uint64_t;
string str(U x){if(!x)return"0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
struct G{array<int,4>p{};int w=0,ne=0;};
int main(int argc,char**argv){int m0=argc>1?atoi(argv[1]):3,m1=argc>2?atoi(argv[2]):5;const int F=730;vector<array<W,2>>tbl(28*28*28*28);ifstream f("short-detour-shared-table.bin",ios::binary);f.read((char*)tbl.data(),tbl.size()*sizeof(tbl[0]));assert(f);
 for(int m=m0;m<=m1;m++){
  map<array<int,4>,G>g;
  for(int z=0;z<F;z++){int d[6],v=z;for(auto&x:d){x=v%3;v/=3;}array<int,4>p{};
   for(int j=0;j<m-1;j++){bool un=z==729;for(int k=2;k<6;k++)if(k!=j+2&&d[k]==1)un=true;p[j]=un?27:d[1]+3*d[j+2]+9*d[0];}
   auto&x=g[p];x.p=p;x.w++;x.ne+=(z!=0);
  }
  vector<G>a;for(auto&[p,x]:g)a.push_back(x);U sum[2][3]{};
  auto t0=chrono::steady_clock::now();for(auto&x:a)for(auto&y:a){U st[2]{};int xyp[4];for(int j=0;j<m-1;j++)xyp[j]=(x.p[j]*28+y.p[j])*28*28;
   for(auto&z:a)for(auto&w:a){U f0=1,f1=1;for(int j=0;j<m-1;j++){auto&c=tbl[xyp[j]+z.p[j]*28+w.p[j]];f0*=c[0];f1*=c[1];if(!f0)break;}
    st[0]+=f0*z.w*w.w;st[1]+=f1*z.w*w.w;
   }
   for(int q=0;q<2;q++){sum[q][0]+=st[q]*x.ne*y.ne;sum[q][1]+=st[q]*x.w*y.ne;sum[q][2]+=st[q]*x.ne*y.w;}
  }
  U den=1;for(int i=0;i<2+2*m;i++)den*=F;
  for(int q=0;q<2;q++)for(int s=0;s<3;s++)cout<<q<<" "<<s<<" "<<m<<" "<<str(sum[q][s])<<" "<<str(den)<<" "<<setprecision(12)<<(long double)sum[q][s]/den<<endl;
  cerr<<"m "<<m<<" groups "<<a.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
}
