// Extract only short clauses on actual selection/color variables from
// a binary DRAT trace. These are *candidates*, not certified consequences:
// RAT additions/simplification need independent consequence verification.
#include<bits/stdc++.h>
using namespace std;
int main(int ac,char**av){ifstream f(av[1],ios::binary);if(!f)return 1;int lo=atoi(av[2]),hi=atoi(av[3]),maxlen=atoi(av[4]);size_t adds=0,deletes=0,good=0,neg=0;set<vector<int>>C;vector<int>cl;bool pure;char ch;auto start=chrono::steady_clock::now();
 while(f.get(ch)){if(ch!='a'&&ch!='d'){cerr<<"bad record "<<int(ch)<<" offset "<<f.tellg()<<"\n";return 2;}bool add=ch=='a';if(add)adds++;else deletes++;cl.clear();pure=add;bool allneg=true;while(1){unsigned v=0;int shift=0,c;do{c=f.get();if(c<0){cerr<<"truncated final record; retaining complete prefix\n";goto done;}v|=unsigned(c&127)<<shift;shift+=7;}while(c&128);
  if(!v)break;int x=v>>1;if(x>729&&(x<lo||x>hi))pure=false;if(!(v&1))allneg=false;if(pure&&int(cl.size())<=maxlen)cl.push_back((v&1)?-x:x);}
  if(pure&&cl.size()<=size_t(maxlen)&&!cl.empty()){++good;if(allneg)neg++;sort(cl.begin(),cl.end());C.insert(cl);}
 }
 done: cerr<<"adds "<<adds<<" deletes "<<deletes<<" short "<<good<<" allnegative "<<neg<<" unique "<<C.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
 for(auto&c:C){for(int x:c)cout<<x<<" ";cout<<"0\n";}
}
