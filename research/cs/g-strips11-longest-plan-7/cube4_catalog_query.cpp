#include <bits/stdc++.h>
using namespace std;
#include "cube4_catalog.h"
int main(){Cube4Catalog c;c.init("cube4-catalog-8.txt");int g,x;while(cin>>g){array<uint8_t,8>a{};for(auto&v:a){cin>>x;v=x;}cout<<c.cap(a,g)<<endl;}}
