#include <bits/stdc++.h>
using namespace std;
#include "cube4_anycatalog_fast.h"
int main(){Cube4AnyCatalog c;c.init("cube4-catalog-8.txt");int x;while(cin>>x){array<uint8_t,8>a{};a[0]=x;for(int e=1;e<8;e++){cin>>x;a[e]=x;}cout<<"cap "<<c.cap(a)<<endl;}}
