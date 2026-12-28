// Independent exact checker for the RUP-only subset of ASCII LRAT.
// Rejects RAT hints, invalid/deleted clauses, non-unit hints, and missing empty clause.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
struct C {vector<int> lits; bool active=false;};
static void fail(const string&s){cerr<<"FAIL "<<s<<"\n";exit(1);}
int main(int argc,char**argv){if(argc!=3)fail("usage check_rup file.cnf proof.lrat");ifstream cnf(argv[1]),proof(argv[2]);if(!cnf||!proof)fail("open");string line;int nv=0,nc=0;vector<C>db(1);while(getline(cnf,line)){if(line.empty()||line[0]=='c')continue;istringstream is(line);if(line[0]=='p'){string a,b;if(!(is>>a>>b>>nv>>nc)||a!="p"||b!="cnf"||nv<=0||nc<0)fail("header");continue;}C c;c.active=true;int lit;bool term=false;while(is>>lit){if(!lit){term=true;break;}if(abs(lit)>nv)fail("literal range");c.lits.push_back(lit);}if(!term)fail("cnf end");db.push_back(move(c));}if((int)db.size()!=nc+1)fail("clause count");vector<int8_t>asg(nv+1);uint64_t nadd=0,nhints=0,ndel=0;int largest=nc;bool empty=false;
 while(getline(proof,line)){if(line.empty()||line[0]=='c')continue;istringstream is(line);int id;if(!(is>>id)||id<largest)fail("proof id order");string tok;if(!(is>>tok))fail("proof format");if(tok=="d"){int x;bool term=false;while(is>>x){if(!x){term=true;break;}if(x<=0||x>largest||x>=(int)db.size()||!db[x].active)fail("invalid deletion "+to_string(x));db[x].active=false;db[x].lits.clear();ndel++;}if(!term)fail("deletion terminator");continue;}if(id<=largest)fail("reused ID");int x;try{x=stoi(tok);}catch(...){fail("literal");}vector<int>cl;while(x){if(abs(x)>nv)fail("proof literal range");cl.push_back(x);if(!(is>>x))fail("missing literal terminator");}
 fill(asg.begin(),asg.end(),0);bool conflict=false;for(int lit:cl){int wanted=lit>0?-1:1;int j=abs(lit);if(asg[j]&&asg[j]!=wanted)conflict=true;asg[j]=wanted;}bool term=false;while(is>>x){if(x==0){term=true;break;}if(x<=0||x>largest||x>=(int)db.size()||!db[x].active)fail("invalid hint "+to_string(x));if(conflict)fail("hint following contradiction");int unit=0;bool sat=false;for(int lit:db[x].lits){int v=asg[abs(lit)]*(lit>0?1:-1);if(v==1){sat=true;break;}if(v==0){if(unit&&unit!=lit)fail("nonunit hint "+to_string(x));unit=lit;}}if(sat)fail("satisfied hint "+to_string(x));if(!unit)conflict=true;else asg[abs(unit)]=unit>0?1:-1;nhints++;}if(!term||!conflict)fail("no contradiction at "+to_string(id));if(id>=(int)db.size())db.resize(id+1);db[id]={move(cl),true};largest=id;nadd++;if(db[id].lits.empty())empty=true;
 }
 if(!empty)fail("no empty clause");cout<<"PASS vars="<<nv<<" initial="<<nc<<" additions="<<nadd<<" hints="<<nhints<<" deletions="<<ndel<<" empty=1\n";
}
