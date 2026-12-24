import LookupTree
import PackedClaimData
import GroupedLedger
namespace SelectionProjection.Certificate.GroupedGeneral
open MaskGeneral
set_option maxRecDepth 1000000
set_option maxHeartbeats 100000000
def cblock0 : List ℕ := [1208981159846850303364165,
36893769622395817029,
2417870085973332058967077,
3626832799076108652776517,
36898273222023187525,
4835703278458516698828869,
4835703278458516699091013,
475372601863044869448787824710]
def cblock1 : List ℕ := [1209239414263882237086789,
7253554917687775048240165,
1208925819614629174710309,
5157,
48357623081239950624033862,
295147905333974010950,
6044721331793514421293126,
158463578601893107035845693510]
def cblock2 : List ℕ := [792284042994282605193788920902,
79268057103205108503728361542,
1901485571748901019278452462662,
475379855417962557223836061766,
475370184011405640190438413382,
713053462628379038341895559238,
5192772234764667170608623762018407,
5192772234763486578987906350716007]
def cblock3 : List ℕ := [475376228658950457410021496935]
def cTree : LookupTree (List ℕ) := (.branch (.branch (.leaf cblock0) (.leaf cblock2)) (.branch (.leaf cblock1) (.leaf cblock3)))
def rblock0 : List GroupedRule := [.other (.wordKey #[24, 8, 0, 0, 0] 24 2),
.other (.wordKey #[4, 8, 0, 0, 0] 12 4),
.other (.phi #[8, 16, 0, 0, 0] [16] [9, 12, 18, 20, 24]),
.other (.wordKey #[24, 24, 0, 0, 0] 24 2),
.other (.phi #[4, 8, 0, 0, 4] [12] [13, 14, 21, 28]),
.other (.phi #[0, 0, 16, 0, 0] [] [11, 19, 25, 26, 28]),
.other (.phi #[0, 0, 17, 0, 0] [] [11, 19, 21, 25, 26]),
.other (.wordKey #[16, 48, 32, 0, 0, 0] 48 3)]
def rblock1 : List GroupedRule := [.other (.phi #[24, 0, 0, 0, 8] [] [14, 25, 26, 28]),
.other (.wordKey #[0, 16, 16, 0, 0] 16 0),
.other (.phi #[16, 0, 0, 0, 0] [16] [6, 10, 12, 17, 18, 20, 24]),
.other (.phi #[0, 0, 0, 0, 0] [1, 2, 4, 8, 16] [9, 10, 12, 17, 18, 20, 24]),
.other (.phi #[4, 4, 0, 16, 0, 24] [] [7, 21, 22, 28, 56]),
.other (.wordKey #[0, 0, 3, 0, 8, 3] 3 3),
.other (.wordKey #[24, 0, 24, 0, 0, 0] 24 1),
.grouped [⟨⟨⟨5,0,1,#[5, 0, 1, 2, 3, 4],#[1, 2, 3, 4, 5],#[5, 4, 3, 0, 1, 2]⟩,0,⟨0,#[0, 1, 2, 3, 4],false,none,0⟩⟩,[(0,2), (0,1), (0,5), (0,4)]⟩,
⟨⟨⟨5,0,2,#[0, 5, 1, 2, 3, 4],#[0, 2, 3, 4, 5],#[3, 5, 4, 0, 1, 2]⟩,0,⟨1,#[0, 1, 2, 3, 4],false,none,0⟩⟩,[(1,2), (1,3)]⟩,
⟨⟨⟨5,16,0,#[0, 1, 2, 3, 5, 4],#[0, 1, 2, 3, 5],#[3, 5, 4, 1, 0, 2]⟩,0,⟨2,#[0, 1, 2, 3, 4],false,none,0⟩⟩,[(3,4), (4,5)]⟩,
⟨⟨⟨5,0,2,#[0, 5, 1, 2, 3, 4],#[0, 2, 3, 4, 5],#[3, 5, 4, 0, 1, 2]⟩,0,⟨0,#[1, 0, 3, 4, 2],false,none,0⟩⟩,[(2,3)]⟩,
⟨⟨⟨5,0,1,#[5, 0, 1, 2, 3, 4],#[1, 2, 3, 4, 5],#[5, 4, 3, 0, 1, 2]⟩,0,⟨3,#[0, 1, 2, 3, 4],false,none,0⟩⟩,[(2,5)]⟩,
⟨⟨⟨5,0,2,#[0, 5, 1, 2, 3, 4],#[0, 2, 3, 4, 5],#[3, 5, 4, 0, 1, 2]⟩,0,⟨4,#[0, 1, 2, 3, 4],false,none,0⟩⟩,[(3,5)]⟩] #[0, 1, 2, 3, 4, 5] 31840711542]
def rblock2 : List GroupedRule := [.grouped [⟨⟨⟨5,0,2,#[0, 5, 1, 2, 3, 4],#[0, 2, 3, 4, 5],#[0, 5, 1, 4, 2, 3]⟩,0,⟨5,#[0, 1, 2, 3, 4],false,none,0⟩⟩,[(0,1), (1,3)]⟩,
⟨⟨⟨6,0,0,#[0, 1, 2, 3, 4, 5],#[0, 1, 2, 3, 4, 5],#[0, 5, 1, 4, 2, 3]⟩,0,⟨15,#[3, 1, 0, 2, 5, 4],false,none,0⟩⟩,[(0,2)]⟩,
⟨⟨⟨5,0,2,#[0, 5, 1, 2, 3, 4],#[0, 2, 3, 4, 5],#[0, 5, 1, 4, 2, 3]⟩,0,⟨6,#[0, 1, 2, 3, 4],false,none,0⟩⟩,[(0,3)]⟩,
⟨⟨⟨6,0,0,#[0, 1, 2, 3, 4, 5],#[0, 1, 2, 3, 4, 5],#[0, 5, 1, 4, 2, 3]⟩,0,⟨7,#[0, 1, 3, 2, 4, 5],false,none,0⟩⟩,[(0,4)]⟩,
⟨⟨⟨5,0,2,#[0, 5, 1, 2, 3, 4],#[0, 2, 3, 4, 5],#[0, 5, 1, 4, 2, 3]⟩,0,⟨6,#[0, 1, 4, 3, 2],true,none,0⟩⟩,[(0,5)]⟩,
⟨⟨⟨5,0,1,#[5, 0, 1, 2, 3, 4],#[1, 2, 3, 4, 5],#[5, 4, 0, 3, 1, 2]⟩,1,⟨3,#[0, 2, 1, 3, 4],false,none,0⟩⟩,[(3,4)]⟩,
⟨⟨⟨5,0,2,#[0, 5, 1, 2, 3, 4],#[0, 2, 3, 4, 5],#[0, 5, 1, 4, 2, 3]⟩,0,⟨6,#[1, 3, 0, 4, 2],true,none,0⟩⟩,[(4,5)]⟩] #[0, 1, 0, 3, 4, 5] 18946458235,
.grouped [⟨⟨⟨5,0,2,#[0, 5, 1, 2, 3, 4],#[0, 2, 3, 4, 5],#[4, 5, 0, 1, 2, 3]⟩,0,⟨8,#[0, 1, 2, 3, 4],false,none,0⟩⟩,[(1,2), (0,1), (1,5), (1,4)]⟩,
⟨⟨⟨5,0,1,#[5, 0, 1, 2, 3, 4],#[1, 2, 3, 4, 5],#[5, 3, 0, 1, 2, 4]⟩,0,⟨1,#[0, 4, 2, 3, 1],false,none,0⟩⟩,[(0,2), (0,3)]⟩,
⟨⟨⟨5,16,0,#[0, 1, 2, 3, 5, 4],#[0, 1, 2, 3, 5],#[5, 3, 1, 2, 0, 4]⟩,0,⟨2,#[0, 1, 2, 4, 3],false,none,0⟩⟩,[(2,4), (3,4)]⟩,
⟨⟨⟨5,0,1,#[5, 0, 1, 2, 3, 4],#[1, 2, 3, 4, 5],#[5, 3, 0, 1, 2, 4]⟩,0,⟨4,#[0, 4, 2, 3, 1],false,none,0⟩⟩,[(2,3)]⟩,
⟨⟨⟨5,0,1,#[5, 0, 1, 2, 3, 4],#[1, 2, 3, 4, 5],#[5, 3, 0, 1, 2, 4]⟩,0,⟨4,#[3, 0, 1, 4, 2],true,none,0⟩⟩,[(2,5)]⟩,
⟨⟨⟨5,0,1,#[5, 0, 1, 2, 3, 4],#[1, 2, 3, 4, 5],#[5, 3, 0, 1, 2, 4]⟩,0,⟨0,#[1, 2, 3, 4, 0],false,none,0⟩⟩,[(3,5)]⟩] #[0, 1, 2, 3, 4, 5] 15281405262,
.grouped [⟨⟨⟨5,0,8,#[0, 1, 2, 5, 3, 4],#[0, 1, 2, 4, 5],#[0, 1, 2, 5, 4, 3]⟩,0,⟨5,#[0, 1, 3, 2, 4],false,none,0⟩⟩,[(0,3)]⟩,
⟨⟨⟨6,0,0,#[0, 1, 2, 3, 4, 5],#[0, 1, 2, 3, 4, 5],#[0, 1, 2, 5, 4, 3]⟩,0,⟨17,#[3, 1, 2, 0, 5, 4],false,none,0⟩⟩,[(0,1)]⟩,
⟨⟨⟨5,0,8,#[0, 1, 2, 5, 3, 4],#[0, 1, 2, 4, 5],#[0, 1, 2, 5, 4, 3]⟩,0,⟨6,#[0, 1, 3, 2, 4],false,none,0⟩⟩,[(0,4)]⟩,
⟨⟨⟨5,0,8,#[0, 1, 2, 5, 3, 4],#[0, 1, 2, 4, 5],#[0, 1, 2, 5, 4, 3]⟩,0,⟨6,#[0, 1, 3, 4, 2],true,none,0⟩⟩,[(0,5)]⟩] #[0, 0, 0, 3, 4, 5] 1090781241,
.grouped [⟨⟨⟨5,0,1,#[5, 0, 1, 2, 3, 4],#[1, 2, 3, 4, 5],#[5, 2, 3, 4, 0, 1]⟩,0,⟨4,#[0, 4, 1, 3, 2],false,none,0⟩⟩,[(0,3), (0,1), (0,5)]⟩,
⟨⟨⟨5,0,2,#[0, 5, 1, 2, 3, 4],#[0, 2, 3, 4, 5],#[2, 5, 3, 4, 0, 1]⟩,0,⟨4,#[0, 1, 4, 2, 3],false,none,0⟩⟩,[(1,2), (1,4)]⟩,
⟨⟨⟨5,16,0,#[0, 1, 2, 3, 5, 4],#[0, 1, 2, 3, 5],#[2, 3, 4, 5, 0, 1]⟩,0,⟨9,#[0, 1, 2, 3, 4],false,none,0⟩⟩,[(4,5)]⟩] #[0, 1, 1, 0, 4, 5] 18824037603,
.grouped [⟨⟨⟨5,0,1,#[5, 0, 1, 2, 3, 4],#[1, 2, 3, 4, 5],#[5, 3, 4, 0, 1, 2]⟩,0,⟨6,#[0, 4, 1, 3, 2],true,none,0⟩⟩,[(0,3), (0,1), (0,5)]⟩,
⟨⟨⟨5,32,0,#[0, 1, 2, 3, 4, 5],#[0, 1, 2, 3, 4],#[3, 4, 5, 1, 2, 0]⟩,0,⟨10,#[0, 1, 2, 3, 4],false,none,0⟩⟩,[(3,5), (4,5)]⟩,
⟨⟨⟨6,0,0,#[0, 1, 2, 3, 4, 5],#[0, 1, 2, 3, 4, 5],#[3, 4, 5, 0, 1, 2]⟩,0,⟨17,#[1, 5, 0, 2, 3, 4],false,none,0⟩⟩,[(1,2)]⟩,
⟨⟨⟨6,0,0,#[0, 1, 2, 3, 4, 5],#[0, 1, 2, 3, 4, 5],#[3, 4, 5, 0, 1, 2]⟩,0,⟨15,#[0, 1, 2, 5, 3, 4],false,none,0⟩⟩,[(1,3)]⟩,
⟨⟨⟨6,0,0,#[0, 1, 2, 3, 4, 5],#[0, 1, 2, 3, 4, 5],#[3, 4, 5, 0, 1, 2]⟩,0,⟨7,#[0, 1, 2, 3, 4, 5],false,none,0⟩⟩,[(1,4)]⟩,
⟨⟨⟨6,0,0,#[0, 1, 2, 3, 4, 5],#[0, 1, 2, 3, 4, 5],#[3, 4, 5, 0, 1, 2]⟩,0,⟨19,#[0, 1, 2, 3, 4, 5],false,none,0⟩⟩,[(3,4)]⟩] #[0, 1, 1, 3, 4, 5] 27561559786,
.grouped [⟨⟨⟨5,32,0,#[0, 1, 2, 3, 4, 5],#[0, 1, 2, 3, 4],#[4, 1, 2, 5, 3, 0]⟩,0,⟨11,#[0, 1, 2, 3, 4],false,none,0⟩⟩,[(1,5)]⟩,
⟨⟨⟨6,0,0,#[0, 1, 2, 3, 4, 5],#[0, 1, 2, 3, 4, 5],#[4, 0, 1, 5, 2, 3]⟩,0,⟨16,#[1, 4, 0, 3, 2, 5],false,none,0⟩⟩,[(0,1)]⟩,
⟨⟨⟨6,0,0,#[0, 1, 2, 3, 4, 5],#[0, 1, 2, 3, 4, 5],#[4, 0, 1, 5, 2, 3]⟩,0,⟨18,#[4, 0, 1, 3, 2, 5],false,none,0⟩⟩,[(0,3)]⟩,
⟨⟨⟨6,0,0,#[0, 1, 2, 3, 4, 5],#[0, 1, 2, 3, 4, 5],#[4, 0, 1, 5, 2, 3]⟩,0,⟨20,#[1, 4, 0, 2, 3, 5],false,none,0⟩⟩,[(1,2)]⟩] #[0, 1, 1, 0, 1, 5] 2147485891,
.grouped [⟨⟨⟨6,0,2,#[0, 6, 1, 2, 3, 4, 5],#[0, 2, 3, 4, 5, 6],#[4, 6, 5, 0, 1, 2, 3]⟩,0,⟨12,#[4, 2, 5, 0, 1, 3],true,none,0⟩⟩,[(1,2), (0,1), (1,6), (1,3)]⟩,
⟨⟨⟨6,0,1,#[6, 0, 1, 2, 3, 4, 5],#[1, 2, 3, 4, 5, 6],#[6, 4, 5, 0, 1, 2, 3]⟩,0,⟨13,#[0, 1, 4, 2, 5, 3],true,none,0⟩⟩,[(0,4)]⟩,
⟨⟨⟨5,8,1,#[5, 0, 1, 5, 2, 3, 4],#[1, 2, 4, 5, 6],#[6, 4, 5, 0, 1, 2, 3]⟩,0,⟨3,#[0, 1, 3, 4, 2],false,none,0⟩⟩,[(3,4)]⟩,
⟨⟨⟨5,16,1,#[5, 0, 1, 2, 5, 3, 4],#[1, 2, 3, 5, 6],#[6, 4, 5, 1, 0, 2, 3]⟩,0,⟨4,#[0, 4, 3, 2, 1],false,none,0⟩⟩,[(4,5), (4,6)]⟩] #[0, 1, 1, 3, 4, 4, 6] 79188765713810,
.grouped [⟨⟨⟨6,0,2,#[0, 6, 1, 2, 3, 4, 5],#[0, 2, 3, 4, 5, 6],#[4, 6, 5, 0, 1, 2, 3]⟩,0,⟨19,#[4, 5, 0, 1, 2, 3],true,none,0⟩⟩,[(1,2), (0,1), (1,3)]⟩,
⟨⟨⟨6,0,1,#[6, 0, 1, 2, 3, 4, 5],#[1, 2, 3, 4, 5, 6],#[6, 4, 5, 0, 1, 2, 3]⟩,0,⟨14,#[3, 4, 1, 0, 2, 5],true,none,0⟩⟩,[(0,4)]⟩,
⟨⟨⟨5,16,1,#[5, 0, 1, 2, 5, 3, 4],#[1, 2, 3, 5, 6],#[6, 4, 5, 1, 0, 2, 3]⟩,0,⟨6,#[0, 4, 1, 2, 3],true,none,0⟩⟩,[(3,4), (4,5)]⟩,
⟨⟨⟨7,0,0,#[0, 1, 2, 3, 4, 5, 6],#[0, 1, 2, 3, 4, 5, 6],#[4, 5, 6, 0, 1, 2, 3]⟩,0,⟨22,#[0, 1, 2, 3, 4, 5, 6],false,none,0⟩⟩,[(3,6)]⟩] #[0, 1, 1, 3, 4, 4, 3] 6765413778]
def rblock3 : List GroupedRule := [.grouped [⟨⟨⟨6,0,2,#[0, 6, 1, 2, 3, 4, 5],#[0, 2, 3, 4, 5, 6],#[4, 6, 5, 0, 1, 2, 3]⟩,0,⟨20,#[4, 5, 0, 1, 2, 3],true,none,0⟩⟩,[(1,6), (0,1), (1,2), (1,3)]⟩,
⟨⟨⟨6,16,0,#[0, 1, 2, 3, 6, 4, 5],#[0, 1, 2, 3, 5, 6],#[4, 5, 6, 1, 0, 2, 3]⟩,0,⟨20,#[0, 1, 2, 4, 5, 3],false,none,0⟩⟩,[(4,6), (0,4), (3,4), (4,5)]⟩,
⟨⟨⟨7,0,0,#[0, 1, 2, 3, 4, 5, 6],#[0, 1, 2, 3, 4, 5, 6],#[4, 5, 6, 0, 1, 2, 3]⟩,0,⟨23,#[0, 1, 2, 3, 4, 5, 6],false,none,0⟩⟩,[(0,6)]⟩,
⟨⟨⟨7,0,0,#[0, 1, 2, 3, 4, 5, 6],#[0, 1, 2, 3, 4, 5, 6],#[4, 5, 6, 0, 1, 2, 3]⟩,0,⟨23,#[3, 4, 5, 0, 1, 2, 6],true,none,0⟩⟩,[(3,6)]⟩] #[0, 1, 1, 3, 4, 4, 6] 118771318531538]
def rTree : LookupTree (List GroupedRule) := (.branch (.branch (.leaf rblock0) (.leaf rblock2)) (.branch (.leaf rblock1) (.leaf rblock3)))
def C : ClaimLookup := packedClaimLookup 8 cTree
def R : ℕ → Option GroupedRule := treeBlockLookup 8 rTree
theorem ch0 : (List.range' 0 1).all (checkAt C R)=true := by decide +kernel
theorem ch1 : (List.range' 1 1).all (checkAt C R)=true := by decide +kernel
theorem ch2 : (List.range' 2 1).all (checkAt C R)=true := by decide +kernel
theorem ch3 : (List.range' 3 1).all (checkAt C R)=true := by decide +kernel
theorem ch4 : (List.range' 4 1).all (checkAt C R)=true := by decide +kernel
theorem ch5 : (List.range' 5 1).all (checkAt C R)=true := by decide +kernel
theorem ch6 : (List.range' 6 1).all (checkAt C R)=true := by decide +kernel
theorem ch7 : (List.range' 7 1).all (checkAt C R)=true := by decide +kernel
theorem ch8 : (List.range' 8 1).all (checkAt C R)=true := by decide +kernel
theorem ch9 : (List.range' 9 1).all (checkAt C R)=true := by decide +kernel
theorem ch10 : (List.range' 10 1).all (checkAt C R)=true := by decide +kernel
theorem ch11 : (List.range' 11 1).all (checkAt C R)=true := by decide +kernel
theorem ch12 : (List.range' 12 1).all (checkAt C R)=true := by decide +kernel
theorem ch13 : (List.range' 13 1).all (checkAt C R)=true := by decide +kernel
theorem ch14 : (List.range' 14 1).all (checkAt C R)=true := by decide +kernel
theorem ch15 : (List.range' 15 1).all (checkAt C R)=true := by decide +kernel
theorem ch16 : (List.range' 16 1).all (checkAt C R)=true := by decide +kernel
theorem ch17 : (List.range' 17 1).all (checkAt C R)=true := by decide +kernel
theorem ch18 : (List.range' 18 1).all (checkAt C R)=true := by decide +kernel
theorem ch19 : (List.range' 19 1).all (checkAt C R)=true := by decide +kernel
theorem ch20 : (List.range' 20 1).all (checkAt C R)=true := by decide +kernel
theorem ch21 : (List.range' 21 1).all (checkAt C R)=true := by decide +kernel
theorem ch22 : (List.range' 22 1).all (checkAt C R)=true := by decide +kernel
theorem ch23 : (List.range' 23 1).all (checkAt C R)=true := by decide +kernel
theorem ch24 : (List.range' 24 1).all (checkAt C R)=true := by decide +kernel
theorem glue0_0 : (List.range' 0 2).all (checkAt C R)=true := NatGeneral.rangeGlue ch0 ch1
theorem glue0_1 : (List.range' 2 2).all (checkAt C R)=true := NatGeneral.rangeGlue ch2 ch3
theorem glue0_2 : (List.range' 4 2).all (checkAt C R)=true := NatGeneral.rangeGlue ch4 ch5
theorem glue0_3 : (List.range' 6 2).all (checkAt C R)=true := NatGeneral.rangeGlue ch6 ch7
theorem glue0_4 : (List.range' 8 2).all (checkAt C R)=true := NatGeneral.rangeGlue ch8 ch9
theorem glue0_5 : (List.range' 10 2).all (checkAt C R)=true := NatGeneral.rangeGlue ch10 ch11
theorem glue0_6 : (List.range' 12 2).all (checkAt C R)=true := NatGeneral.rangeGlue ch12 ch13
theorem glue0_7 : (List.range' 14 2).all (checkAt C R)=true := NatGeneral.rangeGlue ch14 ch15
theorem glue0_8 : (List.range' 16 2).all (checkAt C R)=true := NatGeneral.rangeGlue ch16 ch17
theorem glue0_9 : (List.range' 18 2).all (checkAt C R)=true := NatGeneral.rangeGlue ch18 ch19
theorem glue0_10 : (List.range' 20 2).all (checkAt C R)=true := NatGeneral.rangeGlue ch20 ch21
theorem glue0_11 : (List.range' 22 2).all (checkAt C R)=true := NatGeneral.rangeGlue ch22 ch23
theorem glue1_0 : (List.range' 0 4).all (checkAt C R)=true := NatGeneral.rangeGlue glue0_0 glue0_1
theorem glue1_1 : (List.range' 4 4).all (checkAt C R)=true := NatGeneral.rangeGlue glue0_2 glue0_3
theorem glue1_2 : (List.range' 8 4).all (checkAt C R)=true := NatGeneral.rangeGlue glue0_4 glue0_5
theorem glue1_3 : (List.range' 12 4).all (checkAt C R)=true := NatGeneral.rangeGlue glue0_6 glue0_7
theorem glue1_4 : (List.range' 16 4).all (checkAt C R)=true := NatGeneral.rangeGlue glue0_8 glue0_9
theorem glue1_5 : (List.range' 20 4).all (checkAt C R)=true := NatGeneral.rangeGlue glue0_10 glue0_11
theorem glue2_0 : (List.range' 0 8).all (checkAt C R)=true := NatGeneral.rangeGlue glue1_0 glue1_1
theorem glue2_1 : (List.range' 8 8).all (checkAt C R)=true := NatGeneral.rangeGlue glue1_2 glue1_3
theorem glue2_2 : (List.range' 16 8).all (checkAt C R)=true := NatGeneral.rangeGlue glue1_4 glue1_5
theorem glue3_0 : (List.range' 0 16).all (checkAt C R)=true := NatGeneral.rangeGlue glue2_0 glue2_1
theorem glue3_1 : (List.range' 16 9).all (checkAt C R)=true := NatGeneral.rangeGlue glue2_2 ch24
theorem glue4_0 : (List.range' 0 25).all (checkAt C R)=true := NatGeneral.rangeGlue glue3_0 glue3_1
theorem finalClaim : (⟨7,3,6,#[0, 0, 0, 1, 6, 6, 0]⟩ : PackedClaim).Sound := by
  exact checkRange_sound C R 25 glue4_0 24 (by decide) _ (by rfl)
#print axioms finalClaim
end SelectionProjection.Certificate.GroupedGeneral
