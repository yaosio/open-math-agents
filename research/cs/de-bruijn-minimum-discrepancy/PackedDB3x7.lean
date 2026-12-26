import PackedAny
namespace PackedDB3x7
open ChunkedFinite PackedAny
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000
def w:Data:=.node 3 (.node 1 (.leaf 0xb220b8cab1eb06a4609265b865975c3141029b66496ddb0) (.node 1 (.leaf 0x24c72ab9e102a8e6c444d734a2e58306246979c129a9e985) (.leaf 0x4612ea99d132a0e2c26a4769da0152c486d390db36a06483))) (.node 1 (.leaf 0xd10a4e4c38a5771c08513ace905ab660128a8dd935a36403) (.node 1 (.leaf 0xcd08d5331a1e503a568456b322456bd8810a55bc60362d58) (.leaf 0x22d2859ba3161d50)))
def inv:Data:=.node 3 (.node 1 (.leaf 0x93e0c87c5d348fa94144923a93738e626c415bfa7c830a09cb8dba2c8d32fa1fac4931c9d19e2271984ade6925f9fcae3d37b994e25a984159062a8e01cd374211351260551a955) (.node 1 (.leaf 0xa74b488e3478314c227aa5e1d4f11890a481361457b5268194753f7dced001107b053d426f9adeeab75529170531918a1329a870107b2a2f2104e5c8dc4151a62a65033678361ed1) (.leaf 0x97c28e6ed50b2dc4b8952ccc279470d9e41e25c2d981f05a44146990ce14a90a82fa78e0a582442343f479ff46343d150566ab620527900f12c593b464650d374dd5cb6782919ce5))) (.node 1 (.leaf 0x27ca5f2296297565311f2b50a88641816ab09a10432050dbbcf0482f3240c0751c6d1add18288f4cd9c8d68f038d3c5c853333f2868c0ed3620bb928b1b84a961c20e9b8b0bc864d) (.node 1 (.leaf 0x261aa7b1f6b1695f2e7b20876c275cce12aa09a562815201c8b02674d580418a49d4b6ec0b00c088a8c36940c6448699431825105b177718a192270c01b2775b915306da027c8f36) (.leaf 0x50e9d6bb0e2a000bb1c5d01a08a90c422fb7a90fd93270e8b4)))
def pd:Data:=.node 19 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf 0x76b493b5249d8924eb49275249389249b4924d24926db6db) (.leaf 0x6e491376dae3b6d6ddb6a6edb1376d69bb6a4ddb524ed892)) (.node 1 (.leaf 0x49d6924e349271249369249c6db6db6db6db6d36db49c923) (.leaf 0xaa3b6c51db626edad376d49bb624ddb124ed692763493b12))) (.node 2 (.node 1 (.leaf 0x6db7236db8db6dc6db4ec92372491bb6db1db6c8edb5c76d) (.leaf 0xb1b6ed8da76c693b2349d8da4ec6927234938da49c6924ec)) (.node 1 (.leaf 0xb2491d9238e491c7248a39244ddb6b8edb5b76d8dbb646dd) (.node 1 (.leaf 0x7636d3adb69d6da4eb69271b4938d249b6924e46db71b6db) (.leaf 0x6ec913764893b2349c91a4e4892723493b636ddadb6ec6db))))) (.node 5 (.node 2 (.node 1 (.leaf 0x4db6da6e491c7246e3b6c95db648ed92476c8e3b6451db22) (.leaf 0x693b2249d8d24e46927224938d249d8db6eb6db71b6db8db)) (.node 1 (.leaf 0x91372489b9234dc9126edadc76c6e3b6351db1a6ed8d2764) (.node 1 (.leaf 0x6da4e36926db4939236dc8db6ed92476c8e3b2471d9228ec) (.leaf 0xb6c71db636edb1a76c8d3b6369dadb4ec6da763693adb49c)))) (.node 2 (.node 1 (.leaf 0x6da49369249c6db6ec92472492392471c9228edb5d76d8eb) (.leaf 0x6edad376d49bb624ddad26ed692763493ada49d6924e3492)) (.node 1 (.leaf 0x91d9248ec91c7648a392451c9226e491276dadbb6c6ddb5b) (.node 1 (.leaf 0x69bb5a4dd8d26eb69375b4938da49b6d24db4927236dbb64) (.leaf 0x91b7248db92469c91b4edb2376d8dbb6b6ddb5a6ed8d376b)))))) (.node 9 (.node 4 (.node 2 (.node 1 (.leaf 0x8da4e469271b493b236dd8db6e46db72369b8db4dd9238ec) (.leaf 0xb6c75db638ed91c76c8dbb6469db1b4ec8da764693b1b49c)) (.node 1 (.leaf 0x71a49389249d6db6e36db6db6db6db4dc9238edb6576d92b) (.leaf 0x6edb1a76d893b6449db1a4ed892764493b1a49d8924e4492))) (.node 2 (.node 1 (.leaf 0x6dd6da6e36d36db69b6da4dc91b8edb2576d923b6c8ddb63) (.leaf 0x69bb234dd9126ec89272449391a49c8924ed6db7636dbadb)) (.node 1 (.leaf 0x69371b4936da49c91b6e48da76d91bb6c6ddb236ed91376c) (.node 1 (.leaf 0x91a4edb1b76d6dbb636ddb1a6ed6d376369bb1a4dd6d26e3) (.leaf 0x9236dc8db6e46d376c8e3b2471d9236ec91a7248d392449c))))) (.node 5 (.node 2 (.node 1 (.leaf 0x76c6dbb6369d91b4ec6da76369391b49c6da4e36927646db) (.leaf 0x8ed92376c8dbb644dd9226ec8d376449b9224dc9124e4692)) (.node 1 (.leaf 0x4dd8da6eb6d375b49b8da4db6d26db6927246dbb6c91db24) (.node 1 (.leaf 0x8dbb236dd91a6e48d372449b92249db5b6ed8db76b6dbb5b) (.leaf 0x91c76c6e3b2371d91b6ec8d372469b91b4dc8da4ed91b764)))) (.node 2 (.node 1 (.leaf 0x8da6e46d37236938db49d9236ec8db7246db9234dc8da6ed) (.leaf 0x9246dc91b6e48d376d8e3b6471db1b8ed8d47646a3b234dd)) (.node 1 (.leaf 0x723493b636dd91b6ec6db7636d391b69c6db4e36d27648db) (.node 1 (.leaf 0x8edb1c76d8a3b6451db226ed8d376c693b2349c91a4e46d2) (.leaf 0x49248edb6d76db2bb6d91db64))))))
def ld:Data:=.leaf 0x49248cc92464c92324c8d924c4c929c692494
def good (i:Nat):Prop:=PackedAny.ok 7 3 343 3 9 3 (by decide) w inv pd ld i
instance (i:Nat):Decidable (good i):=by unfold good;infer_instance
theorem block_0_21:∀ i:Fin 21,good (0+i.val):=by decide
theorem block_21_21:∀ i:Fin 21,good (21+i.val):=by decide
theorem block_0_42:∀ i:Fin 42,good (0+i.val):=ChunkedFinite.split 0 21 21 block_0_21 block_21_21
theorem block_42_21:∀ i:Fin 21,good (42+i.val):=by decide
theorem block_63_22:∀ i:Fin 22,good (63+i.val):=by decide
theorem block_42_43:∀ i:Fin 43,good (42+i.val):=ChunkedFinite.split 42 21 22 block_42_21 block_63_22
theorem block_0_85:∀ i:Fin 85,good (0+i.val):=ChunkedFinite.split 0 42 43 block_0_42 block_42_43
theorem block_85_21:∀ i:Fin 21,good (85+i.val):=by decide
theorem block_106_22:∀ i:Fin 22,good (106+i.val):=by decide
theorem block_85_43:∀ i:Fin 43,good (85+i.val):=ChunkedFinite.split 85 21 22 block_85_21 block_106_22
theorem block_128_21:∀ i:Fin 21,good (128+i.val):=by decide
theorem block_149_22:∀ i:Fin 22,good (149+i.val):=by decide
theorem block_128_43:∀ i:Fin 43,good (128+i.val):=ChunkedFinite.split 128 21 22 block_128_21 block_149_22
theorem block_85_86:∀ i:Fin 86,good (85+i.val):=ChunkedFinite.split 85 43 43 block_85_43 block_128_43
theorem block_0_171:∀ i:Fin 171,good (0+i.val):=ChunkedFinite.split 0 85 86 block_0_85 block_85_86
theorem block_171_21:∀ i:Fin 21,good (171+i.val):=by decide
theorem block_192_22:∀ i:Fin 22,good (192+i.val):=by decide
theorem block_171_43:∀ i:Fin 43,good (171+i.val):=ChunkedFinite.split 171 21 22 block_171_21 block_192_22
theorem block_214_21:∀ i:Fin 21,good (214+i.val):=by decide
theorem block_235_22:∀ i:Fin 22,good (235+i.val):=by decide
theorem block_214_43:∀ i:Fin 43,good (214+i.val):=ChunkedFinite.split 214 21 22 block_214_21 block_235_22
theorem block_171_86:∀ i:Fin 86,good (171+i.val):=ChunkedFinite.split 171 43 43 block_171_43 block_214_43
theorem block_257_21:∀ i:Fin 21,good (257+i.val):=by decide
theorem block_278_22:∀ i:Fin 22,good (278+i.val):=by decide
theorem block_257_43:∀ i:Fin 43,good (257+i.val):=ChunkedFinite.split 257 21 22 block_257_21 block_278_22
theorem block_300_21:∀ i:Fin 21,good (300+i.val):=by decide
theorem block_321_22:∀ i:Fin 22,good (321+i.val):=by decide
theorem block_300_43:∀ i:Fin 43,good (300+i.val):=ChunkedFinite.split 300 21 22 block_300_21 block_321_22
theorem block_257_86:∀ i:Fin 86,good (257+i.val):=ChunkedFinite.split 257 43 43 block_257_43 block_300_43
theorem block_171_172:∀ i:Fin 172,good (171+i.val):=ChunkedFinite.split 171 86 86 block_171_86 block_257_86
theorem block_0_343:∀ i:Fin 343,good (0+i.val):=ChunkedFinite.split 0 171 172 block_0_171 block_171_172
theorem certified : ∃ f:Nat→Fin 7,N2Block.IsDeBruijn 3 7 f ∧ ∀ s L a b,L ≤ 7^3 → N2Block.occ f a s L ≤ N2Block.occ f b s L+3 := PackedAny.result (bw:=3) (iw:=9) (pw:=3) (by decide : 0<7) (by simpa only [Nat.zero_add,good] using block_0_343)
#print axioms PackedDB3x7.certified
end PackedDB3x7
