import ctypes,pathlib
lib=ctypes.CDLL(str(pathlib.Path(__file__).with_name('libchronological_dominance.so')))
a=lib.add_claim;a.argtypes=[ctypes.POINTER(ctypes.c_uint16),ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_int];a.restype=None
f=lib.find_claim;f.argtypes=a.argtypes;f.restype=ctypes.c_int
refs=[]
def remember(P,k,v,r):
 i=len(refs);refs.append(r);a((ctypes.c_uint16*len(P))(*P),len(P),k,v,i)
def find(P,k,v,cap=80):
 i=f((ctypes.c_uint16*len(P))(*P),len(P),k,v,cap)
 return None if i<0 else refs[i]
g=lib.get_inclusion
g.argtypes=[ctypes.POINTER(ctypes.c_uint16),ctypes.POINTER(ctypes.c_uint16),ctypes.c_int,ctypes.POINTER(ctypes.c_int)]
g.restype=ctypes.c_int
def inclusion(P,Q):
 if len(P)!=len(Q):return None
 n=len(P);out=(ctypes.c_int*n)()
 if not g((ctypes.c_uint16*n)(*P),(ctypes.c_uint16*n)(*Q),n,out):return None
 return list(out)
