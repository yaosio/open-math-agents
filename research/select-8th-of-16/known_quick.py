import ctypes,pathlib
from functools import lru_cache
lib=ctypes.CDLL(str(pathlib.Path(__file__).with_name('libknown_quick.so')))
lib.init_known()
f=lib.quick_known
f.argtypes=[ctypes.POINTER(ctypes.c_uint16),ctypes.c_int,ctypes.c_int]
f.restype=ctypes.c_int
@lru_cache(maxsize=100000)
def known(P,k,sym=True):
 v=f((ctypes.c_uint16*len(P))(*P),len(P),k)
 return None if v<0 else v
g=lib.quick_same
g.argtypes=[ctypes.POINTER(ctypes.c_uint16),ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_uint16),ctypes.c_int,ctypes.c_int]
g.restype=ctypes.c_int
def same(P,k,Q,j):
 if len(P)!=len(Q) or k!=j:return False
 return bool(g((ctypes.c_uint16*len(P))(*P),len(P),k,(ctypes.c_uint16*len(Q))(*Q),len(Q),j))
norm=lib.quick_normalize
norm.argtypes=[ctypes.POINTER(ctypes.c_uint16),ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_uint16),ctypes.POINTER(ctypes.c_int)]
norm.restype=ctypes.c_int
@lru_cache(maxsize=100000)
def normalize(P,k):
 out=(ctypes.c_uint16*16)();rk=ctypes.c_int()
 n=norm((ctypes.c_uint16*len(P))(*P),len(P),k,out,ctypes.byref(rk))
 return tuple(out[:n]),rk.value
child=lib.quick_child
child.argtypes=[ctypes.POINTER(ctypes.c_uint16),ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_uint16)]
child.restype=None
def add(P,x,y):
 out=(ctypes.c_uint16*len(P))()
 child((ctypes.c_uint16*len(P))(*P),len(P),x,y,out)
 return tuple(out)
