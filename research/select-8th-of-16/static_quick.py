import ctypes,pathlib
from functools import lru_cache
lib=ctypes.CDLL(str(pathlib.Path(__file__).with_name('libstatic_quick.so')))
f=lib.quick_static
f.argtypes=[ctypes.POINTER(ctypes.c_uint16),ctypes.c_uint,ctypes.c_uint]
f.restype=ctypes.c_uint
@lru_cache(maxsize=200000)
def static(P,k):
 return f((ctypes.c_uint16*len(P))(*P),len(P),k)
