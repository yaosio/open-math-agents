"""Discard all individual N proofs and response edges. Keep just P masks.
The verifier searches for a two-move P witness using already certified
masks, and directly validates the chosen witness. This is a compact
certificate rather than a cached result."""
import json,sys
from pathlib import Path
def compress(src,dst):
    C=json.load(open(src));R={'roots':C['roots'],'P':[row[0] for row in C['rows']]}
    json.dump(R,open(dst,'w'),separators=(',',':'))
    print('raw paired bytes',Path(src).stat().st_size,'compact bytes',Path(dst).stat().st_size,'P nodes',len(R['P']))
if __name__=='__main__':compress(sys.argv[1],sys.argv[2])
