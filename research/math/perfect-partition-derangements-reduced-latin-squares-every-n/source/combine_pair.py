#!/usr/bin/env python3
"""Combine a partial PSL orbit partition with the meet-in-middle residual cover."""
from pathlib import Path
import sys
# resume file, pool dump, six selected blocks, output
resume,pool,new,out=map(Path,sys.argv[1:5])
header=pool.read_text().splitlines()[:2]
assert header[0].startswith('pool ') and header[1].startswith('released ')
removed=set(map(int,header[1].split()[1:]))
# The resume begins with 68 special blocks (all fixed by nontrivial stabilizer).
lines=[l.strip() for l in resume.read_text().splitlines() if l.strip() and not l.startswith('#')]
special=lines[:68];old=lines[68:]
replacement=[l.strip() for l in new.read_text().splitlines() if l.strip()]
result=special+[l for i,l in enumerate(old) if i not in removed]+replacement
assert len(result)==451
out.write_text('\n'.join(result)+'\n')
