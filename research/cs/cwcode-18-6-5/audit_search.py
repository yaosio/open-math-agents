#!/usr/bin/env python3
"""Audit exact stage accounting, input identity, and verified lower-bound object.
Use --final only once all producer logs are complete. This is a coverage audit,
not a substitute for independently replaying the mathematical search."""
import argparse, collections, hashlib, itertools, json, pathlib, re
P=pathlib.Path('.')
def lines(name):
    return (P/name).read_text().splitlines()
def rows(name,nfields=None):
    L=[tuple(map(int,l.split())) for l in lines(name) if l.strip()]
    if nfields is not None: assert all(len(r)==nfields for r in L),name
    return L
def unique(R):
    K={r[:3]:r for r in R};assert len(K)==len(R)
    return K
def subset(child,parent,columns):
    A,B=unique(child),unique(parent)
    assert A.keys()<=B.keys()
    assert all(r[:columns]==B[k][:columns] for k,r in A.items())
def total(log):
    m=re.search(r'TOTAL (\d+) refuted (\d+) alive (\d+) nodes (\d+) timeouts (\d+)',(P/log).read_text())
    assert m,log
    a,b,c,d,e=map(int,m.groups());assert a==b+c
    return a,b,c,d,e
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--final',action='store_true');args=ap.parse_args()
    w=[int(l,2) for l in lines('published69.txt')];assert len(w)==len(set(w))==69
    assert all(0<=x<1<<18 and x.bit_count()==5 for x in w)
    assert all((a&b).bit_count()<=2 for a,b in itertools.combinations(w,2))
    reps=rows('glue-representatives.txt',4);simple=rows('glue-survivors.txt',6);point=rows('point-bound-survivors.txt',6)
    assert len(reps)==185619 and sum(r[3] for r in reps)==646556
    assert len(simple)==185618 and len(point)==110695
    subset(simple,reps,4);subset(point,simple,5)
    assert all(35<=r[5]<=37 for r in simple+point)
    a,b,c,*_=total('glue-point-full.log');assert(a,b,c)==(len(simple),len(simple)-len(point),len(point))
    if args.final:
        branch=rows('branch-unknown.txt',6);subset(branch,point,5)
        a,b,c,*_=total('glue-branch-full.log');assert(a,b,c)==(len(point),len(point)-len(branch),len(branch))
    else:
        # The producer may have a partially written trailing row; only use complete recorded chunks.
        bl=lines('branch-unknown.txt');branch=[tuple(map(int,l.split())) for l in bl if len(l.split())==6]
    old=rows('third-chunk-000-input.txt',6);assert old==branch[:1000]
    a,b,c,*_=total('third-chunk-000.log');assert (a,b,c)==(1000,999,1)
    fail=rows('third-chunk-000-unknown.txt',6);assert len(fail)==1;subset(fail,old,5)
    a,b,c,*_=total('third-deep.log');assert(a,b,c)==(1,1,0);assert not rows('third-deep-unknown.txt')
    offset=1000;remaining=[];nodes=0
    for l in lines('third-chunks/manifest.jsonl'):
        rec=json.loads(l);i=rec['start'];n=rec['size'];assert i==offset and rec['checked']==n
        inp=P/f'third-chunks/input-{i:06}.txt'
        assert hashlib.sha256(inp.read_bytes()).hexdigest()==rec['input_sha256']
        rr=rows(inp,6);assert len(rr)==n and rr==branch[i:i+n]
        t=total(f'third-chunks/log-{i:06}.txt');assert t==tuple(rec[k] for k in ['checked','refuted','alive','nodes','timeouts'])
        fail=rows(f'third-chunks/unknown-{i:06}.txt',6);assert len(fail)==rec['alive'];subset(fail,rr,5)
        remaining.extend(fail);offset+=n;nodes+=rec['nodes']
    if args.final:
        assert offset==len(branch)
        assert f'PIPELINE processed through {offset}' in (P/'third-pipeline.log').read_text()
        assert not (P/'glue-third-candidate.txt').exists() and not (P/'glue-branch-candidate.txt').exists()
    print(json.dumps(dict(verified69=True,representatives=len(reps),simple_survivors=len(simple),point_survivors=len(point),branch_unknown=len(branch),third_audited=offset,third_unknown=len(remaining),third_nodes=nodes,all_cases_accounted=args.final and offset==len(branch)),indent=2))
if __name__=='__main__':main()
