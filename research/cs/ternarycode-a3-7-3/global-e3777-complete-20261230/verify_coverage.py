import re,pathlib,gzip,base64
P=pathlib.Path(__file__).parent
p=gzip.decompress(base64.b64decode((P/'e3776-multitarget-R7-resume.err.gz.b64').read_text())).decode()
q=(P/'e3776-multitarget-R7-resume.log').read_text()
r=(P/'e3776-omission-R7-survivor-4757-4760.err').read_text()
t=(P/'e3776-omission-R7-survivor-4757-4760.log').read_text()
a=[(int(l),int(h)) for l,h in re.findall(r'GROUP_DONE 7 (\d+)\.\.(\d+) no survivor',p)]
s=[(int(l),int(h)) for l,h in re.findall(r'GROUP_START 7 (\d+)\.\.(\d+)',p)]
b=[(int(l),int(h)) for l,h in re.findall(r'GROUP_DONE 7 (\d+)\.\.(\d+) no survivor',r)]
assert set(s)-set(a)=={(4757,4760)} and b==[(4757,4760)]
assert 'survivor groups 1' in q and 'survivor groups 0' in t
z=sorted(a+b)
assert z[0][0]==1 and z[-1][1]==5285 and all(i[1]+1==j[0] for i,j in zip(z,z[1:]))
print('R7 contiguous',len(z),'groups',sum(h-l+1 for l,h in z),'profiles')
