import sys, os, re, hashlib
src = sys.argv[1]; dst = sys.argv[2]; order = sys.argv[3]
mods = [l.split()[1] for l in open(order)]
PFX = 'RequestProject.External.FLT.Artin.'
def rw(name):
    if name == 'P2M.Util': return 'RequestProject.External.FLT.P2MUtil'
    if name.split('.')[0] in ('Definitions','Theorems','P2M'): return PFX + name
    return name
for m in mods:
    if m == 'P2M.Util': continue
    rel = m.replace('.','/') + '.lean'
    sp = os.path.join(src, rel)
    data = open(sp, encoding='utf-8').read()
    h = hashlib.sha256(data.encode()).hexdigest()
    lines = data.split('\n')
    out=[]
    for l in lines:
        mm = re.match(r'^import\s+(\S+)\s*$', l)
        if mm: out.append('import ' + rw(mm.group(1)))
        else: out.append(l)
    # find end of import block
    i=0
    while i < len(out) and (out[i].startswith('import ') or out[i].strip()=='' ): i+=1
    imps = [x for x in out[:i] if x.startswith('import ')]
    hdr = ['/-',
      "Ported from Anthropic's `fermats-last-theorem` repository at commit",
      '`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),',
      f'file `{rel}` (source SHA-256 `{h}`).',
      'Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.',
      'Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`;',
      'any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.',
      '-/']
    res = '\n'.join(imps + [''] + hdr + out[i:])
    dp = os.path.join(dst, rel)
    os.makedirs(os.path.dirname(dp), exist_ok=True)
    if not os.path.exists(dp): open(dp,'w',encoding='utf-8').write(res)
print(len(mods))
