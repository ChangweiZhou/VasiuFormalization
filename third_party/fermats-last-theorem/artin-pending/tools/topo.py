import sys, os, re
root = sys.argv[1]; start = sys.argv[2]
def imports(mod):
    p = os.path.join(root, mod.replace('.', '/') + '.lean')
    res=[]; mres=[]
    for line in open(p,encoding='utf-8'):
        m = re.match(r'^import\s+(\S+)', line)
        if m:
            n=m.group(1)
            if n.split('.')[0] in ('Definitions','Theorems','P2M'): res.append(n)
            else: mres.append(n)
    return res, mres
order=[]; seen=set()
sys.setrecursionlimit(10000)
def visit(m):
    if m in seen: return
    seen.add(m)
    for y in imports(m)[0]: visit(y)
    order.append(m)
visit(start)
for m in order:
    p=os.path.join(root, m.replace('.','/')+'.lean')
    n=sum(1 for _ in open(p,encoding='utf-8'))
    print(n, m, ' '.join(imports(m)[1]))
