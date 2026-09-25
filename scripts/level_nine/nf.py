# Normal-form arithmetic mirroring the Lean reflection layer
import ast
def padd(p, q):
    if not p: return list(q)
    if not q: return list(p)
    return [p[0] + q[0]] + padd(p[1:], q[1:])
def pneg(p): return [-a for a in p]
def psmul(a, q): return [a * b for b in q]
def pmul(p, q):
    if not p: return []
    return padd(psmul(p[0], q), [0] + pmul(p[1:], q))
def pzero(p): return all(a == 0 for a in p)
def ptrim(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p
# ZW = (re, im) meaning re + im*w, w^2 = -w - 1
def zadd(a, b): return (padd(a[0], b[0]), padd(a[1], b[1]))
def zneg(a): return (pneg(a[0]), pneg(a[1]))
def zmul(a, b):
    ac = pmul(a[0], b[0]); bd = pmul(a[1], b[1]); ad = pmul(a[0], b[1]); bc = pmul(a[1], b[0])
    return (padd(ac, pneg(bd)), padd(padd(ad, bc), pneg(bd)))
def zmulw(a):  # w * (x + y w) = -y + (x - y) w
    return (pneg(a[1]), padd(a[0], pneg(a[1])))
ZZERO = ([], [])
def zconst(n): return ([n], [])
ZW_W = ([], [1]); ZW_C = ([0, 1], [])
def zzero(a): return pzero(a[0]) and pzero(a[1])
def zpow(a, k):
    r = zconst(1)
    for _ in range(k): r = zmul(r, a)
    return r
# KV: 3x3 list of ZW, index [i][j] for u^i v^j
def kzero(): return [[ZZERO]*3 for _ in range(3)]
def kof(z):
    k = kzero(); k[0][0] = z; return k
def kadd(a, b): return [[zadd(a[i][j], b[i][j]) for j in range(3)] for i in range(3)]
def kneg(a): return [[zneg(a[i][j]) for j in range(3)] for i in range(3)]
def ksub(a, b): return kadd(a, kneg(b))
def kmul(ku, kv, a, b):
    out = kzero()
    for i in range(3):
        for j in range(3):
            for k in range(3):
                for l in range(3):
                    t = zmul(a[i][j], b[k][l])
                    if i + k >= 3: t = zmul(ku, t)
                    if j + l >= 3: t = zmul(kv, t)
                    m, n = (i + k) % 3, (j + l) % 3
                    out[m][n] = zadd(out[m][n], t)
    return out
def ktwistU(a):
    out = kzero()
    for i in range(3):
        for j in range(3):
            t = a[i][j]
            for _ in range(i): t = zmulw(t)
            out[i][j] = t
    return out
def ktwistV(a):
    out = kzero()
    for i in range(3):
        for j in range(3):
            t = a[i][j]
            for _ in range(j): t = zmulw(t)
            out[i][j] = t
    return out
def kiszero(a): return all(zzero(a[i][j]) for i in range(3) for j in range(3))
def parse_pari(s):
    return ast.literal_eval(s.strip())
def slots_to_kv(S):
    # S[i][j] = [p0, p1]
    return [[(ptrim(S[i][j][0]), ptrim(S[i][j][1])) for j in range(3)] for i in range(3)]
