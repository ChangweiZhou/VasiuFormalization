import sys
sys.path.insert(0, '.')
from nf import *
exec(open('verify.py').read().split("def check(")[0])
exec(open('gen_checks.py').read())
def load2(fn):
    d = parse_pari(open(fn).read())
    Ms, Ls, X2s, N2s, cm, cl, c2, c3 = d
    return dict(Mmu=slots_to_kv(Ms), Mell=slots_to_kv(Ls), Xdbl=slots_to_kv(X2s), Ydbl=slots_to_kv(N2s), Kmu=Kpoly(cm), Kell=Kpoly(cl), exps2=(cm, cl))
def ev(e, env, M):
    o = e.op
    if o == 'lit': return env[e.args[0]]
    if o == 'const': return kof(env[e.args[0]])
    if o == 'twU': return ktwistU(ev(e.args[0], env, M))
    if o == 'twV': return ktwistV(ev(e.args[0], env, M))
    if o == 'neg': return kneg(ev(e.args[0], env, M))
    a, b = ev(e.args[0], env, M), ev(e.args[1], env, M)
    return {'add': kadd, 'sub': ksub}[o](a, b) if o != 'mul' else M(a, b)
def envs():
    out = {}
    for nm, fn1, fn2, kap in (('P', 'dataT.txt', 'data2T.txt', kP), ('Q', 'dataQ.txt', 'data2Q.txt', kQ)):
        d1 = load(fn1); d2 = load2(fn2)
        env = {f"X{nm}": d1['X'], f"Y{nm}": d1['Y'], f"Xn{nm}": d1['Xn'], f"Dn{nm}": d1['Dn'], f"Zn{nm}": d1['Zn'],
               f"Kx{nm}": d1['Kx'], f"Kd{nm}": d1['Kd'], f"Kz{nm}": d1['Kz'],
               f"Mmu{nm}": d2['Mmu'], f"Mell{nm}": d2['Mell'], f"Xdbl{nm}": d2['Xdbl'], f"Ydbl{nm}": d2['Ydbl'],
               f"Kmu{nm}": d2['Kmu'], f"Kell{nm}": d2['Kell'],
               'zA1': A1, 'zA3': A3, 'zXq0': Xq0, 'zYq0': Yq0, '(zc 2)': zconst(2), '(zc 3)': zconst(3)}
        out[nm] = (env, kap, d1, d2)
    return out
if __name__ == '__main__':
    for nm, (env, kap, d1, d2) in envs().items():
        M = lambda a, b, ku=kap[0], kv=kap[1]: kmul(ku, kv, a, b)
        res = {k: kiszero(ksub(ev(l, env, M), ev(r, env, M))) for k, (l, r) in identities(nm).items()}
        print(nm, res)
