# DSL for identities: produce Lean KV expressions and S-level expressions
class Ex:
    def __init__(s, op, *args): s.op, s.args = op, args
    def __add__(s, o): return Ex('add', s, o)
    def __sub__(s, o): return Ex('sub', s, o)
    def __mul__(s, o): return Ex('mul', s, o)
    def __neg__(s): return Ex('neg', s)
def lit(n, sn): return Ex('lit', n, sn)          # KV literal name, S-level name
def cst(n, sn): return Ex('const', n, sn)        # ZW constant name, S-level name
def twU(e): return Ex('twU', e)
def twV(e): return Ex('twV', e)
def kv_expr(e, m):
    o = e.op
    if o == 'lit': return e.args[0]
    if o == 'const': return f"(KV.ofZW {e.args[0]})"
    if o == 'twU': return f"(KV.twistU {kv_expr(e.args[0], m)})"
    if o == 'twV': return f"(KV.twistV {kv_expr(e.args[0], m)})"
    if o == 'neg': return f"(KV.neg {kv_expr(e.args[0], m)})"
    a, b = kv_expr(e.args[0], m), kv_expr(e.args[1], m)
    if o == 'add': return f"(KV.add {a} {b})"
    if o == 'sub': return f"(KV.sub {a} {b})"
    if o == 'mul': return f"({m} {a} {b})"
def s_expr(e, U='u', V='v'):
    o = e.op
    if o == 'lit': return f"{e.args[1]} w c {U} {V}"
    if o == 'const': return f"{e.args[1]} w c"
    if o == 'twU': return s_expr(e.args[0], f"(w * {U})", V)
    if o == 'twV': return s_expr(e.args[0], U, f"(w * {V})")
    if o == 'neg': return f"(-{s_expr(e.args[0], U, V)})"
    a, b = s_expr(e.args[0], U, V), s_expr(e.args[1], U, V)
    sym = {'add': '+', 'sub': '-', 'mul': '*'}[o]
    return f"({a} {sym} {b})"
def identities(nm):
    X, Y, Xn, Dn, Zn = (lit(f"{k}{nm}", f"{k.lower()}{nm}S") for k in ('X', 'Y', 'Xn', 'Dn', 'Zn'))
    Kx, Kd, Kz = (cst(f"{k}{nm}", f"{k.lower()}{nm}S") for k in ('Kx', 'Kd', 'Kz'))
    A1, A3, Xq0, Yq0 = cst('zA1', 'a1S'), cst('zA3', 'a3S'), cst('zXq0', 'xq0S'), cst('zYq0', 'yq0S')
    two, three = cst('(zc 2)', 'twoS'), cst('(zc 3)', 'threeS')
    ids = {}
    ids['onCurve'] = (Y*Y + A1*X*Y + A3*Y, X*X*X)
    ids['xinv'] = (X*Xn, Kx)
    D = two*Y + A1*X + A3
    ids['tinv'] = (D*Dn, Kd)
    ids['zinv'] = ((X - Xq0)*Zn, Kz)
    N = three*(X*X) - A1*Y
    Mu, Ml, X2, NY2 = (lit(f"{k}{nm}", None) for k in ('Mmu', 'Mell', 'Xdbl', 'Ydbl'))
    Kmu, Kl = cst(f"Kmu{nm}", None), cst(f"Kell{nm}", None)
    ids['slopeT'] = (Mu*D, N*Kmu)
    if nm == 'P':
        ids['slopeC'] = (Ml*X, (-(Y + A1*X + A3))*Kl)
        Xt, Yt = None, None
        ids['dblX'] = (Mu*Mu + A1*Mu*Kmu - two*X*(Kmu*Kmu), X2*(Kmu*Kmu))
        ids['chdX'] = (Ml*Ml + A1*Ml*Kl - X*(Kl*Kl), X2*(Kl*Kl))
        ids['dblY'] = (Mu*(X2 - X) + Y*Kmu, NY2*Kmu)
        ids['chdY'] = (Ml*X2, NY2*Kl)
    else:
        ids['slopeC'] = (Ml*(Xq0 - X), (Yq0 + Y + A1*X + A3)*Kl)
        ids['dblX'] = (Mu*Mu + A1*Mu*Kmu - two*X*(Kmu*Kmu), X2*(Kmu*Kmu))
        ids['chdX'] = (Ml*Ml + A1*Ml*Kl - (Xq0 + X)*(Kl*Kl), X2*(Kl*Kl))
        ids['dblY'] = (Mu*(X2 - X) + Y*Kmu, NY2*Kmu)
        ids['chdY'] = (Ml*(X2 - Xq0) + Yq0*Kl, NY2*Kl)
    YXn = Y*Xn
    ids['eqTx'] = (YXn*YXn + A1*YXn*Kx - X*(Kx*Kx), twU(X)*(Kx*Kx))
    ids['eqTy'] = (-(YXn*(twU(X) - X)) - Y*Kx - A1*twU(X)*Kx - A3*Kx, twU(Y)*Kx)
    YZ = (Y - Yq0)*Zn
    ids['eqQx'] = (YZ*YZ + A1*YZ*Kz - (X + Xq0)*(Kz*Kz), twV(X)*(Kz*Kz))
    ids['eqQy'] = (-(YZ*(twV(X) - X)) - Y*Kz - A1*twV(X)*Kz - A3*Kz, twV(Y)*Kz)
    return ids
