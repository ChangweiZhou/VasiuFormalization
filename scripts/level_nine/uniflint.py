# alpha-model normal forms with flint; variables ordered (w, al, U, T, V)
import flint
NAMES = ('w','al','U','T','V')
CTX = flint.fmpz_mpoly_ctx.get(NAMES, 'lex')
w, al, U, T, V = CTX.gens()
A1 = 3*al; A3 = al**3 - 1
def red(p, idx, deg, kappa):
    while True:
        dd = p.to_dict()
        hi = {m: co for m, co in dd.items() if m[idx] >= deg}
        if not hi: return p
        t = CTX.from_dict({tuple(m[i] - (deg if i == idx else 0) for i in range(5)): co for m, co in hi.items()})
        lo = CTX.from_dict({m: co for m, co in dd.items() if m[idx] < deg})
        p = lo + t*kappa
CrelT = U**3 + 3*al*U*T + A3
RAD = None
def nf(p):
    for _ in range(100):
        q = p
        if RAD is not None: q = red(q, 4, 3, RAD)
        q = red(q, 3, 3, CrelT)
        q = red(q, 0, 2, -w - 1)
        if q == p: return p
        p = q
    raise Exception
L1 = T - U - al; Lw = nf(T - w*U - al*w**2); Lw2 = nf(T - w**2*U - al*w)
RAD = nf(-w*Lw**2*Lw2)
def Nz(z): return nf(-w**2*V**2*L1*Lw2 - z*V - al*z**2)
Nw, Nw2 = Nz(w), Nz(nf(w**2))
X = nf(-Nw*Nw2)
Y = nf(w*Nw**2*Nw2 + A1*Nw*Nw2 - A3)
XR = U*T; YR = U**3
PSI = nf(2*YR + A1*XR + A3)
def nested(p):
    # nested lists: [V][T][U][w][al] -> ints
    dd = p.to_dict()
    dV = max([m[4] for m in dd] + [0]); 
    out = []
    for i in range(3):
        Tl = []
        for j in range(3):
            du = max([m[2] for m in dd if m[4]==i and m[3]==j] + [-1])
            Ul = []
            for k in range(du+1):
                Wl = []
                for l in range(2):
                    da = max([m[1] for m in dd if m[4]==i and m[3]==j and m[2]==k and m[0]==l] + [-1])
                    Wl.append([int(dd.get((l, n, k, j, i), 0)) for n in range(da+1)])
                Ul.append(Wl)
            Tl.append(Ul)
        out.append(Tl)
    return out
