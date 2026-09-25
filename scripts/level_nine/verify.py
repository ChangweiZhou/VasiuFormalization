from nf import *
W = ZW_W; C = ZW_C
E = zadd(zmul(zconst(3), C), zmul(W, W))
F = zadd(zmul(zconst(3), C), zneg(W))
lam = zmul(zmul(zconst(27), C), E)
lam2 = zmul(lam, lam); lam3 = zmul(lam2, lam)
a1 = zadd(zmul(zconst(3), C), zconst(-1))
A1 = zmul(lam, a1)
lam3d3 = zmul(zmul(zconst(6561), zpow(C, 3)), zpow(E, 3))
A3 = zadd(zmul(lam3, zmul(zadd(W, zconst(-1)), zpow(C, 2))), zmul(lam3d3, zmul(zadd(W, zconst(2)), C)))
Xq0 = zmul(lam2, C)
Yq0 = zmul(lam3d3, zmul(zadd(zconst(1), zneg(W)), C))
def Kpoly(ex):
    k, a, b, g = ex
    return zmul(zmul(zmul(zconst(3**k), zpow(C, a)), zpow(E, b)), zpow(F, g))
def load(fn):
    d = parse_pari(open(fn).read())
    Xs, Ys, Xns, Dns, Zns, ex_x, ex_d, ex_z = d
    return dict(X=slots_to_kv(Xs), Y=slots_to_kv(Ys), Xn=slots_to_kv(Xns), Dn=slots_to_kv(Dns), Zn=slots_to_kv(Zns),
                Kx=Kpoly(ex_x), Kd=Kpoly(ex_d), Kz=Kpoly(ex_z), exps=(ex_x, ex_d, ex_z))
kP = (zmul(zadd(W, zconst(-1)), zpow(C, 2)), zmul(zmul(zmul(zconst(-9), W), zpow(C, 2)), zpow(E, 2)))
kQ = (zmul(zmul(zmul(zconst(9), zadd(W, zconst(2))), C), F), zmul(zmul(zconst(9), zadd(W, zconst(-1))), C))
def check(pt, kap, target):
    ku, kv = kap
    M = lambda a, b: kmul(ku, kv, a, b)
    K = kof
    X, Y, Xn, Dn, Zn = pt['X'], pt['Y'], pt['Xn'], pt['Dn'], pt['Zn']
    Kx, Kd, Kz = K(pt['Kx']), K(pt['Kd']), K(pt['Kz'])
    kA1, kA3, kXq0, kYq0 = K(A1), K(A3), K(Xq0), K(Yq0)
    two, three = K(zconst(2)), K(zconst(3))
    res = {}
    res['onCurve'] = ksub(kadd(kadd(M(Y, Y), M(M(kA1, X), Y)), M(kA3, Y)), M(M(X, X), X))
    res['xinv'] = ksub(M(X, Xn), Kx)
    D = kadd(kadd(M(two, Y), M(kA1, X)), kA3)
    res['tinv'] = ksub(M(D, Dn), Kd)
    Z = ksub(X, kXq0)
    res['zinv'] = ksub(M(Z, Zn), Kz)
    N = ksub(M(three, M(X, X)), M(kA1, Y))
    X2 = ksub(kadd(M(M(N, N), M(Dn, Dn)), M(M(M(kA1, N), Dn), Kd)), M(M(two, X), M(Kd, Kd)))
    NY2 = kadd(M(M(N, Dn), ksub(X2, M(X, M(Kd, Kd)))), M(Y, M(Kd, M(Kd, Kd))))
    if target == 'T':
        Mm = M(kneg(kadd(kadd(Y, M(kA1, X)), kA3)), Xn)
        X2p = ksub(kadd(M(Mm, Mm), M(M(kA1, Mm), Kx)), M(X, M(Kx, Kx)))
        res['dblX'] = ksub(M(X2, M(Kx, Kx)), M(X2p, M(Kd, Kd)))
        res['dblY'] = ksub(M(NY2, M(Kx, M(Kx, Kx))), M(M(Mm, X2p), M(Kd, M(Kd, Kd))))
    else:
        Mm = kneg(M(kadd(kadd(kadd(kYq0, Y), M(kA1, X)), kA3), Zn))
        X2p = ksub(kadd(M(Mm, Mm), M(M(kA1, Mm), Kz)), M(kadd(kXq0, X), M(Kz, Kz)))
        NY2p = kadd(M(Mm, ksub(X2p, M(kXq0, M(Kz, Kz)))), M(kYq0, M(Kz, M(Kz, Kz))))
        res['dblX'] = ksub(M(X2, M(Kz, Kz)), M(X2p, M(Kd, Kd)))
        res['dblY'] = ksub(M(NY2, M(Kz, M(Kz, Kz))), M(NY2p, M(Kd, M(Kd, Kd))))
    # equivariance with T: P(wu, v) = P + T
    XU, YU = ktwistU(X), ktwistU(Y)
    YXn = M(Y, Xn)
    res['eqTx'] = ksub(ksub(kadd(M(YXn, YXn), M(M(kA1, YXn), Kx)), M(X, M(Kx, Kx))), M(XU, M(Kx, Kx)))
    res['eqTy'] = ksub(ksub(ksub(ksub(kneg(M(YXn, ksub(XU, X))), M(Y, Kx)), M(M(kA1, XU), Kx)), M(kA3, Kx)), M(YU, Kx))
    # equivariance with Q0: P(u, wv) = P + Q0
    XV, YV = ktwistV(X), ktwistV(Y)
    YZ = M(ksub(Y, kYq0), Zn)
    res['eqQx'] = ksub(ksub(kadd(M(YZ, YZ), M(M(kA1, YZ), Kz)), M(kadd(X, kXq0), M(Kz, Kz))), M(XV, M(Kz, Kz)))
    res['eqQy'] = ksub(ksub(ksub(ksub(kneg(M(YZ, ksub(XV, X))), M(Y, Kz)), M(M(kA1, XV), Kz)), M(kA3, Kz)), M(YV, Kz))
    return {k: kiszero(v) for k, v in res.items()}
if __name__ == '__main__':
    P = load('dataT.txt'); Q = load('dataQ.txt')
    print('P', check(P, kP, 'T'))
    print('Q', check(Q, kQ, 'Q'))
