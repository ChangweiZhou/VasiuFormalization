exec(open('uniflint.py').read())
def conjV(p, k): return nf(p.compose(w, al, U, T, nf(w**k)*V))
A3p = A3
cc = nf(conjV(X,1)*conjV(X,2))      # X * cc = -A3^2
chk = nf(X*cc + A3**2); print('X*cc = -A3^2:', chk == 0)
def divA3(p, k):
    q, r = divmod(p, A3**k) if False else (None, None)
    return p
# Xq * X^2 = X^3 + A1 A3 X + A3^2 ;  1/X = -cc/A3^2
num = nf(X**3 + A1*A3*X + A3**2)
XqA = nf(num*cc*cc)          # = Xq * A3^4
Yn = nf(Y*X**3 + (-9*al**5+9*al**2)*X**2 + ((-3*al**4+3*al)*Y + (-6*al**7+12*al**4-6*al))*X + ((-2*al**6+4*al**3-2)*Y + (-al**9+3*al**6-3*al**3+1)))
YqA = nf(Yn*cc*cc*cc)        # = Yq * (-A3^2)^3 ... sign: 1/X^3 = -cc^3/A3^6
def exact_div(p, d):
    # divide polynomial p by d (in al only) exactly if possible
    q = CTX.from_dict({})
    try:
        return p / d if (p % d) == 0 else None
    except Exception as e:
        return 'err '+str(e)
for nm,p,k in [('Xq',XqA,4),('Yq',YqA,6)]:
    q = exact_div(p, A3**k)
    print(nm, 'terms', len(p.to_dict()), 'divisible' if q is not None and not isinstance(q,str) else q)
    if q is not None and not isinstance(q,str): print('  quotient terms', len(q.to_dict())); print('  ', q if len(q.to_dict())<60 else '')
