idx = [(i, j) for i in range(3) for j in range(3)]
def f(i, j): return f"e{i}{j}"
# KV.mul definition
lines = []
for (m, n) in idx:
    terms = []
    for (i, j) in idx:
        k, l = (m - i) % 3, (n - j) % 3
        t = f"ZW.mul a.{f(i,j)} b.{f(k,l)}"
        if i + k >= 3: t = f"ZW.mul ku ({t})"
        if j + l >= 3: t = f"ZW.mul kv ({t})"
        terms.append(t)
    expr = terms[0]
    for t in terms[1:]:
        expr = f"ZW.add ({expr}) ({t})"
    lines.append(f"  {f(m,n)} := {expr}")
mul_def = "\n".join(lines)
# mul_aux certificate
A = lambda i, j: f"A{i}{j}"; B = lambda i, j: f"B{i}{j}"
def mono(base, e):
    if e == 0: return "1"
    if e == 1: return base
    return f"{base} ^ {e}"
lhs = " + ".join(f"{A(i,j)} * {mono('u',i)} * {mono('v',j)}" for (i,j) in idx)
rhs_B = " + ".join(f"{B(i,j)} * {mono('u',i)} * {mono('v',j)}" for (i,j) in idx)
rterms = []
cu, cv = [], []
for (i, j) in idx:
    for (k, l) in idx:
        al = 1 if i + k >= 3 else 0; be = 1 if j + l >= 3 else 0
        s, t = (i + k) % 3, (j + l) % 3
        coef = f"{A(i,j)} * {B(k,l)}" + (" * Ku" if al else "") + (" * Kv" if be else "")
        rterms.append(f"{coef} * {mono('u',s)} * {mono('v',t)}")
        if al: cu.append(f"{A(i,j)} * {B(k,l)} * {mono('u',s)} * {mono('v', t + 3*be)}")
        if be: cv.append(f"{A(i,j)} * {B(k,l)}" + (" * Ku" if al else "") + f" * {mono('u',s)} * {mono('v',t)}")
rhs = " + ".join(rterms)
cert = f"({' + '.join(cu)}) * hu + ({' + '.join(cv)}) * hv"
open('mul_def.lean.txt','w').write(mul_def)
open('mul_aux.lean.txt','w').write(f"""theorem mul_aux {{S : Type*}} [CommRing S]
    (A00 A01 A02 A10 A11 A12 A20 A21 A22 B00 B01 B02 B10 B11 B12 B20 B21 B22 Ku Kv u v : S)
    (hu : u ^ 3 = Ku) (hv : v ^ 3 = Kv) :
    ({lhs}) * ({rhs_B}) =
      {rhs} := by
  linear_combination {cert}
""")
print(len(mul_def), len(cert))
