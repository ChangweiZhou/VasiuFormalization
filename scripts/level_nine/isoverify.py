import sympy as sp
al,x,y,xp,yp,U,T=sp.symbols('al x y xp yp U T')
A1=3*al; A3=al**3-1
curve = y**2 + A1*x*y + A3*y - x**3
m = x**3 + A1*A3*x + A3**2
Yn = y*x**3 + (-9*al**5+9*al**2)*x**2 + ((-3*al**4+3*al)*y + (-6*al**7+12*al**4-6*al))*x + ((-2*al**6+4*al**3-2)*y + (-al**9+3*al**6-3*al**3+1))
n2 = xp**3 + 6*al**2*xp**2 + (9*al**4+27*al)*xp + (81*al**3-27)
Yn2 = yp*xp**3 + (9*al**2*yp - 81*al**2)*xp**2 + ((27*al**4-27*al)*yp + (-378*al**4+135*al))*xp + ((27*al**6-81*al**3+54)*yp + (-405*al**6+189*al**3-27))
b2=A1**2; b4=A1*A3; b6=A3**2
psi3 = 3*x**4 + b2*x**3 + 3*b4*x**2 + 3*b6*x
print('I1', sp.expand(psi3 - 3*x*(m + 3*al**2*x**2)))
N = x*psi3**2 - (4*x**3+b2*x**2+2*b4*x+b6)*(2*x**6+b2*x**5+5*b4*x**4+10*b6*x**3-b4*b6*x-b6**2)
q = x**2
Ntil = sp.expand(sp.expand(n2.subs(xp, m/q)*q**3))
print('I2', sp.expand(N - (Ntil - 6*al**2*q*(m+3*al**2*q)**2)))
import re
Om = sp.sympify(open('omega3.txt').read())  # omega in x,y with a1,a3?
print('omega free syms', Om.free_symbols)
a1s,a3s=sp.symbols('a1 a3')
Om = Om.subs({a1s:A1, a3s:A3})
def redy(e):
    P = sp.Poly(sp.expand(e), y)
    r = sp.rem(P, sp.Poly(curve, y))
    return sp.expand(r.as_expr())
for (s,t) in [(3*al, 4*al**3-13), (-6*al, 14-23*al**3)]:
    u = 3 if s == 3*al else -3
    Hy = Yn2 - s*(n2 - 6*al**2*(xp+3*al**2)**2)*(xp+3*al**2) - t*(xp+3*al**2)**3
    Ht = sp.expand(sp.together(Hy.subs({xp: m/q, yp: Yn/x**3})*x**9))
    Ht = sp.expand(sp.cancel(Ht))
    d = redy(Om*u**3/27 - Ht) if False else redy(Om - Ht*(27/sp.Integer(u**3)))
    print('u', u, 'I3 residual zero:', d == 0)
Xq = 3*(U**2+U*T+T**2+al*(T-U))
Yq = 4*al**3 + 9*al**2*U - 9*al*U**2 + 9*al*U*T + 9*U**3 + 9*U**2*T + 9*U*T**2 - 4
Crel = T**3 - (U**3 + 3*al*U*T + al**3 - 1)
def redT(e):
    return sp.expand(sp.rem(sp.Poly(sp.expand(e), T), sp.Poly(Crel, T)).as_expr())
s,t = 3*al, 4*al**3-13
Hy = Yn2 - s*(n2 - 6*al**2*(xp+3*al**2)**2)*(xp+3*al**2) - t*(xp+3*al**2)**3
S3 = n2.subs(xp,Xq) - 6*al**2*(Xq+3*al**2)**2 - 9*U*T*(Xq+3*al**2)**2
S4 = Hy.subs({xp:Xq, yp:Yq}) - 27*U**3*(Xq+3*al**2)**3
print('S3', redT(S3)); print('S4', redT(S4))
# on E'
a4p=-15*al**4+15*al; a6p=-34*al**6+41*al**3-7
print('Q on E1', redT(Yq**2 + A1*Xq*Yq + A3*Yq - Xq**3 - a4p*Xq - a6p))
# quotients for linear_combination
for nm,e in [('S3',S3),('S4',S4)]:
    qq, rr = sp.div(sp.Poly(sp.expand(e),T), sp.Poly(Crel,T))
    print(nm,'quotient terms', len(qq.as_expr().as_ordered_terms()))
    open(nm+'_quot.txt','w').write(str(qq.as_expr()))
