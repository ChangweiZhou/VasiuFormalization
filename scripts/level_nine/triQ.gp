read("tri.gp");
Ay = polcoef(Y3, 0, yy); By = polcoef(Y3, 1, yy);
NQ = N - cc*psi3^2;
Nm = NQ;
toL(f) = { my(n = numerator(f), d = denominator(f)); Mod(n, Nm) / Mod(d, Nm) };
xL = Mod(xx, Nm);
\\ y(3P) = Ay + By*y = b + c
yL = (toL(b + cc) - toL(Ay)) / toL(By);
print("curve check: ", yL^2 + (a1*xL + a3)*yL - xL^3 == 0);
addL(P1, P2) = {
  my(l, x3, nu);
  l = (P2[2] - P1[2]) / (P2[1] - P1[1]);
  x3 = l^2 + a1*l - P1[1] - P2[1];
  nu = P1[2] - l*P1[1];
  [x3, -(l + a1)*x3 - nu - a3]
};
PL = [xL, yL];
G = vector(3, k, vector(3, l, 0));
G[1][1] = PL;
{
for (k = 1, 2, G[k+1][1] = addL(G[k][1], [Mod(0,Nm), Mod(0,Nm)]));
for (k = 0, 2, for (l = 1, 2, G[k+1][l+1] = addL(G[k+1][l], [Mod(cc,Nm), Mod(b+cc,Nm)])));
}
resf(i, j, idx) = sum(k = 0, 2, sum(l = 0, 2, W^(-(i*k + j*l)) * G[k+1][l+1][idx]));
r10 = resf(1,0,1); r01 = resf(0,1,1);
k10 = lift(r10^3); k01 = lift(r01^3);
print("deg: ", poldegree(k10, xx), " ", poldegree(k01, xx));
k10 = polcoef(k10, 0, xx); k01 = polcoef(k01, 0, xx);
print("r10^3 = ", k10);
print("r01^3 = ", k01);
