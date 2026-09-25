read("tri.gp");
Ay = polcoef(Y3, 0, yy); By = polcoef(Y3, 1, yy);
print("Y3 deg in yy: ", poldegree(Y3, yy));
\\ work in L = K[xx]/N
Nm = N;
toL(f) = { my(n = numerator(f), d = denominator(f)); Mod(n, Nm) / Mod(d, Nm) };
xL = Mod(xx, Nm);
yL = -toL(Ay) / toL(By);
\\ sanity: curve equation in L
print("curve check: ", yL^2 + (a1*xL + a3)*yL - xL^3);
\\ translation by a point S=(xs,ys) on points in L
addL(P1, P2) = {
  my(l, x3, nu);
  l = (P2[2] - P1[2]) / (P2[1] - P1[1]);
  x3 = l^2 + a1*l - P1[1] - P2[1];
  nu = P1[2] - l*P1[1];
  [x3, -(l + a1)*x3 - nu - a3]
};
T = [0, 0]; Q = [cc, b + cc];
PL = [xL, yL];
\\ grid of translates P + kT + lQ
G = vector(3, k, vector(3, l, 0));
G[1][1] = PL;
for (k = 1, 2, G[k+1][1] = addL(G[k][1], [Mod(0,Nm), Mod(0,Nm)]));
for (k = 0, 2, for (l = 1, 2, G[k+1][l+1] = addL(G[k+1][l], [Mod(cc,Nm), Mod(b+cc,Nm)])));
print("translates computed");
res(i, j) = sum(k = 0, 2, sum(l = 0, 2, W^(-(i*k + j*l)) * G[k+1][l+1][1]));
r10 = res(1, 0); r01 = res(0, 1);
c10 = r10^3; c01 = r01^3;
print("r10^3 degree in xx: ", poldegree(lift(c10), xx));
print("r01^3 degree in xx: ", poldegree(lift(c01), xx));
k10 = polcoef(lift(c10), 0, xx); k01 = polcoef(lift(c01), 0, xx);
print("r10^3 = ", factor(numerator(lift(k10))), " / ", factor(denominator(k10)));
print("r01^3 = ", k01);
