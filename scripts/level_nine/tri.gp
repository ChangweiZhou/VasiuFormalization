yy; xx; cc; ww;
W = Mod(ww, ww^2+ww+1);
b = -cc*(W+2)/3;
a1 = 3*cc-1;
a3 = -3*cc^2 - b - 3*b*cc;
b2 = a1^2; b4 = a1*a3; b6 = a3^2;
psi2sq = 4*xx^3 + b2*xx^2 + 2*b4*xx + b6;
psi3 = 3*xx^4 + b2*xx^3 + 3*b4*xx^2 + 3*b6*xx;
chi4 = 2*xx^6 + b2*xx^5 + 5*b4*xx^4 + 10*b6*xx^3 - b4*b6*xx - b6^2;
N = xx*psi3^2 - psi2sq*chi4;
print("deg N = ", poldegree(N,xx), " lead ", pollead(N,xx));
\\ generic doubling and tripling with y as polmod over the curve
crv = yy^2 + (a1*xx + a3)*yy - xx^3;
Yg = Mod(yy, crv);
add(P1, P2) = {
  my(l, x3, nu);
  if (P1[1] == P2[1] && P1[2] == P2[2],
     l = (3*P1[1]^2 - a1*P1[2]) / (2*P1[2] + a1*P1[1] + a3),
     l = (P2[2] - P1[2]) / (P2[1] - P1[1]));
  x3 = l^2 + a1*l - P1[1] - P2[1];
  nu = P1[2] - l*P1[1];
  [x3, -(l + a1)*x3 - nu - a3]
};
P = [xx, Yg];
P2 = add(P, P);
P3 = add(P2, P);
X3 = lift(P3[1]);
Y3 = lift(P3[2]);
print("X3 degree in yy: ", poldegree(X3, yy));
X3n = numerator(X3); X3d = denominator(X3);
print("X3 = N/psi3^2 check: ", simplify(X3 - N/psi3^2));
