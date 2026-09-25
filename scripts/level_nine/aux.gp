\\ Kummer coefficients of auxiliary quantities for the trisection point (target given by TGT)
\\ assumes G (translates), W, a1, a3, b, cc, U, V defined; computes matrix of coefficients of f(point)
kummat(f) = {
  my(M = matrix(3,3), val, q);
  for (i = 0, 2, for (j = 0, 2,
    val = sum(k = 0, 2, sum(l = 0, 2, W^(-(i*k + j*l)) * f(G[k+1][l+1])));
    q = lift(val / (U^i * V^j));
    if (poldegree(q, xx) > 0, error("nonconstant"));
    M[i+1, j+1] = polcoef(q, 0, xx) / 9));
  M
};
fx(P) = P[1];
fy(P) = P[2];
fxinv(P) = 1 / P[1];
ftinv(P) = 1 / (2*P[2] + a1*P[1] + a3);
fmu(P) = (3*P[1]^2 - a1*P[2]) / (2*P[2] + a1*P[1] + a3);
fxmcinv(P) = 1 / (P[1] - cc);
