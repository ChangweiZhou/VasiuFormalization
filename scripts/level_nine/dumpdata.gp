\\ usage: after reading tri3.gp (or triQ2.gp) + aux.gp + data.gp, set PREFIX and call dumpall(file)
lam = 27*cc*(3*cc + W^2);
Ee = 3*cc + W^2; Ff = 3*cc - W;
\\ clearing polynomial: c^a e^b f^g * 3^k making s*M integral polynomial
clearpoly(M, s) = {
  my(D = clearfac(M, s), a = 0, bb = 0, g = 0, t, K, k, ok, den);
  while (substpol(D, cc, 0) == 0, D = D / cc; a++);
  while (poldegree(D, cc) > 0 && substpol(D, cc, -W^2/3) == 0, D = D / (cc + W^2/3); bb++);
  while (poldegree(D, cc) > 0 && substpol(D, cc, W/3) == 0, D = D / (cc - W/3); g++);
  if (poldegree(D, cc) > 0, error("bad clearing factor"));
  K = cc^a * Ee^bb * Ff^g;
  \\ find power of 3 making everything integral
  for (k = 0, 40,
    ok = 1;
    for (i = 1, 3, for (j = 1, 3,
      t = 3^k * K * s * M[i, j];
      if (t != 0, if (poldegree(denominator(t), cc) > 0, ok = 0; break);
        my(q = numerator(t)/denominator(t));
        for (m = 0, poldegree(q, cc), my(co = lift(polcoef(q, m, cc)));
          if (denominator(polcoef(co,0,ww)) != 1 || denominator(polcoef(co,1,ww)) != 1, ok = 0))));
      if (!ok, break));
    if (ok, return([3^k * K, [k, a, bb, g]])));
  error("no power of 3 works");
};
