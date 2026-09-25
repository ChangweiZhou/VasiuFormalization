\\ convert Kummer coefficient matrices into integer slot data, with scaling
\\ element of Q(w)(c): r ; returns [p0, p1] integer coefficient vectors (const first) or error
rpart(r) = {
  my(n = numerator(r), d = denominator(r), q, p0, p1, co);
  if (r == 0, return([[],[]]));
  if (poldegree(d, cc) > 0, error("non-polynomial: ", r));
  q = n / d;
  p0 = vector(poldegree(q, cc) + 1); p1 = vector(poldegree(q, cc) + 1);
  for (k = 0, poldegree(q, cc),
    co = lift(polcoef(q, k, cc));
    p0[k+1] = polcoef(co, 0, ww); p1[k+1] = polcoef(co, 1, ww);
    if (denominator(p0[k+1]) != 1 || denominator(p1[k+1]) != 1, error("non-integral: ", r)));
  [p0, p1]
};
slots(M, s) = vector(3, i, vector(3, j, rpart(s * M[i, j])));
\\ minimal clearing factor for inverse data: returns K (rational function) such that K*s*M is polynomial integral
clearfac(M, s) = {
  my(D = 1, den, t);
  for (i = 1, 3, for (j = 1, 3,
    t = s * M[i, j];
    if (t != 0, den = denominator(t); D = lcm(D, den))));
  D
};
