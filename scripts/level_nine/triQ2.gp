read("triQ.gp");
U = r10 / (3*cc + 1);
V = r01 / (3*cc - W);
print("U^3 = ", lift(U^3));
print("V^3 = ", lift(V^3));
ex = matrix(3,3); ey = matrix(3,3);
{
for (i = 0, 2, for (j = 0, 2,
  my(rx = resf(i,j,1), ry = resf(i,j,2), m = U^i * V^j, qx, qy);
  qx = lift(rx / m); qy = lift(ry / m);
  if (poldegree(qx, xx) > 0 || poldegree(qy, xx) > 0, print("NONCONSTANT at ", i, j));
  ex[i+1, j+1] = polcoef(qx, 0, xx) / 9;
  ey[i+1, j+1] = polcoef(qy, 0, xx) / 9));
}
{
for (i = 0, 2, for (j = 0, 2, print("ex[",i,",",j,"] = ", ex[i+1,j+1])));
for (i = 0, 2, for (j = 0, 2, print("ey[",i,",",j,"] = ", ey[i+1,j+1])));
}
write("coeffs_Q.gp", "exQ = ", ex, ";");
write("coeffs_Q.gp", "eyQ = ", ey, ";");
