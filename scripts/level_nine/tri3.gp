read("tri2.gp");
resf(i, j, idx) = sum(k = 0, 2, sum(l = 0, 2, W^(-(i*k + j*l)) * G[k+1][l+1][idx]));
U = r10 / (3*(3*cc + W^2));
V = r01 / 3;
print("U^3 = ", lift(U^3));
print("V^3 = ", factor(lift(lift(V^3))));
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
write("coeffs_T.gp", "exT = ", ex, ";");
write("coeffs_T.gp", "eyT = ", ey, ";");
