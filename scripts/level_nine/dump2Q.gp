read("triQ2.gp"); read("aux.gp"); read("data.gp"); read("dumpdata.gp");
\\ chord slope towards the target
fl0(P) = ((b + cc) - (-P[2] - a1*P[1] - a3)) / (cc - P[1]);
fX2(P) = my(m = fmu(P)); m^2 + a1*m - 2*P[1];
fN2(P) = my(m = fmu(P), X = m^2 + a1*m - 2*P[1]); m*(X - P[1]) + P[2];
muM = kummat(fmu); l0M = kummat(fl0); X2M = kummat(fX2); N2M = kummat(fN2);
cm = clearpoly(muM, lam); cl = clearpoly(l0M, lam); c2 = clearpoly(X2M, lam^2); c3 = clearpoly(N2M, lam^3);
Ms = slots(muM, cm[1]*lam); Ls = slots(l0M, cl[1]*lam); X2s = slots(X2M, c2[1]*lam^2); N2s = slots(N2M, c3[1]*lam^3);
print("Kmu ", cm[2], " Kell ", cl[2], " K2 ", c2[2], " K3 ", c3[2]);
write("data2Q.txt", [Ms, Ls, X2s, N2s, cm[2], cl[2], c2[2], c3[2]]);
