read("triQ2.gp"); read("aux.gp"); read("data.gp"); read("dumpdata.gp");
xinvM = kummat(fxinv); tinvM = kummat(ftinv); xmcM = kummat(fxmcinv);
Xs = slots(ex, lam^2); Ys = slots(ey, lam^3);
cx = clearpoly(xinvM, lam^-2); ct = clearpoly(tinvM, lam^-3); cz = clearpoly(xmcM, lam^-2);
Xns = slots(xinvM, cx[1]*lam^-2); Dns = slots(tinvM, ct[1]*lam^-3); Zns = slots(xmcM, cz[1]*lam^-2);
print("Kx exps [k3,c,e,f] = ", cx[2], "  Kd = ", ct[2], "  Kz = ", cz[2]);
write("dataQ.txt", [Xs, Ys, Xns, Dns, Zns, cx[2], ct[2], cz[2]]);
