# BGV356 manuscript audit memo

**11 November 2026**

This memo records findings on Borisov, Gabber, and Vasiu’s *On endomorphisms of affine spaces and the Jacobian problem*, Version 356. The supplied arXiv archive and the separately supplied files match byte-for-byte. The SHA-256 of BGV356.tex is 11cc7566868fe01caf9c90644e9bc51861a8367fa13a0969b31f11f4b647e68d. The review covered all 34 sections and 231 numbered environments. Some external citations still need verification. Line numbers below refer to the TeX source. [arXiv:2609.05746v1](https://arxiv.org/abs/2609.05746v1)

## Counterexamples to printed claims

- **Theorem 2.4(2), lines 462 and 2347.** With \(p=2,m=1,s=0\), the claim requires geometric degree two and an affine-linear representative in each one-sided automorphism coset. A dominant affine-linear self-map has geometric degree one. The construction \((y+xy^2,-x)\) gives both one-sided algebraic degrees equal to three. The construction’s formula needs the maximum of three and the printed expression.
- **Theorem 28.1(2.b), lines 4305–4352.** With \(p=2,l=m=s=q=1,\delta=-1\), the target coordinates \((1,0)\) force \(x\ne0\) and \(z=y=(x-1)/x^2\). The last coordinate is \(1-1/x\), so \((1,0,1)\) is omitted. The degree-three case of the surjective existence corollary at line 4418 needs a different construction or proof.
- **Theorem 28.2, lines 4356–4403.** The displayed map uses \(x^{pl}\) in the third coordinate and the elimination uses \(x^{pq}\). For \(p=2,l=1,m=2,q=3,\delta=-1\), the printed map has degree eight and the statement claims seven. The fixed-point set should also use \(\beta^{pl}=\beta\). Even with those changes, for \(p=2,l=m=q=1\) and \(a\notin\{0,1\}\) the map omits \((a,0,-1/(a-a^2)^2)\), outside the claimed complement.
- **Example 26.15, lines 4137–4143.** For a normalized quadratic map \(X\mapsto X+AX^{[2]}\) in characteristic two, the inverse condition is \(AA^{[2]}=0\). The reduced matrix locus is the two-dimensional affine cone over the twisted cubic. Including the five affine parameters gives dimension seven and one irreducible component. The example reports dimension six and three components.
- **Example 31.2, lines 5099–5122.** At the three specified points the completed quadratic resolvent has equation \(UV+S^3=0\). Set \(a=x_1^3+1\), \(t=x_2\), and solve \(r^2+r=a^2+x_1^2t^2\) by Hensel’s lemma. The two factors \(z+tr\) and \(z+t(1+r)\), together with \(S=x_1^{1/3}a\), give the coordinates. These are rational double points of type \(A_2\). The corresponding connected cyclic cubic cover of the puncture is the standard regular cover.

## Proof dependencies to resolve

- **Theorem 30.1(3.b), lines 4922–4925.** The fiber-length argument for the doubled ramification component fails locally. In characteristic zero the finite flat cubic \((t,y)\mapsto(t^2+y,t^3+\tfrac32ty)\) has branch cusp \(v^2=u^3\). The doubled component \(y^2=0\) has length three over the cusp, whose normalization has fiber length two there. The thickening need not factor through the normalization. A new argument using the global hypotheses is needed before using the branch-curve conclusion or its consequences in Corollary 30.3.
- **Theorem 16.8, lines 2685–2687.** The residue field of a closed point in the characteristic-zero generic fiber cannot be finite. The proposed repair specializes in the total finite-type model over \(\mathbb Z\), uses openness there, and then restricts back to the generic fiber.
- **Theorem 7.2, line 1491.** The rank-two cancellation citation for smooth threefolds requires \(2\) invertible. The characteristic-two case needs a separate argument or a narrower hypothesis. [Fasel–Rao–Swan, Theorem 7.5](https://arxiv.org/pdf/1107.1051)

For formalization, the explicit fiber calculations and completed local equation are suitable focused checks. Keep the surjective degree-three case and the cubic branch-curve conclusion open until their arguments are supplied. This memo concerns the BGV manuscript. The repository’s integral canonical model proofs are outside its scope.
