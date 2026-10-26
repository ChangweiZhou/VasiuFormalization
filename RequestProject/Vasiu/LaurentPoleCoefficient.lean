import RequestProject.Vasiu.TargetOverlapDifferentialRestrictionCoefficients

/-! Exact pole extraction in the SAME original target overlap. The multiplier
is the literal infinity coordinate to the nth power, not a chosen inverse.
Positive order is explicit; order zero is intentionally not claimed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM

lemma laurent_pole_residue (K : Type u) [Field K]
    (p : Polynomial K) (n : ℕ) (hn : 0 < n) :
    ((LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial K) *
      Polynomial.toLaurent p) (-1) = p.coeff (n - 1) := by
  have hdegree : - -(n : ℤ) + (-1 : ℤ) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [LaurentPolynomial.T, AddMonoidAlgebra.single_mul_apply, one_mul, hdegree,
    Polynomial.toLaurent_apply]
  change (Finsupp.mapDomain (fun k : ℕ => (k : ℤ)) p.toFinsupp)
    ((n - 1 : ℕ) : ℤ) = p.coeff (n - 1)
  exact Finsupp.mapDomain_apply Int.ofNat_injective p.toFinsupp (n - 1)

namespace ProjectiveLine

lemma overlapLaurentAlgEquiv_overlapY_pow (K : Type u) [Field K] (n : ℕ) :
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    overlapLaurentAlgEquiv K ((overlapY K)^n) = LaurentPolynomial.T (-(n : ℤ)) := by
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  rw [map_pow]
  change (overlapLaurentAlgEquiv K (resO inf_le_right
    (chartPolynomialRingEquiv K 1 0 one_ne_zero_fin2 Polynomial.X))) ^ n = _
  rw [overlapLaurentAlgEquiv_one_restriction, Polynomial.toLaurent_X,
    LaurentPolynomial.invert_T, LaurentPolynomial.T_pow]
  congr 1
  omega

lemma targetOverlapResidue_pole_polynomial (K : Type u) [Field K]
    (p : Polynomial K) (n : ℕ) (hn : 0 < n) :
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    targetOverlapResidue K ((overlapY K)^n •
      ((p1Struct K).kaehler.presheaf.map
        (homOfLE (show targetOverlap K ≤ U₀ K from inf_le_left)).op
        (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 p •
          chartDifferentialGenerator K 0 1 zero_ne_one_fin2))) = p.coeff (n-1) := by
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  rw [targetOverlapResidue_apply, targetOverlapDifferentialCoefficient_smul,
    overlapLaurentAlgEquiv_overlapY_pow, targetOverlap_zero_polynomial_form]
  exact laurent_pole_residue K p n hn

end ProjectiveLine
end VasiuICM
#print axioms VasiuICM.laurent_pole_residue
#print axioms VasiuICM.ProjectiveLine.targetOverlapResidue_pole_polynomial
