import RequestProject.Vasiu.AdjointRationalHodgeDomain
import RequestProject.Vasiu.AdjointScalarPointNaturality
import RequestProject.Vasiu.AdjointPrincipalThreePointLift
import RequestProject.Vasiu.ToricAssembledScalarCoverLevel

/-! Reflection of the actual double-coset relation through GL2 → PGL2 at
the exact principal-three level, for the produced descended Hodge action.
This does not identify a separate adjoint Shimura datum or a deck quotient. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
open AffineGroupHopf GL2Adjoint ModularCurveShimura StandardModularHodgePeriod
open StandardModularMultiplicativePoints

/-- Naturality of the actual represented quotient point map. -/
theorem adjointPoint_rationalToAdele (q : gl2.Points ℚ) :
    Hom.pointsMap adjointQuotient (rationalPointToFiniteAdele gl2 q) =
      rationalPointToFiniteAdele pgl2 (Hom.pointsMap adjointQuotient q) := by
  apply Points.ext
  intro a
  rfl

def adjointProjectPair (x : HodgeDomain × gl2.Points RationalFiniteAdeleRing) :
    HodgeDomain × pgl2.Points RationalFiniteAdeleRing :=
  (x.1, Hom.pointsMap adjointQuotient x.2)

/-- Every witness of the descended adjoint relation lifts to a genuine cover
relation. The central defect is removed by the actual toric class-set theorem. -/
theorem adjointPrincipalThree_relation_reflects
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (x y : HodgeDomain × gl2.Points RationalFiniteAdeleRing)
    (h : adelicEquivalent pgl2 adjointRationalHodgeDomain
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5))
      (adjointProjectPair x) (adjointProjectPair y)) :
    adelicEquivalent gl2 modularRationalHodgeDomain
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)) x y := by
  obtain ⟨q, k, hJ, hA⟩ := h
  obtain ⟨q0, hq⟩ := adjointQuotient_fieldPoints_surjective (F := ℚ) q
  obtain ⟨k0, hk, hkq⟩ := principalThreeAdjointPoint_exists_principalLift
    p hp hp5 k.val k.property
  let t := rationalPointToFiniteAdele gl2 q0 * x.2 * k0
  have ht : Hom.pointsMap adjointQuotient t = Hom.pointsMap adjointQuotient y.2 := by
    change _ = _ at hA
    dsimp only [adjointProjectPair] at hA
    dsimp only [t]
    rw [map_mul, map_mul, adjointPoint_rationalToAdele, hq, hkq]
    exact hA.symm
  have hker : Hom.pointsMap adjointQuotient (y.2 * t⁻¹) = 1 := by
    rw [map_mul, map_inv, ht, mul_inv_cancel]
  obtain ⟨u, hu⟩ := (adjointPoint_eq_one_iff_scalar RationalFiniteAdeleRing _).mp hker
  obtain ⟨r, z, hz, hfac⟩ := scalarPointHom_adelic_factorization p hp hp5 u
  let sz := scalarPointHom RationalFiniteAdeleRing (unitOfPoint z)
  have hsz := toricAssembled_scalarPoint_mem_coverLevel p hp hp5 z hz
  refine ⟨scalarPointHom ℚ r * q0, ⟨k0 * sz, ?_⟩, ?_, ?_⟩
  · exact Subgroup.mul_mem _ hk hsz
  · dsimp only [adjointProjectPair] at hJ
    rw [← hq] at hJ
    change y.1 = adjointRationalHodgePerm (Hom.pointsMap adjointQuotient q0) x.1 at hJ
    rw [adjointRationalHodgePerm_quotient] at hJ
    change y.1 = rationalConjugateHodgePoint q0 x.1 at hJ
    change y.1 = rationalConjugateHodgePoint (scalarPointHom ℚ r * q0) x.1
    letI : MulAction (gl2.Points ℚ) HodgeDomain :=
      modularRationalHodgeDomain.rationalPointAction
    change y.1 = (scalarPointHom ℚ r * q0) • x.1
    rw [mul_smul]
    change y.1 = rationalConjugateHodgePoint (scalarPointHom ℚ r)
      (rationalConjugateHodgePoint q0 x.1)
    change y.1 = rationalConjugateHodgePoint (modularRationalScalarPoint r)
      (rationalConjugateHodgePoint q0 x.1)
    rw [modularRationalScalarPoint_conjugate]
    exact hJ
  · change y.2 = rationalPointToFiniteAdele gl2 (scalarPointHom ℚ r * q0) *
      x.2 * (k0 * sz)
    have hcentral : sz * t = t * sz := scalarPointHom_commute (unitOfPoint z) t
    calc
      y.2 = scalarPointHom RationalFiniteAdeleRing u * t := by rw [← hu]; group
      _ = rationalPointToFiniteAdele gl2 (scalarPointHom ℚ r) * t * sz := by
        rw [hfac]
        change (_ * sz) * t = _
        rw [mul_assoc, hcentral, ← mul_assoc]
      _ = _ := by dsimp only [t]; rw [map_mul]; group

#print axioms adjointPoint_rationalToAdele
#print axioms adjointPrincipalThree_relation_reflects
end VasiuICM
