import RequestProject.Vasiu.StandardModularIntegralAdjointFiniteAlgebra
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Ring.Commute

/-!
# Actual complex-point fibres of the fixed-algebra projection

The checked span by 1 and C shows that a coordinate-ring point is determined
by its fixed-algebra restriction and its C value. Since C squared is fixed,
equal restrictions force the two C values to agree up to sign. These are
exactly the two actual deck translates. No orbit-fibre assertion is an input.

This proves the fibres of the actual invariant projection, not its
surjectivity or a canonical scheme identification with an adelic quotient.
-/

noncomputable section
namespace VasiuICM.StandardModularInvariantPointFibres

open StandardModularIntegralLevelThree StandardModularIntegralDeckInvolution
open StandardModularIntegralAdjointQuotient

attribute [local instance] StandardModularIntegralDeckQuotient.affineSelfDistribMulAction
attribute [local instance] StandardModularIntegralAdjointQuotient.affineSelfModule

/-- Restrict an actual coordinate-ring point along the actual fixed-algebra
inclusion, the contravariant map of the existing quotient projection. -/
def restrictToFixed (phi : CoordinateRing ℚ →ₐ[ℚ] ℂ) : adjointSubalgebra ℚ →ₐ[ℚ] ℂ :=
  phi.comp (adjointSubalgebra ℚ).val

/-- The checked rank-two spanning theorem determines a point from its fixed
restriction and its value on the actual anti-invariant coordinate. -/
theorem point_ext_fixed_c (phi psi : CoordinateRing ℚ →ₐ[ℚ] ℂ)
    (hfixed : restrictToFixed phi = restrictToFixed psi)
    (hc : phi (c ℚ) = psi (c ℚ)) : phi = psi := by
  apply AlgHom.ext
  intro x
  have h2 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hx : x ∈ Submodule.span (adjointSubalgebra ℚ)
      ({1, c ℚ} : Set (CoordinateRing ℚ)) := by
    rw [span_one_c_eq_top ℚ h2]
    trivial
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx
  change (a : CoordinateRing ℚ) * 1 + (b : CoordinateRing ℚ) * c ℚ = x at hab
  have ha : phi (a : CoordinateRing ℚ) = psi (a : CoordinateRing ℚ) :=
    DFunLike.congr_fun hfixed a
  have hb : phi (b : CoordinateRing ℚ) = psi (b : CoordinateRing ℚ) :=
    DFunLike.congr_fun hfixed b
  rw [← hab]
  simp only [map_add, map_mul, map_one, mul_one, ha, hb, hc]

/-- The existing deck involution fixes the actual inclusion of the fixed
algebra, so its two point translates have the same projection. -/
theorem restrictToFixed_comp_sigma (phi : CoordinateRing ℚ →ₐ[ℚ] ℂ) :
    restrictToFixed (phi.comp (sigmaAlg ℚ)) = restrictToFixed phi := by
  apply AlgHom.ext
  intro a
  change phi (sigmaRingHom ℚ (a : CoordinateRing ℚ)) = phi (a : CoordinateRing ℚ)
  rw [(mem_adjointSubalgebra_iff ℚ _).mp a.property]

/-- Exact orbit fibres of the actual fixed-algebra projection on complex
points: equality after projection means equality or the actual deck translate. -/
theorem restrictToFixed_eq_iff (phi psi : CoordinateRing ℚ →ₐ[ℚ] ℂ) :
    restrictToFixed phi = restrictToFixed psi ↔
      psi = phi ∨ psi = phi.comp (sigmaAlg ℚ) := by
  constructor
  · intro hfixed
    have hsq : psi (c ℚ) ^ 2 = phi (c ℚ) ^ 2 := by
      let c2 : adjointSubalgebra ℚ := ⟨c ℚ ^ 2, by
        rw [mem_adjointSubalgebra_iff]
        simp only [map_pow, sigmaRingHom_c, neg_sq]⟩
      have heq := DFunLike.congr_fun hfixed c2
      change phi (c ℚ ^ 2) = psi (c ℚ ^ 2) at heq
      simpa only [map_pow] using! heq.symm
    obtain heq | hneg := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    · exact Or.inl (point_ext_fixed_c psi phi hfixed.symm heq)
    · right
      apply point_ext_fixed_c psi (phi.comp (sigmaAlg ℚ))
      · exact hfixed.symm.trans (restrictToFixed_comp_sigma phi).symm
      · simpa only [AlgHom.comp_apply, sigmaAlg_apply, sigmaRingHom_c, map_neg] using! hneg
  · rintro (rfl | rfl)
    · rfl
    · exact (restrictToFixed_comp_sigma phi).symm

/-- The integral-specialized involution is the actual rational involution
consumed by the checked period classifiers. -/
theorem rational_sigma_compat :
    sigmaAlg ℚ = StandardModularDeckInvolution.sigmaAlg := by
  apply AlgHom.ext
  intro x
  exact sigmaRingHom_rat x

/-- The same exact fibre theorem in the rational period classifier's notation. -/
theorem restrictToFixed_eq_iff_rational (phi psi : CoordinateRing ℚ →ₐ[ℚ] ℂ) :
    restrictToFixed phi = restrictToFixed psi ↔
      psi = phi ∨ psi = phi.comp StandardModularDeckInvolution.sigmaAlg := by
  rw [restrictToFixed_eq_iff, rational_sigma_compat]

end VasiuICM.StandardModularInvariantPointFibres

#print axioms VasiuICM.StandardModularInvariantPointFibres.point_ext_fixed_c
#print axioms VasiuICM.StandardModularInvariantPointFibres.restrictToFixed_eq_iff
#print axioms VasiuICM.StandardModularInvariantPointFibres.restrictToFixed_eq_iff_rational
