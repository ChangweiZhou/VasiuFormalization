import RequestProject.Vasiu.WeierstrassCubicChartInverse
import RequestProject.Vasiu.WeierstrassCubicZRegularity
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Topology.Irreducible

/-! # Domain and generic point of the actual Weierstrass cubic
The coefficient-domain hypothesis is sufficient, including singular cubics.
No group law, discriminant unit, or desired geometric conclusion is an input.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- Dehomogenization is injective on each homogeneous piece of the actual quotient. -/
theorem dehomCubic_eq_zero_of_homogeneous {n : ℕ} {a : CoordinateRing W}
    (ha : a ∈ degree W n) (h : dehomCubic W a = 0) : a = 0 := by
  have ha' : a ∈ degree W (n • 1) := by simpa using! ha
  have hf : HomogeneousLocalization.Away.mk (degree W) (z_mem_degree W) n a ha' = 0 := by
    apply (zChartRingEquiv W).injective
    change chartToAffine W
      (HomogeneousLocalization.Away.mk (degree W) (z_mem_degree W) n a ha') =
        chartToAffine W 0
    rw [chartToAffine_mk, map_zero, h]
  have hv := congrArg (chartVal W) hf
  rw [chartVal_mk, map_zero] at hv
  have hz : inverseZ W * locCoord W 2 = 1 := by
    rw [mul_comm, locCoord_two_mul_inverseZ]
  apply cubic_z_localization_injective W
  rw [map_zero]
  calc
    algebraMap (CoordinateRing W) (ChartLocalization W) a =
        algebraMap (CoordinateRing W) (ChartLocalization W) a *
          (inverseZ W * locCoord W 2) ^ n := by rw [hz, one_pow, mul_one]
    _ = (algebraMap (CoordinateRing W) (ChartLocalization W) a *
          inverseZ W ^ n) * locCoord W 2 ^ n := by rw [mul_pow, mul_assoc]
    _ = 0 := by rw [hv, zero_mul]

section Domain

variable [IsDomain A]

/-- The actual homogeneous coordinate quotient is a domain over any domain. -/
theorem coordinateRing_isDomain : IsDomain (CoordinateRing W) := by
  letI : NoZeroDivisors (AffineCoordinateRing W) := by
    change NoZeroDivisors W.toAffine.CoordinateRing
    infer_instance
  letI : Nontrivial (CoordinateRing W) := (augmentation W).toRingHom.domain_nontrivial
  letI : (⊥ : Ideal (CoordinateRing W)).IsPrime := by
    refine (Ideal.IsHomogeneous.bot (degree W)).isPrime_of_homogeneous_mem_or_mem
      bot_ne_top ?_
    intro a b ha hb hab
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    simp only [Submodule.mem_bot] at hab ⊢
    have h : dehomCubic W a * dehomCubic W b = 0 := by
      rw [← map_mul, hab, map_zero]
    have hzero : dehomCubic W a = 0 ∨ dehomCubic W b = 0 :=
      eq_zero_or_eq_zero_of_mul_eq_zero (a := dehomCubic W a) (b := dehomCubic W b) h
    rcases hzero with ha0 | hb0
    · exact Or.inl (dehomCubic_eq_zero_of_homogeneous W hn ha0)
    · exact Or.inr (dehomCubic_eq_zero_of_homogeneous W hm hb0)
  exact IsDomain.of_bot_isPrime (CoordinateRing W)

/-- The homogeneous zero prime is relevant because the positive-degree Z coordinate is nonzero. -/
def genericPoint : projectiveScheme W := by
  letI := coordinateRing_isDomain W
  refine { asHomogeneousIdeal := ⊥, isPrime := ?_, not_irrelevant_le := ?_ }
  · change (⊥ : Ideal (CoordinateRing W)).IsPrime
    infer_instance
  · intro h
    have hz : z W ∈ (⊥ : HomogeneousIdeal (degree W)) :=
      h (HomogeneousIdeal.mem_irrelevant_of_mem (degree W)
        (by decide : 0 < (1 : ℕ)) (z_mem_degree W))
    change z W = 0 at hz
    exact (cubic_z_isRegular W).ne_zero hz

/-- Every point specializes from the actual relevant zero prime. -/
theorem closure_genericPoint :
    closure ({genericPoint W} : Set (projectiveScheme W)) = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro p
  apply (ProjectiveSpectrum.le_iff_mem_closure (degree W) (genericPoint W) p).mp
  change (⊥ : HomogeneousIdeal (degree W)) ≤ p.asHomogeneousIdeal
  exact bot_le

/-- The constructed projective cubic is irreducible over any domain coefficient ring. -/
theorem projectiveScheme_irreducible : IrreducibleSpace (projectiveScheme W) := by
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set (projectiveScheme W))
  rw [← closure_genericPoint W]
  exact isIrreducible_singleton.closure

end Domain
end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.dehomCubic_eq_zero_of_homogeneous
#print axioms VasiuICM.WeierstrassCubic.coordinateRing_isDomain
#print axioms VasiuICM.WeierstrassCubic.genericPoint
#print axioms VasiuICM.WeierstrassCubic.closure_genericPoint
#print axioms VasiuICM.WeierstrassCubic.projectiveScheme_irreducible
