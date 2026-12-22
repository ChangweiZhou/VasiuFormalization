import RequestProject.Vasiu.StandardModularUniversalYChart
import Mathlib.Tactic.FinCases

/-! # The actual Y- and Z-charts cover the projective cubic

The coordinate variables generate the homogeneous quotient. At a homogeneous
prime containing Y and Z, the cubic relation forces X cubed, and hence X,
into the prime. Such a prime is excluded from Proj.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open MvPolynomial AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem adjoin_coordinates :
    Algebra.adjoin (degree W 0) (Set.range (coord W)) = ⊤ := by
  apply eq_top_iff.mpr
  intro a ha
  clear ha
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective a
  change quotientMap W p = a at hp
  subst a
  induction p using MvPolynomial.induction_on with
  | C a =>
      change algebraMap (degree W 0) (CoordinateRing W) (degreeZeroEquiv W a) ∈ _
      exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => simpa only [map_add] using! add_mem hp hq
  | mul_X p i hp =>
      simpa only [map_mul] using!
        mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

theorem iSup_coordinate_basicOpen :
    (⨆ i : Fin 3, Proj.basicOpen (degree W) (coord W i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (degree W) (coord W)
    (fun i => ⟨1, coord_mem_degree W i⟩) (adjoin_coordinates W)

private theorem x_mem_of_y_z_mem (p : projectiveScheme W)
    (hy : coord W 1 ∈ p.asHomogeneousIdeal)
    (hz : coord W 2 ∈ p.asHomogeneousIdeal) :
    coord W 0 ∈ p.asHomogeneousIdeal := by
  apply p.isPrime.mem_of_pow_mem 3
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hyq : Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal
      (quotientMap W (X (1 : Fin 3))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have hzq : Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal
      (quotientMap W (X (2 : Fin 3))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have hf : quotientMap W W.toProjective.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h := congrArg (Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal) hf
  simp only [WeierstrassCurve.Projective.polynomial, map_add, map_sub, map_mul,
    map_pow, map_zero, hyq, hzq, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero,
    zero_sub, neg_eq_zero] at h
  simpa only [map_pow, coord] using! h

/-- The actual Y- and Z-open subsets cover the whole constructed cubic. -/
theorem y_z_basicOpen_cover :
    Proj.basicOpen (degree W) (WeierstrassCubicYChart.y W) ⊔
      Proj.basicOpen (degree W) (z W) = ⊤ := by
  apply top_le_iff.mp
  intro p _
  change coord W 1 ∉ p.asHomogeneousIdeal ∨ coord W 2 ∉ p.asHomogeneousIdeal
  by_contra h
  push_neg at h
  have hx := x_mem_of_y_z_mem W p h.1 h.2
  have hp : p ∈ (⨆ i : Fin 3, Proj.basicOpen (degree W) (coord W i)) := by
    rw [iSup_coordinate_basicOpen]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
  fin_cases i
  · exact hi hx
  · exact hi h.1
  · exact hi h.2

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.y_z_basicOpen_cover
