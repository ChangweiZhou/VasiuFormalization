import RequestProject.Vasiu.WeierstrassCubicTriplingZeroQuotient
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Tactic.ComputeDegree

/-! # Freeness of the actual affine three-division algebra

The actual affine coordinate quotient is identified with a tower obtained by
adjoining first a root of a monic quartic, then a root of the monic Weierstrass
quadratic. This works over arbitrary commutative bases with 3 invertible.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

open Polynomial Module
open scoped Polynomial

universe u
variable {A : Type u} [CommRing A] (a1 a3 : A) (h3 : IsUnit (3 : A))

/-- The normalized three-division polynomial. -/
def threeDivisionMonic : A[X] :=
  X ^ 4 + C ((↑(h3.unit⁻¹) : A) * a1 ^ 2) * X ^ 3 +
    C (a1 * a3) * X ^ 2 + C (a3 ^ 2) * X

theorem threeDivisionMonic_natDegree_le :
    (threeDivisionMonic a1 a3 h3).natDegree ≤ 4 := by
  unfold threeDivisionMonic
  compute_degree

@[simp] theorem threeDivisionMonic_coeff_four :
    (threeDivisionMonic a1 a3 h3).coeff 4 = 1 := by
  unfold threeDivisionMonic
  compute_degree!

theorem threeDivisionMonic_monic : (threeDivisionMonic a1 a3 h3).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one 4
    (threeDivisionMonic_natDegree_le a1 a3 h3) (threeDivisionMonic_coeff_four a1 a3 h3)

theorem threeDivisionMonic_natDegree [Nontrivial A] :
    (threeDivisionMonic a1 a3 h3).natDegree = 4 :=
  natDegree_eq_of_le_of_coeff_ne_zero (threeDivisionMonic_natDegree_le a1 a3 h3)
    (by rw [threeDivisionMonic_coeff_four]; exact one_ne_zero)

theorem three_mul_threeDivisionMonic :
    (3 : A[X]) * threeDivisionMonic a1 a3 h3 =
      TripleFormula.psi3 (C a1) (C a3) X := by
  have hu : (3 : A) * (↑(h3.unit⁻¹) : A) = 1 := by
    exact h3.mul_val_inv
  have hc := congrArg (C : A →+* A[X]) hu
  simp only [map_mul, map_ofNat, map_one] at hc
  unfold threeDivisionMonic TripleFormula.psi3
  simp only [map_mul, map_pow]
  linear_combination C a1 ^ 2 * X ^ 3 * hc

/-- The quartic coordinate algebra, before adjoining the y-coordinate. -/
abbrev ThreeDivisionXRing := AdjoinRoot (threeDivisionMonic a1 a3 h3)

/-- The actual Weierstrass quadratic after quotienting its coefficient ring. -/
def threeDivisionYPolynomial : (ThreeDivisionXRing a1 a3 h3)[X] :=
  (curve a1 a3).toAffine.polynomial.map
    (Ideal.Quotient.mk (Ideal.span {threeDivisionMonic a1 a3 h3}))

theorem threeDivisionYPolynomial_monic :
    (threeDivisionYPolynomial a1 a3 h3).Monic :=
  (curve a1 a3).toAffine.monic_polynomial.map _

abbrev ThreeDivisionTowerRing := AdjoinRoot (threeDivisionYPolynomial a1 a3 h3)

theorem threeDivisionMonic_image_ideal :
    (Ideal.span {threeDivisionMonic a1 a3 h3}).map
        (AdjoinRoot.of (curve a1 a3).toAffine.polynomial) =
      affineDivisionIdeal a1 a3 := by
  let f : A[X] →+* AffineCoordinateRing (curve a1 a3) :=
    AdjoinRoot.of (curve a1 a3).toAffine.polynomial
  have hp : f (TripleFormula.psi3 (C a1) (C a3) X) = affineTriplingPsi a1 a3 := by
    simp only [TripleFormula.psi3, map_add, map_mul, map_pow, map_ofNat]
    rfl
  have hm : (3 : AffineCoordinateRing (curve a1 a3)) *
      f (threeDivisionMonic a1 a3 h3) = affineTriplingPsi a1 a3 := by
    rw [← hp, ← map_ofNat f 3, ← map_mul, three_mul_threeDivisionMonic]
  rw [Ideal.map_span, Set.image_singleton, affineDivisionIdeal, ← hm]
  exact (Ideal.span_singleton_mul_left_unit
    (by simpa only [map_ofNat] using! h3.map (algebraMap A (AffineCoordinateRing (curve a1 a3)))) _).symm

/-- The actual quotient is the monic quartic/quadratic tower, over A. -/
def affineDivisionTowerEquiv :
    AffineDivisionRing a1 a3 ≃ₐ[A] ThreeDivisionTowerRing a1 a3 h3 :=
  (Ideal.quotientEquivAlgOfEq A (threeDivisionMonic_image_ideal a1 a3 h3).symm).trans
    ((AdjoinRoot.quotEquivQuotMap (curve a1 a3).toAffine.polynomial
      (Ideal.span {threeDivisionMonic a1 a3 h3})).restrictScalars A)

/-- A finite basis of the genuine division algebra, constructed from the two power bases. -/
def affineDivisionBasis :
    Basis (Fin (threeDivisionMonic a1 a3 h3).natDegree ×
      Fin (threeDivisionYPolynomial a1 a3 h3).natDegree) A (AffineDivisionRing a1 a3) :=
  ((AdjoinRoot.powerBasis' (threeDivisionMonic_monic a1 a3 h3)).basis.smulTower
    (AdjoinRoot.powerBasis' (threeDivisionYPolynomial_monic a1 a3 h3)).basis).map
      (affineDivisionTowerEquiv a1 a3 h3).symm.toLinearEquiv

include h3 in
theorem affineDivisionRing_free : Module.Free A (AffineDivisionRing a1 a3) :=
  Module.Free.of_basis (affineDivisionBasis a1 a3 h3)

include h3 in
theorem affineDivisionRing_finite : Module.Finite A (AffineDivisionRing a1 a3) :=
  Module.Finite.of_basis (affineDivisionBasis a1 a3 h3)

include h3 in
theorem affineDivisionRing_flat : Module.Flat A (AffineDivisionRing a1 a3) := by
  letI := affineDivisionRing_free a1 a3 h3
  infer_instance

theorem threeDivisionXRing_nontrivial [Nontrivial A] :
    Nontrivial (ThreeDivisionXRing a1 a3 h3) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  simpa only [map_one] using!
    (AdjoinRoot.mk_ne_zero_of_natDegree_lt (threeDivisionMonic_monic a1 a3 h3)
      (one_ne_zero : (1 : A[X]) ≠ 0)
      (by rw [natDegree_one, threeDivisionMonic_natDegree]; decide))

theorem threeDivisionYPolynomial_natDegree [Nontrivial A] :
    (threeDivisionYPolynomial a1 a3 h3).natDegree = 2 := by
  letI := threeDivisionXRing_nontrivial a1 a3 h3
  rw [threeDivisionYPolynomial,
    (curve a1 a3).toAffine.monic_polynomial.natDegree_map,
    WeierstrassCurve.Affine.natDegree_polynomial]

/-- Eight basis elements, including for the zero base ring. -/
def affineDivisionBasisEight : Basis (Fin 4 × Fin 2) A (AffineDivisionRing a1 a3) := by
  classical
  exact if h : Nontrivial A then
    letI := h
    (affineDivisionBasis a1 a3 h3).reindex
      (Equiv.prodCongr (finCongr (threeDivisionMonic_natDegree a1 a3 h3))
        (finCongr (threeDivisionYPolynomial_natDegree a1 a3 h3)))
  else
    letI := not_nontrivial_iff_subsingleton.mp h
    letI := Algebra.subsingleton A (AffineDivisionRing a1 a3)
    Basis.ofEquivFun
      (show (AffineDivisionRing a1 a3) ≃ₗ[A] ((Fin 4 × Fin 2) → A) from
        LinearEquiv.ofSubsingleton (R := A) (AffineDivisionRing a1 a3)
          ((Fin 4 × Fin 2) → A))

include h3 in
set_option synthInstance.maxHeartbeats 100000 in
theorem affineDivisionRing_finrank [Nontrivial A] :
    Module.finrank A (AffineDivisionRing a1 a3) = 8 := by
  rw [Module.finrank_eq_card_basis (affineDivisionBasisEight a1 a3 h3)]
  norm_num

abbrev ThreeDivisionTotalRing := A × AffineDivisionRing a1 a3

/-- The origin contributes one basis element and the affine part contributes eight. -/
def threeDivisionTotalBasis :
    Basis (Unit ⊕ (Fin 4 × Fin 2)) A (ThreeDivisionTotalRing a1 a3) :=
  (Basis.singleton Unit A).prod (affineDivisionBasisEight a1 a3 h3)

include h3 in
theorem threeDivisionTotalRing_free : Module.Free A (ThreeDivisionTotalRing a1 a3) :=
  Module.Free.of_basis (threeDivisionTotalBasis a1 a3 h3)

include h3 in
theorem threeDivisionTotalRing_finite : Module.Finite A (ThreeDivisionTotalRing a1 a3) :=
  Module.Finite.of_basis (threeDivisionTotalBasis a1 a3 h3)

include h3 in
theorem threeDivisionTotalRing_flat : Module.Flat A (ThreeDivisionTotalRing a1 a3) := by
  letI := threeDivisionTotalRing_free a1 a3 h3
  infer_instance

include h3 in
set_option synthInstance.maxHeartbeats 100000 in
theorem threeDivisionTotalRing_finrank [Nontrivial A] :
    Module.finrank A (ThreeDivisionTotalRing a1 a3) = 9 := by
  rw [Module.finrank_eq_card_basis (threeDivisionTotalBasis a1 a3 h3)]
  norm_num

end VasiuICM.WeierstrassCubic.Tripling
