import RequestProject.Vasiu.ProjectivePivotLaurentDenominator
import RequestProject.Vasiu.PartialLaurentHomogeneousAugmentationRange

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]

/-- Actual degree-zero augmentation image equals the actual overlap ideal,
using a pivot already belonging to the nonempty coordinate intersection. -/
theorem projectiveIdealLaurentOverlap_mem_iff_fullIdeal
    (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
    {κ : Type v} [Fintype κ] (d : κ → ℕ) (F : κ → MvPolynomial (Fin N) R)
    (hF : ∀ a, (F a).IsHomogeneous (d a)) (i : Fin N) (hi : i ∈ J)
    (hgen : Ideal.span (Set.range (fun a => finitePolynomialChartElement N R (d a) (F a) (hF a) i)) =
      finitePolynomialProjectiveIdealChart N R I i)
    (y : partialLaurentWeightComponent N J R 0) :
    y ∈ projectiveIdealLaurentOverlap N J R I ⟨i,hi⟩ ↔
      (y : PartialLaurentRing N J R) ∈ Ideal.span
        (Set.range (fun a => partialLaurentPolynomialMap N J R (F a))) := by
  classical
  let H : κ → partialLaurentWeightComponent N J R 0 := fun a =>
    projectivePivotToLaurent N J R i hi (finitePolynomialChartElement N R (d a) (F a) (hF a) i)
  let Q : Ideal (PartialLaurentRing N J R) :=
    Ideal.span (Set.range (fun a => partialLaurentPolynomialMap N J R (F a)))
  let ι : partialLaurentWeightComponent N J R 0 →+* PartialLaurentRing N J R :=
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hspan : Ideal.span (Set.range H) = projectiveIdealLaurentOverlap N J R I ⟨i,hi⟩ :=
    projectiveIdealLaurentOverlap_pivot_generators N J R I d F hF i hi hgen
  have hp (a : κ) :
      (partialLaurentPolynomialMap N J R (MvPolynomial.X i))^(d a) *
        (H a : PartialLaurentRing N J R) = partialLaurentPolynomialMap N J R (F a) :=
    projectivePivotToLaurent_denominator N J R i hi (d a) (F a) (hF a)
  constructor
  · intro hy
    have hle : Ideal.span (Set.range H) ≤ Q.comap ι := by
      apply Ideal.span_le.mpr
      rintro _ ⟨a,rfl⟩
      change (H a : PartialLaurentRing N J R) ∈ Q
      apply (Ideal.unit_mul_mem_iff_mem Q
        ((partialLaurentPolynomialMap_pivot_isUnit N J R i hi).pow (d a))).mp
      rw [hp a]
      exact Ideal.subset_span ⟨a,rfl⟩
    exact hle (hspan.symm ▸ hy)
  · intro hy
    have hFi (a : κ) : F a ∈ polynomialIntegralPiece (Fin N) R (d a : ℤ) := hF a
    have hy' : y ∈ LinearMap.range (partialLaurentAugmentationDegreeMap N J R
        (fun a => (d a : ℤ)) F hFi 0) :=
      (partialLaurentAugmentationDegreeMap_mem_range_iff N J R
        (fun a => (d a : ℤ)) F hFi 0 y).mpr hy
    obtain ⟨x,hx⟩ := hy'
    have hc (a : κ) : x.val a *
        (partialLaurentPolynomialMap N J R (MvPolynomial.X i))^(d a) ∈
        partialLaurentWeightComponent N J R 0 := by
      have hpw := partialLaurentPolynomialMap_homogeneous N J R (d a)
        ((MvPolynomial.X i : MvPolynomial (Fin N) R)^(d a))
        (MvPolynomial.isHomogeneous_X_pow i (d a))
      rw [map_pow] at hpw
      have hm := SetLike.GradedMul.mul_mem (x.property a) hpw
      simpa only [sub_add_cancel] using! hm
    let c : κ → partialLaurentWeightComponent N J R 0 := fun a => ⟨_,hc a⟩
    have hs : ∑ a, c a * H a = y := by
      apply Subtype.ext
      change ι (∑ a, c a * H a) = ι y
      simp only [map_sum,map_mul]
      change (∑ a, (x.val a * (partialLaurentPolynomialMap N J R (MvPolynomial.X i))^(d a)) *
        (H a : PartialLaurentRing N J R)) = (y : PartialLaurentRing N J R)
      calc
        _ = ∑ a, x.val a * partialLaurentPolynomialMap N J R (F a) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [mul_assoc,hp a]
        _ = _ := congrArg (fun z : partialLaurentWeightComponent N J R 0 =>
          (z : PartialLaurentRing N J R)) hx
    rw [← hs,← hspan]
    apply Ideal.sum_mem
    intro a ha
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a,rfl⟩)

/-- The actual R-linear fixed-weight augmentation presents precisely the
original ideal on the overlap, not a radical or a surrogate ideal. -/
theorem projectiveIdealLaurentOverlap_mem_iff_augmentation_range
    (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
    {κ : Type v} [Fintype κ] (d : κ → ℕ) (F : κ → MvPolynomial (Fin N) R)
    (hF : ∀ a, (F a).IsHomogeneous (d a)) (i : Fin N) (hi : i ∈ J)
    (hgen : Ideal.span (Set.range (fun a => finitePolynomialChartElement N R (d a) (F a) (hF a) i)) =
      finitePolynomialProjectiveIdealChart N R I i)
    (y : partialLaurentWeightComponent N J R 0) :
    y ∈ projectiveIdealLaurentOverlap N J R I ⟨i,hi⟩ ↔
      y ∈ LinearMap.range (partialLaurentAugmentationDegreeMap N J R
        (fun a => (d a : ℤ)) F (fun a => hF a) 0) := by
  exact (projectiveIdealLaurentOverlap_mem_iff_fullIdeal N J R I d F hF i hi hgen y).trans
    (partialLaurentAugmentationDegreeMap_mem_range_iff N J R
      (fun a => (d a : ℤ)) F (fun a => hF a) 0 y).symm

end VasiuICM
#print axioms VasiuICM.projectiveIdealLaurentOverlap_mem_iff_fullIdeal
#print axioms VasiuICM.projectiveIdealLaurentOverlap_mem_iff_augmentation_range
