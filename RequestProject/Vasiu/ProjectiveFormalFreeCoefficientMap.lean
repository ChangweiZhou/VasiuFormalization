import RequestProject.Vasiu.OrderedLaurentWeightDifferentialLinear
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Actual coefficient-ring maps on the SAME partial Laurent chart rings,
weight pieces and ordered differential. This is not a tensor/quotient or
formal-completion comparison. -/
noncomputable section
universe u v
open scoped BigOperators
namespace VasiuICM
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A]
variable {N : ℕ} (φ : R →+* A)

def partialLaurentCoefficientRingMap (J : Finset (Fin N)) :
    PartialLaurentRing N J R →+* PartialLaurentRing N J A :=
  AddMonoidAlgebra.mapRingHom (M := partialLaurentExponent N J) φ

@[simp] theorem partialLaurentCoefficientRingMap_apply
    (J : Finset (Fin N)) (p : PartialLaurentRing N J R)
    (e : partialLaurentExponent N J) :
    -- Mathlib v4.34: Laurent rings are a structure; read coefficients through `.coeff`.
    (partialLaurentCoefficientRingMap φ J p).coeff e = φ (p.coeff e) :=
  AddMonoidAlgebra.coeff_mapRingHom φ p e

theorem partialLaurentCoefficientRingMap_restriction {J K : Finset (Fin N)}
    (hJK : J ⊆ K) (p : PartialLaurentRing N J R) :
    partialLaurentCoefficientRingMap φ K (partialLaurentCoordinateRestriction R hJK p) =
      partialLaurentCoordinateRestriction A hJK (partialLaurentCoefficientRingMap φ J p) := by
  exact congrArg (fun h : PartialLaurentRing N J R →+* PartialLaurentRing N K A => h p)
    (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom φ
      (partialLaurentExponentInclusion hJK))

theorem partialLaurentCoefficientRingMap_weight (J : Finset (Fin N)) (n : ℤ)
    (p : PartialLaurentRing N J R) (hp : p ∈ partialLaurentWeightComponent N J R n) :
    partialLaurentCoefficientRingMap φ J p ∈ partialLaurentWeightComponent N J A n := by
  intro e he
  apply hp e
  apply Finsupp.mem_support_iff.mpr
  intro hz
  have hn := Finsupp.mem_support_iff.mp he
  apply hn
  rw [partialLaurentCoefficientRingMap_apply,hz,map_zero]

def orderedLaurentWeightCoefficientMap (m : ℕ) (n : ℤ) :
    OrderedLaurentWeightTerm R N m n →+ OrderedLaurentWeightTerm A N m n where
  toFun s S := ⟨partialLaurentCoefficientRingMap φ (orderedLaurentCoordinateSet S) (s S).val,
    partialLaurentCoefficientRingMap_weight φ _ n _ (s S).property⟩
  map_zero' := by funext S; apply Subtype.ext; exact map_zero _
  map_add' s t := by funext S; apply Subtype.ext; exact map_add _ _ _

theorem orderedLaurentWeightCoefficientMap_differential (m : ℕ) (n : ℤ)
    (s : OrderedLaurentWeightTerm R N m n) :
    orderedLaurentWeightCoefficientMap φ (m+1) n
      (orderedLaurentWeightDifferential R N m n s) =
      orderedLaurentWeightDifferential A N m n (orderedLaurentWeightCoefficientMap φ m n s) := by
  funext S
  apply Subtype.ext
  change partialLaurentCoefficientRingMap φ (orderedLaurentCoordinateSet S)
    (∑ j : Fin (m+1), (-1 : ℤ)^j.val •
      partialLaurentCoordinateRestriction R (orderedLaurentCoordinateSet_face_subset S j)
        ((s (orderedLaurentFace S j)).val)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_zsmul,partialLaurentCoefficientRingMap_restriction]
  rfl

end VasiuICM
#print axioms VasiuICM.partialLaurentCoefficientRingMap_restriction
#print axioms VasiuICM.orderedLaurentWeightCoefficientMap_differential
