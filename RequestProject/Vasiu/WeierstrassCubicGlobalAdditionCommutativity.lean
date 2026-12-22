import RequestProject.Vasiu.WeierstrassCubicGlobalAddition
import RequestProject.Vasiu.WeierstrassCubicAtLeastOneAffineSymmetry
import RequestProject.Vasiu.WeierstrassCubicBothInfinityCommutativity

/-! # Commutativity of the constructed global projective addition

The one-affine domain is stable under the actual input swap. On the remaining
domain, pull back the actual global cover along its swapped inclusion. The
two resulting comparisons use the proved overlap agreement and the actual
both-infinite line uniqueness, respectively.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]

@[reassoc] theorem projectivePairSwap_addition :
    projectivePairSwap W ≫ projectiveAddition W = projectiveAddition W := by
  apply projectiveAddition_unique
  · rw [← Category.assoc, ← atLeastOneAffineSwap_inclusion, Category.assoc,
      projectiveAddition_oneAffine, atLeastOneAffineSwap_sum]
  · let C := globalAdditionOpenCover W
    let e := bothInfinityOpenInclusion W ≫ projectivePairSwap W
    apply Scheme.Cover.hom_ext (C.pullback₁ e)
    intro b
    change Bool at b
    cases b
    · let v := (C.pullback₁ e).f false
      let k := C.pullbackHom e false
      have hk : k ≫ atLeastOneAffineAdditionInclusion W = v ≫ e :=
        C.pullbackHom_map e false
      have hi : (k ≫ atLeastOneAffineSwap W) ≫ atLeastOneAffineAdditionInclusion W =
          v ≫ bothInfinityOpenInclusion W := by
        calc
          _ = (k ≫ atLeastOneAffineAdditionInclusion W) ≫ projectivePairSwap W := by
            rw [Category.assoc, atLeastOneAffineSwap_inclusion, Category.assoc]
          _ = (v ≫ e) ≫ projectivePairSwap W := by rw [hk]
          _ = v ≫ bothInfinityOpenInclusion W := by
            simp only [e, Category.assoc, projectivePairSwap_involutive, Category.comp_id]
      have hc := oneAffine_bothInfinity_agreement W (k ≫ atLeastOneAffineSwap W) v hi
      change v ≫ (bothInfinityOpenInclusion W ≫ (projectivePairSwap W ≫ projectiveAddition W)) =
        v ≫ bothInfinitySum W
      calc
        _ = (v ≫ e) ≫ projectiveAddition W := by simp only [e, Category.assoc]
        _ = (k ≫ atLeastOneAffineAdditionInclusion W) ≫ projectiveAddition W := by rw [hk]
        _ = k ≫ atLeastOneAffineAdditionSum W := by rw [Category.assoc, projectiveAddition_oneAffine]
        _ = (k ≫ atLeastOneAffineSwap W) ≫ atLeastOneAffineAdditionSum W := by
          rw [Category.assoc, atLeastOneAffineSwap_sum]
        _ = v ≫ bothInfinitySum W := hc
    · let v := (C.pullback₁ e).f true
      let k := C.pullbackHom e true
      have hk : k ≫ bothInfinityOpenInclusion W = v ≫ e := C.pullbackHom_map e true
      have hc := bothInfinity_scheme_compare_swap W v k (by
        simpa only [e, Category.assoc] using! hk.symm)
      change v ≫ (bothInfinityOpenInclusion W ≫ (projectivePairSwap W ≫ projectiveAddition W)) =
        v ≫ bothInfinitySum W
      calc
        _ = (v ≫ e) ≫ projectiveAddition W := by simp only [e, Category.assoc]
        _ = (k ≫ bothInfinityOpenInclusion W) ≫ projectiveAddition W := by rw [hk]
        _ = k ≫ bothInfinitySum W := by rw [Category.assoc, projectiveAddition_bothInfinity]
        _ = v ≫ bothInfinitySum W := hc.symm

end VasiuICM.WeierstrassCubic
