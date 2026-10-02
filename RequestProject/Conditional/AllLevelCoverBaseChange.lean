import RequestProject.Conditional.AllLevelCoverWithEP
import RequestProject.Conditional.ICMExtensionPropertyBaseChange

/-!
# All-level covers with the extension property under change of arithmetic base

Informal source references: `Va3_src/Va3_2003.tex`, 3.2.3.3 (extension of scalars
`O ↪ O₁`) and 3.2.3 2), 3); `GST_src/ST.tex`, §8.2.4 (`M_{O_(v₂)}`).

`ICMBaseChange.hasExtensionProperty_baseChange_of_restrict` moves the extension property of a
model along a cartesian change of arithmetic base `Spec O' ⟶ Spec O`.  This module moves the
corrected finite-level clause (`ICMGeometry.AllLevelCoverWithEP`): if `𝓜 → M` is an all-level
cover with the extension property over `O`, then `𝓜_{O'} → M_{O'}` is one over `O'`.  The
projection is pro-étale because `𝓜_{O'} = 𝓜 ×_M M_{O'}` (pasting of pullback squares) and
pro-étale covers are stable under base change; the extension property is the existing
base-change theorem applied to `𝓜`.

## Contents (no `sorry`, no new axioms)

* `AllLevelCoverWithEP.baseChange`, `hasAllLevelCoverWithEP_baseChange`.
-/

noncomputable section

namespace VasiuICM
namespace ICMGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ICMBaseChange

universe u

variable {O O' : Type u} [CommRing O] [CommRing O']
  {T : HealthyRegularTestClass O} {T' : HealthyRegularTestClass O'}

/-- **An all-level cover with the extension property, base changed along `Spec O' ⟶ Spec O`.**
The base square must be cartesian (`K' = O' ⊗_O K`) and the test class of `O'` must restrict
into that of `O`. -/
def AllLevelCoverWithEP.baseChange (Bm : ArithmeticBaseMap O O') (hB : IsCartesian Bm)
    (hrestrict : ∀ {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O'),
      T'.IsHealthyRegular fY → T.IsHealthyRegular (fY ≫ Bm.baseMap))
    {M : Scheme.{u}} {f : M ⟶ baseScheme O} (C : AllLevelCoverWithEP T f) :
    AllLevelCoverWithEP T' (baseChangeStruct Bm f) where
  carrier := baseChangeModel Bm (C.proj ≫ f)
  proj := pullback.map (C.proj ≫ f) Bm.baseMap f Bm.baseMap C.proj (𝟙 _) (𝟙 _)
    (by simp) (by simp)
  projPresentation := by
    refine C.projPresentation.of_isPullback (p := pullback.fst _ _)
      (g := pullback.fst f Bm.baseMap) ?_
    refine IsPullback.of_bot (v₂₁ := pullback.snd f Bm.baseMap) (v₂₂ := f)
      (h₃₁ := Bm.baseMap) ?_ (by simp) (IsPullback.of_hasPullback f Bm.baseMap)
    have h : pullback.map (C.proj ≫ f) Bm.baseMap f Bm.baseMap C.proj (𝟙 _) (𝟙 _)
        (by simp) (by simp) ≫ pullback.snd f Bm.baseMap = pullback.snd (C.proj ≫ f) Bm.baseMap := by
      simp
    rw [h]
    exact IsPullback.of_hasPullback (C.proj ≫ f) Bm.baseMap
  extensionProperty := by
    have h := hasExtensionProperty_baseChange_of_restrict Bm hB hrestrict C.extensionProperty
    have heq : pullback.map (C.proj ≫ f) Bm.baseMap f Bm.baseMap C.proj (𝟙 _) (𝟙 _)
        (by simp) (by simp) ≫ baseChangeStruct Bm f = baseChangeStruct Bm (C.proj ≫ f) := by
      simp [baseChangeStruct]
    rw [heq]
    exact h

/-- The corrected finite-level clause is stable under a cartesian change of arithmetic base. -/
theorem hasAllLevelCoverWithEP_baseChange (Bm : ArithmeticBaseMap O O') (hB : IsCartesian Bm)
    (hrestrict : ∀ {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O'),
      T'.IsHealthyRegular fY → T.IsHealthyRegular (fY ≫ Bm.baseMap))
    {M : Scheme.{u}} {f : M ⟶ baseScheme O} (h : HasAllLevelCoverWithEP T f) :
    HasAllLevelCoverWithEP T' (baseChangeStruct Bm f) := by
  obtain ⟨C⟩ := h
  exact ⟨C.baseChange Bm hB hrestrict⟩

end ICMGeometry
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.ICMGeometry.hasAllLevelCoverWithEP_baseChange

#print axioms VasiuICM.ICMGeometry.AllLevelCoverWithEP.baseChange
