import RequestProject.Vasiu.ModulePairFrameDenominators
import RequestProject.Reuse.AnthropicAffineSectionBases

/-! # The produced local numerators agree after localization

The difference on the original overlap vanishes on the actual basic open of
the restricted function, because both numerators represent the same section.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

theorem pair_localized_overlap_eq_zero
    (T U V : X.Opens) (hUT : U ≤ T) (hVT : V ≤ T)
    (f : Γ(X, T)) (x : Γ(M, X.basicOpen f)) (n : ℕ)
    (a : Γ(M, U)) (b : Γ(M, V))
    (ha : M.presheaf.map
        (homOfLE (X.basicOpen_le (X.presheaf.map (homOfLE hUT).op f))).op a =
      (X.presheaf.map
        (homOfLE (X.basicOpen_le (X.presheaf.map (homOfLE hUT).op f))).op
        (X.presheaf.map (homOfLE hUT).op f)) ^ n •
        M.presheaf.map (homOfLE (sectionBasicOpen_restriction_le hUT f)).op x)
    (hb : M.presheaf.map
        (homOfLE (X.basicOpen_le (X.presheaf.map (homOfLE hVT).op f))).op b =
      (X.presheaf.map
        (homOfLE (X.basicOpen_le (X.presheaf.map (homOfLE hVT).op f))).op
        (X.presheaf.map (homOfLE hVT).op f)) ^ n •
        M.presheaf.map (homOfLE (sectionBasicOpen_restriction_le hVT f)).op x) :
    M.presheaf.map
      (homOfLE (X.basicOpen_le
        (X.presheaf.map (homOfLE (show U ⊓ V ≤ T from inf_le_left.trans hUT)).op f))).op
      (M.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op a -
        M.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op b) = 0 := by
  let I : X.Opens := U ⊓ V
  let fI : Γ(X, I) := X.presheaf.map (homOfLE (show U ⊓ V ≤ T from inf_le_left.trans hUT)).op f
  have hIU : X.basicOpen fI ≤ X.basicOpen (X.presheaf.map (homOfLE hUT).op f) := by
    dsimp only [fI, I]
    rw [X.basicOpen_res, X.basicOpen_res]
    exact inf_le_inf inf_le_left le_rfl
  have hIV : X.basicOpen fI ≤ X.basicOpen (X.presheaf.map (homOfLE hVT).op f) := by
    dsimp only [fI, I]
    rw [X.basicOpen_res, X.basicOpen_res]
    exact inf_le_inf inf_le_right le_rfl
  have ea := congrArg (M.presheaf.map (homOfLE hIU).op) ha
  have eb := congrArg (M.presheaf.map (homOfLE hIV).op) hb
  simp only [M.map_smul, map_pow, RGlue.res_res, RGlue.res_res'] at ea eb
  rw [map_sub]
  apply sub_eq_zero.mpr
  simp only [RGlue.res_res]
  exact ea.trans eb.symm

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.pair_localized_overlap_eq_zero
