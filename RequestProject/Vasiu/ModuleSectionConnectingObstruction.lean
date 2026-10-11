import RequestProject.Vasiu.ModuleSectionConnectingMap

/-! # Vanishing of the genuine derived class characterizes original global lifts -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {S : ShortComplex X.Modules}

/-- Vanishing of the constructed Ext class is equivalent to an actual global lift. -/
theorem sectionConnectingObstruction_eq_zero_iff (hS : S.ShortExact) (z : Γ(S.X₃, ⊤)) :
    sectionConnectingObstruction hS z = 0 ↔
      ∃ w : Γ(S.X₂, ⊤), Scheme.Modules.Hom.app S.g ⊤ w = z := by
  constructor
  · intro hz
    obtain ⟨α, hα⟩ := Ext.covariant_sequence_exact₃ (C := X.Modules)
      (X := (SheafOfModules.unit X.ringCatSheaf : X.Modules)) hS
      (Ext.mk₀ (C := X.Modules) (globalSectionHomEquiv z)) (zero_add 1) hz
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective (C := X.Modules)
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) S.X₂).surjective α
    rw [Ext.mk₀_comp_mk₀] at hα
    have hf : f ≫ S.g = globalSectionHomEquiv z :=
      (Ext.mk₀_bijective (C := X.Modules) (SheafOfModules.unit X.ringCatSheaf : X.Modules) S.X₃).injective hα
    refine ⟨Scheme.Modules.Hom.app f ⊤ (1 : Γ(X, ⊤)), ?_⟩
    have he := congrArg (fun (g : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ S.X₃) =>
      Scheme.Modules.Hom.app g ⊤ (1 : Γ(X, ⊤))) hf
    change Scheme.Modules.Hom.app S.g ⊤
        (Scheme.Modules.Hom.app f ⊤ (1 : Γ(X, ⊤))) =
      Scheme.Modules.Hom.app (globalSectionHomEquiv z) ⊤ (1 : Γ(X, ⊤)) at he
    exact he.trans (globalSectionHomEquiv_app_one z)
  · rintro ⟨w, rfl⟩
    rw [sectionConnectingObstruction_apply, ← globalSectionHomEquiv_comp,
      ← Ext.mk₀_comp_mk₀_assoc, hS.comp_extClass, Ext.comp_zero]

end AlgebraicGeometry.Scheme.Modules

