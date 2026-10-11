import RequestProject.Vasiu.ModuleDerivedRestrictionSections
import RequestProject.Vasiu.DerivedExtClassExactFunctor
import RequestProject.Vasiu.ModuleSectionConnectingMap

/-! # The actual connecting obstruction commutes with open restriction

This identifies the transported derived class with the connecting class of
the actual restricted short exact sequence, on the literal restricted section.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- Naturality for the genuine derived connecting map and original section restriction. -/
theorem sectionConnectingObstruction_restrict {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) (s : Γ(S.X₃, ⊤)) :
    moduleDerivedRestriction j S.X₁ 1 (sectionConnectingObstruction hS s) =
      sectionConnectingObstruction (shortExact_restrict j hS)
        (S.X₃.presheaf.map (homOfLE (show j ''ᵁ ⊤ ≤ ⊤ from le_top)).op s) := by
  simp only [sectionConnectingObstruction_apply, moduleDerivedRestriction_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ShortComplex.ShortExact.extClass_mapExactFunctor]
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    globalSectionHomEquiv_restrict]
  rfl

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.sectionConnectingObstruction_restrict
