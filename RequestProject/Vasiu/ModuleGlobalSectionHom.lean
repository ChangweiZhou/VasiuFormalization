import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Original global sections as morphisms from the unit module sheaf

The equivalence evaluates the original sheaf morphism at 1 on the top open.
It is natural in the target module and additive. This is the section-level
comparison needed for the derived connecting map of the divisor sequence.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

/-- The compatible family given by literal restriction of a global section. -/
def globalSectionFamily (s : Γ(M, ⊤)) : SheafOfModules.sections M :=
  PresheafOfModules.sectionsMk
    (fun U => M.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s)
    (fun U V i => by
      change M.presheaf.map i
        (M.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) = _
      have hi : (homOfLE (show U.unop ≤ ⊤ from le_top)).op ≫ i =
          (homOfLE (show V.unop ≤ ⊤ from le_top)).op := Subsingleton.elim _ _
      rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp, hi])

/-- The terminal-open section represents the entire compatible family. -/
def globalSectionFamilyEquiv : Γ(M, ⊤) ≃ SheafOfModules.sections M where
  toFun := globalSectionFamily
  invFun s := s.val (op ⊤)
  left_inv s := by
    change M.presheaf.map (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op s = s
    have hi : (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op = 𝟙 (op ⊤) :=
      Subsingleton.elim _ _
    rw [hi, M.presheaf.map_id]
    rfl
  right_inv s := by
    apply PresheafOfModules.sections_ext
    intro U
    exact PresheafOfModules.sections_property s
      (homOfLE (show U.unop ≤ ⊤ from le_top)).op

/-- Actual global sections correspond to actual unit-sheaf morphisms. -/
def globalSectionHomEquiv : Γ(M, ⊤) ≃ ((SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M) :=
  globalSectionFamilyEquiv.trans (SheafOfModules.unitHomEquiv M).symm

@[simp] theorem globalSectionHomEquiv_symm_apply
    (f : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M) :
    globalSectionHomEquiv.symm f = Scheme.Modules.Hom.app f ⊤ (1 : Γ(X, ⊤)) := rfl

@[simp] theorem globalSectionHomEquiv_app_one (s : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app (globalSectionHomEquiv s) ⊤ (1 : Γ(X, ⊤)) = s :=
  globalSectionHomEquiv.symm_apply_apply s

/-- Naturality retains the original morphism on top-open sections. -/
theorem globalSectionHomEquiv_comp (s : Γ(M, ⊤)) (f : M ⟶ N) :
    globalSectionHomEquiv s ≫ f = globalSectionHomEquiv (Scheme.Modules.Hom.app f ⊤ s) := by
  apply globalSectionHomEquiv.symm.injective
  change Scheme.Modules.Hom.app f ⊤
      (Scheme.Modules.Hom.app (globalSectionHomEquiv s) ⊤ (1 : Γ(X, ⊤))) =
    Scheme.Modules.Hom.app
      (globalSectionHomEquiv (Scheme.Modules.Hom.app f ⊤ s)) ⊤ (1 : Γ(X, ⊤))
  rw [globalSectionHomEquiv_app_one, globalSectionHomEquiv_app_one]

/-- The section/morphism comparison respects the actual addition. -/
def globalSectionHomAddEquiv : Γ(M, ⊤) ≃+ ((SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M) where
  toEquiv := globalSectionHomEquiv
  map_add' s t := by
    apply globalSectionHomEquiv.symm.injective
    change Scheme.Modules.Hom.app (globalSectionHomEquiv (s + t)) ⊤ (1 : Γ(X, ⊤)) =
      Scheme.Modules.Hom.app (globalSectionHomEquiv s) ⊤ (1 : Γ(X, ⊤)) +
      Scheme.Modules.Hom.app (globalSectionHomEquiv t) ⊤ (1 : Γ(X, ⊤))
    rw [globalSectionHomEquiv_app_one, globalSectionHomEquiv_app_one,
      globalSectionHomEquiv_app_one]

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.globalSectionHomAddEquiv
#print axioms AlgebraicGeometry.Scheme.Modules.globalSectionHomEquiv_comp
