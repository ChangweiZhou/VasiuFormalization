import RequestProject.Vasiu.ModuleLocalHomFrame

/-! # A genuine global frame trivializes the actual module sheaf

The trivialization is induced by the literal top-open section. Its action
on every open is multiplication by that section's actual restriction.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}

/-- Restricting a top-open section gives an actual compatible section family. -/
def sectionFamilyOfTop (s : Γ(M, ⊤)) : SheafOfModules.sections M :=
  PresheafOfModules.sectionsMk
    (fun U => M.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s)
    (fun U V i => by
      change M.presheaf.map i
        (M.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) = _
      have hi : (homOfLE (show U.unop ≤ ⊤ from le_top)).op ≫ i =
          (homOfLE (show V.unop ≤ ⊤ from le_top)).op := Subsingleton.elim _ _
      rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp, hi])

/-- The original unit map induced by the given global section. -/
def unitHomOfTopSection (s : Γ(M, ⊤)) :
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M :=
  (SheafOfModules.unitHomEquiv M).symm (sectionFamilyOfTop s)

theorem unitHomOfTopSection_app_one (s : Γ(M, ⊤)) (U : X.Opens) :
    Scheme.Modules.Hom.app (unitHomOfTopSection s) U (1 : Γ(X, U)) =
      M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s := by
  exact congrArg (fun z : SheafOfModules.sections M => z.val (op U))
    ((SheafOfModules.unitHomEquiv M).apply_symm_apply (sectionFamilyOfTop s))

/-- On all opens, the map is multiplication by the actual restricted section. -/
theorem unitHomOfTopSection_app (s : Γ(M, ⊤)) (U : X.Opens) (a : Γ(X, U)) :
    Scheme.Modules.Hom.app (unitHomOfTopSection s) U a =
      a • M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s := by
  have h := Scheme.Modules.Hom.app_smul (unitHomOfTopSection s) a (1 : Γ(X, U))
  simpa only [smul_eq_mul, mul_one, unitHomOfTopSection_app_one] using! h

/-- The actual unit map of a genuine frame is an isomorphism of sheaves. -/
theorem unitHomOfTopSection_isIso (s : Γ(M, ⊤)) (hs : IsFrameOn s ⊤) :
    IsIso (unitHomOfTopSection s) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have heq : (Scheme.Modules.Hom.app (unitHomOfTopSection s) U : Γ(X, U) → Γ(M, U)) =
      fun (a : Γ(X, U)) => HSMul.hSMul (α := Γ(X, U)) (β := Γ(M, U)) a
        (M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s) :=
    funext (unitHomOfTopSection_app s U)
  rw [heq]
  exact hs.bijective
    (show U ≤ ⊤ from le_top) (show U ≤ ⊤ from le_top)

/-- The trivialization retains the original unit map and frame. -/
def unitIsoOfGlobalFrame (s : Γ(M, ⊤)) (hs : IsFrameOn s ⊤) :
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) ≅ M := by
  letI := unitHomOfTopSection_isIso s hs
  exact asIso (unitHomOfTopSection s)

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.unitHomOfTopSection_app
#print axioms AlgebraicGeometry.Scheme.Modules.unitIsoOfGlobalFrame
