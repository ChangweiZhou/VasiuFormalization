import RequestProject.Vasiu.ModuleLocalHom

/-! # Canonical Hom-sheaf sections induced by actual module morphisms

Restricting an actual module morphism to every subopen gives compatible
sections of the canonical Hom sheaf. The unit-section equivalence then
produces an actual morphism from the structure sheaf to that Hom sheaf.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

/-- The actual local map induced by a global module morphism. -/
def localHomSectionOfHom (φ : M ⟶ N) (U : X.Opens) : Γ(localHom M N, U) :=
  ⟨Functor.whiskerLeft (Over.forget U).op φ.mapPresheaf,
    fun V r s => Scheme.Modules.Hom.app_smul φ r s⟩

@[simp]
theorem localHomSectionOfHom_app (φ : M ⟶ N) (U : X.Opens)
    (V : Over U) (s : Γ(M, V.left)) :
    (show LocalLinearHom M N U from localHomSectionOfHom φ U).app V s =
      Scheme.Modules.Hom.app φ V.left s := rfl

/-- The induced local maps restrict to the local map on the smaller open. -/
theorem localHomSectionOfHom_restrict (φ : M ⟶ N)
    {U V : X.Opens} (i : V ⟶ U) :
    (localHom M N).presheaf.map i.op (localHomSectionOfHom φ U) =
      localHomSectionOfHom φ V := by
  apply LocalLinearHom.ext'
  intro W s
  rfl

/-- The compatible family induced by a module morphism. -/
def localHomSectionsOfHom (φ : M ⟶ N) :
    SheafOfModules.sections (localHom M N) :=
  PresheafOfModules.sectionsMk (fun U => localHomSectionOfHom φ U.unop)
    (fun U V i => by
      change (localHom M N).presheaf.map i (localHomSectionOfHom φ U.unop) =
        localHomSectionOfHom φ V.unop
      exact localHomSectionOfHom_restrict φ i.unop)

/-- The actual structure-sheaf morphism corresponding to the given map. -/
def unitToLocalHom (φ : M ⟶ N) :
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ localHom M N :=
  (SheafOfModules.unitHomEquiv (localHom M N)).symm (localHomSectionsOfHom φ)

/-- On each open the unit maps to the original restricted module morphism. -/
@[simp]
theorem unitToLocalHom_app_one (φ : M ⟶ N) (U : X.Opens) :
    Scheme.Modules.Hom.app (unitToLocalHom φ) U (1 : Γ(X, U)) =
      localHomSectionOfHom φ U := by
  exact congrArg (fun s : SheafOfModules.sections (localHom M N) => s.val (op U))
    ((SheafOfModules.unitHomEquiv (localHom M N)).apply_symm_apply
      (localHomSectionsOfHom φ))

/-- Evaluating the image of one recovers the actual original morphism. -/
@[simp]
theorem unitToLocalHom_app_one_eval (φ : M ⟶ N) (U : X.Opens) (s : Γ(M, U)) :
    localHomEval (Scheme.Modules.Hom.app (unitToLocalHom φ) U (1 : Γ(X, U))) s =
      Scheme.Modules.Hom.app φ U s := by
  rw [unitToLocalHom_app_one]
  rfl

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.unitToLocalHom
#print axioms AlgebraicGeometry.Scheme.Modules.unitToLocalHom_app_one_eval
