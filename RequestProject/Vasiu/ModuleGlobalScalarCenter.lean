import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Center.Linear

/-! # Original global functions act centrally on original module sheaves

A global function acts on each original open by its actual restriction.
This supplies the coefficient action needed for a linear derived obstruction.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Literal multiplication by the restriction of an original global function. -/
def globalScalarEnd (r : Γ(X, ⊤)) (M : X.Modules) : M ⟶ M where
  val :=
    { app U := ModuleCat.ofHom
        ((X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op r) •
          (LinearMap.id : Γ(M, U.unop) →ₗ[Γ(X, U.unop)] Γ(M, U.unop)))
      naturality := by
        intro U V i
        ext x
        change HSMul.hSMul (α := Γ(X, V.unop)) (β := Γ(M, V.unop))
            (X.presheaf.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op r)
            (M.presheaf.map i x) =
          M.presheaf.map i ((X.presheaf.map
            (homOfLE (show U.unop ≤ ⊤ from le_top)).op r) • x)
        rw [show M.presheaf.map i
            ((X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op r) • x) =
            HSMul.hSMul (α := Γ(X, V.unop)) (β := Γ(M, V.unop))
              (X.presheaf.map i
                (X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op r))
              (M.presheaf.map i x) from M.val.map_smul i _ x]
        have hi : (homOfLE (show U.unop ≤ ⊤ from le_top)).op ≫ i =
            (homOfLE (show V.unop ≤ ⊤ from le_top)).op := Subsingleton.elim _ _
        rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp, hi] }

@[simp] theorem globalScalarEnd_app (r : Γ(X, ⊤)) (M : X.Modules)
    (U : X.Opens) (x : Γ(M, U)) :
    Scheme.Modules.Hom.app (globalScalarEnd r M) U x =
      (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) • x := rfl

/-- The original multiplication maps commute with every original module morphism. -/
-- Mathlib Dec 2026: `End` is a structure now, so the centre element wraps the transformation.
def globalScalarCenter (r : Γ(X, ⊤)) : CatCenter X.Modules := .of
  { app M := globalScalarEnd r M
    naturality := by
      intro M N f
      apply Scheme.Modules.hom_ext
      intro U
      apply ConcreteCategory.hom_ext
      intro x
      change (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) •
          Scheme.Modules.Hom.app f U x =
        Scheme.Modules.Hom.app f U
          ((X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) • x)
      exact (Scheme.Modules.Hom.app_smul f _ x).symm }

/-- The actual global section ring maps to the centre of the module-sheaf category. -/
def globalScalarCenterRingHom : Γ(X, ⊤) →+* CatCenter X.Modules where
  toFun := globalScalarCenter
  map_one' := by
    apply CatCenter.ext
    intro M
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro x
    change (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op 1) • x = x
    rw [map_one, one_smul]
  map_mul' r s := by
    apply CatCenter.ext
    intro M
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro x
    change (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (r * s)) • x =
      (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) •
        ((X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s) • x)
    rw [map_mul, mul_smul]
  map_zero' := by
    apply CatCenter.ext
    intro M
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro x
    change (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op 0) • x = 0
    rw [map_zero, zero_smul]
  map_add' r s := by
    apply CatCenter.ext
    intro M
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro x
    change (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (r + s)) • x =
      (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) • x +
        (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s) • x
    rw [map_add, add_smul]

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.globalScalarCenterRingHom
