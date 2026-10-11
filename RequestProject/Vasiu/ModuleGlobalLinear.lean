import RequestProject.Vasiu.ModuleGlobalScalarCenter
import RequestProject.Vasiu.ModuleGlobalSectionHom

/-! # Linearity over original global functions

The module-sheaf category is linear through the actual central multiplication
maps. The original global-section representation respects that same action.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

instance globalSectionLinear : Linear Γ(X, ⊤) X.Modules :=
  Linear.ofRingMorphism (globalScalarCenterRingHom (X := X))

/-- The categorical scalar action is literal restricted scalar multiplication. -/
theorem globalSectionLinear_smul_app {M N : X.Modules}
    (r : Γ(X, ⊤)) (f : M ⟶ N) (U : X.Opens) (x : Γ(M, U)) :
    Scheme.Modules.Hom.app (r • f) U x =
      (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) •
        Scheme.Modules.Hom.app f U x := by
  change Scheme.Modules.Hom.app f U
      ((X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) • x) = _
  exact Scheme.Modules.Hom.app_smul f _ x

@[simp] theorem globalSectionLinear_smul_app_top {M N : X.Modules}
    (r : Γ(X, ⊤)) (f : M ⟶ N) (x : Γ(M, ⊤)) :
    Scheme.Modules.Hom.app (r • f) ⊤ x = r • Scheme.Modules.Hom.app f ⊤ x := by
  rw [globalSectionLinear_smul_app]
  have hi : (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op = 𝟙 (op ⊤) :=
    Subsingleton.elim _ _
  rw [hi, X.presheaf.map_id]
  rfl

variable {M : X.Modules}

local instance : Module Γ(X, ⊤)
    ((SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M) :=
  (globalSectionLinear (X := X)).homModule _ _

/-- The original section-to-morphism comparison is linear over original global functions. -/
def globalSectionHomLinearEquiv :
    Γ(M, ⊤) ≃ₗ[Γ(X, ⊤)] ((SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M) where
  toAddEquiv := globalSectionHomAddEquiv
  map_smul' r s := by
    apply globalSectionHomEquiv.symm.injective
    change Scheme.Modules.Hom.app (globalSectionHomEquiv (r • s)) ⊤ (1 : Γ(X, ⊤)) =
      Scheme.Modules.Hom.app (r • globalSectionHomEquiv s) ⊤ (1 : Γ(X, ⊤))
    rw [globalSectionHomEquiv_app_one, globalSectionLinear_smul_app_top,
      globalSectionHomEquiv_app_one]

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.globalSectionLinear_smul_app
#print axioms AlgebraicGeometry.Scheme.Modules.globalSectionHomLinearEquiv
