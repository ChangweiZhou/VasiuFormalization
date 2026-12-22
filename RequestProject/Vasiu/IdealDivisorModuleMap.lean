import RequestProject.Vasiu.ModuleLocalHomFromMorphism
import RequestProject.Vasiu.ModuleDualFrames
import RequestProject.Vasiu.IdealSheafModules

/-! # The canonical map from the structure sheaf to an ideal's dual

The original ideal-module inclusion defines a section of its actual dual.
On a chart with a genuine ideal frame, the coefficient of that dual
section is exactly the inclusion's value on the original frame.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

/-- A dual section has the coefficient obtained by evaluating it on the
original frame, on the same open. -/
theorem dualSection_eq_eval_smul_dualFrame (f : Γ(dual M, U))
    (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U) :
    f = HSMul.hSMul (α := Γ(X, U)) (β := Γ(dual M, U))
      (localHomEval f ξ) (dualFrame ξ hξ) := by
  have h := localLinearHom_eq_smul_frameLocalHom_restrict ξ hξ (le_refl U)
    (show LocalLinearHom M (SheafOfModules.unit X.ringCatSheaf) U from f)
  have hid : (homOfLE (le_refl U) : U ⟶ U) = 𝟙 U := Subsingleton.elim _ _
  have hresξ : M.presheaf.map (homOfLE (le_refl U)).op ξ = ξ := by
    rw [hid]
    change M.presheaf.map (𝟙 (op U)) ξ = ξ
    exact ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) ξ
  have hresη : (frameLocalHom ξ hξ).restrict (le_refl U) = frameLocalHom ξ hξ := by
    change (localLinearHomPresheaf M (SheafOfModules.unit X.ringCatSheaf)).map
      (homOfLE (le_refl U)).op (frameLocalHom ξ hξ) = frameLocalHom ξ hξ
    rw [hid]
    change (localLinearHomPresheaf M (SheafOfModules.unit X.ringCatSheaf)).map
      (𝟙 (op U)) (frameLocalHom ξ hξ) = frameLocalHom ξ hξ
    exact ConcreteCategory.congr_hom
      ((localLinearHomPresheaf M (SheafOfModules.unit X.ringCatSheaf)).map_id (op U))
      (frameLocalHom ξ hξ)
  rw [hresξ, hresη] at h
  exact h

/-- The image of one under a map induced by M → O has its literal frame
coefficient equal to the original morphism's value on the frame. -/
theorem unitToLocalHom_app_one_dualFrame
    (φ : M ⟶ (SheafOfModules.unit X.ringCatSheaf : X.Modules))
    (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U) :
    Scheme.Modules.Hom.app (unitToLocalHom φ) U (1 : Γ(X, U)) =
      HSMul.hSMul (α := Γ(X, U)) (β := Γ(dual M, U))
        (Scheme.Modules.Hom.app φ U ξ) (dualFrame ξ hξ) := by
  exact (unitToLocalHom_app_one φ U).trans
    (dualSection_eq_eval_smul_dualFrame (localHomSectionOfHom φ U) ξ hξ)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The canonical effective-divisor map induced by the actual ideal inclusion. -/
def unitToDualModules :
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ Scheme.Modules.dual I.toModules :=
  Scheme.Modules.unitToLocalHom I.toModulesι

/-- Its local coefficient is the literal image of the negative frame. -/
theorem unitToDualModules_app_one_dualFrame {U : X.Opens}
    (ξ : Γ(I.toModules, U)) (hξ : Scheme.Modules.IsFrameOn ξ U) :
    Scheme.Modules.Hom.app I.unitToDualModules U (1 : Γ(X, U)) =
      HSMul.hSMul (α := Γ(X, U)) (β := Γ(Scheme.Modules.dual I.toModules, U))
        (Scheme.Modules.Hom.app I.toModulesι U ξ) (Scheme.Modules.dualFrame ξ hξ) :=
  Scheme.Modules.unitToLocalHom_app_one_dualFrame I.toModulesι ξ hξ

end AlgebraicGeometry.Scheme.IdealSheafData

#print axioms AlgebraicGeometry.Scheme.Modules.dualSection_eq_eval_smul_dualFrame
#print axioms AlgebraicGeometry.Scheme.IdealSheafData.unitToDualModules_app_one_dualFrame
