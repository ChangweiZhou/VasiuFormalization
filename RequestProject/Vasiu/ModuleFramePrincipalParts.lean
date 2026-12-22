import RequestProject.Vasiu.FrameCokernelCoordinates
import RequestProject.Vasiu.ModuleLocalHomFrame

/-! # Evaluated principal parts of an actual map into a framed module sheaf

This computes the cokernel of the actual section map on an open. It does
not assume that sheaf evaluation preserves cokernels, and does not identify
this quotient with sections of a sheaf cokernel without a further argument.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

/-- The actual section map retains its original structure-sheaf linearity. -/
def unitMapOnSections
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M) (U : X.Opens) :
    Γ(X, U) →ₗ[Γ(X, U)] Γ(M, U) :=
  (φ.val.app (op U)).hom

/-- Multiplication by a frame on its own open is a linear equivalence. -/
def frameSelfEquiv (η : Γ(M, U)) (hη : IsFrameOn η U) :
    Γ(X, U) ≃ₗ[Γ(X, U)] Γ(M, U) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X, U) Γ(M, U) η) (by
    have h := hη.bijective (le_refl U) (le_refl U)
    have hid : (homOfLE (le_refl U) : U ⟶ U) = 𝟙 U := Subsingleton.elim _ _
    have hr : M.presheaf.map (homOfLE (le_refl U)).op η = η := by
      rw [hid]
      change M.presheaf.map (𝟙 (op U)) η = η
      exact ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) η
    simpa only [hr] using! h)

/-- Frame coordinates compute the cokernel of the literal evaluated map. -/
def unitMapPrincipalPartsEquiv
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (η : Γ(M, U)) (hη : IsFrameOn η U) (t : Γ(X, U))
    (hφ : Scheme.Modules.Hom.app φ U (1 : Γ(X, U)) =
      HSMul.hSMul (α := Γ(X, U)) (β := Γ(M, U)) t η) :
    (Γ(M, U) ⧸ LinearMap.range (unitMapOnSections φ U)) ≃ₗ[Γ(X, U)]
      Γ(X, U) ⧸ Ideal.span {t} :=
  VasiuICM.frameCokernelEquiv (frameSelfEquiv η hη) (unitMapOnSections φ U) t hφ

/-- The principal part of a frame multiple has its literal coefficient. -/
theorem unitMapPrincipalPartsEquiv_mk_smul
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (η : Γ(M, U)) (hη : IsFrameOn η U) (t : Γ(X, U))
    (hφ : Scheme.Modules.Hom.app φ U (1 : Γ(X, U)) =
      HSMul.hSMul (α := Γ(X, U)) (β := Γ(M, U)) t η) (a : Γ(X, U)) :
    unitMapPrincipalPartsEquiv φ η hη t hφ
      (Submodule.Quotient.mk
        (HSMul.hSMul (α := Γ(X, U)) (β := Γ(M, U)) a η)) =
      Ideal.Quotient.mk (Ideal.span {t}) a :=
  VasiuICM.frameCokernelEquiv_mk_frame
    (frameSelfEquiv η hη) (unitMapOnSections φ U) t hφ a

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.unitMapOnSections
#print axioms AlgebraicGeometry.Scheme.Modules.unitMapPrincipalPartsEquiv
#print axioms AlgebraicGeometry.Scheme.Modules.unitMapPrincipalPartsEquiv_mk_smul
