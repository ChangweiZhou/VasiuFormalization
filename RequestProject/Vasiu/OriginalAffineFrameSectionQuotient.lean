import RequestProject.Vasiu.OriginalAffineFrameSectionExact
import RequestProject.Vasiu.ModuleFramePrincipalParts
import Mathlib.LinearAlgebra.Isomorphisms

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! # The literal affine section quotient of the original sheaf cokernel

The equivalence is linear over the original affine coordinate ring and
identifies the original cokernel projection with the literal quotient map.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace VasiuICM

variable {X : Scheme.{u}} {M : X.Modules}

def originalAffineFrameQuotientToSections
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (U : X.affineOpens) (η : Γ(M, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1) :
    (Γ(M, U.1) ⧸ LinearMap.range (Scheme.Modules.unitMapOnSections φ U.1))
      ≃ₗ[Γ(X, U.1)] Γ(cokernel φ, U.1) := by
  let q : Γ(M, U.1) →ₗ[Γ(X, U.1)] Γ(cokernel φ, U.1) :=
    ((cokernel.π φ).val.app (op U.1)).hom
  have hk : LinearMap.ker q =
      LinearMap.range (Scheme.Modules.unitMapOnSections φ U.1) :=
    LinearMap.exact_iff.mp (originalAffineFrame_cokernel_app_exact φ U η hη)
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans
    (q.quotKerEquivOfSurjective (originalAffineFrame_cokernel_app_surjective φ U η hη))

@[simp]
theorem originalAffineFrameQuotientToSections_mk
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (U : X.affineOpens) (η : Γ(M, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1)
    (v : Γ(M, U.1)) :
    originalAffineFrameQuotientToSections φ U η hη (Submodule.Quotient.mk v) =
      Scheme.Modules.Hom.app (cokernel.π φ) U.1 v := by
  simp only [originalAffineFrameQuotientToSections, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

def originalAffineFrameCokernelSectionsEquiv
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (U : X.affineOpens) (η : Γ(M, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1) :
    Γ(cokernel φ, U.1) ≃ₗ[Γ(X, U.1)]
      (Γ(M, U.1) ⧸ LinearMap.range (Scheme.Modules.unitMapOnSections φ U.1)) :=
  (originalAffineFrameQuotientToSections φ U η hη).symm

@[simp]
theorem originalAffineFrameCokernelSectionsEquiv_projection
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (U : X.affineOpens) (η : Γ(M, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1)
    (v : Γ(M, U.1)) :
    originalAffineFrameCokernelSectionsEquiv φ U η hη (Scheme.Modules.Hom.app (cokernel.π φ) U.1 v) =
      Submodule.Quotient.mk v := by
  rw [← originalAffineFrameQuotientToSections_mk φ U η hη v]
  exact (originalAffineFrameQuotientToSections φ U η hη).symm_apply_apply _

end VasiuICM

#print axioms VasiuICM.originalAffineFrameCokernelSectionsEquiv
#print axioms VasiuICM.originalAffineFrameCokernelSectionsEquiv_projection
