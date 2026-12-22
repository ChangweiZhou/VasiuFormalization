import RequestProject.Vasiu.OriginalAffineFrameCokernel
import RequestProject.Vasiu.ModuleOpenImmersionExact

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! # Exactness and liftability on the original affine open itself

The actual affine chart comparison descends through the canonical chart
isomorphism. Thus these are statements about the original section maps.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM

variable {X : Scheme.{u}} {M : X.Modules}

instance originalAffineFrameChart_isOpenImmersion (U : X.affineOpens) :
    IsOpenImmersion (originalAffineFrameChart U) := by
  unfold originalAffineFrameChart
  infer_instance

theorem originalAffineFrameChart_image_top (U : X.affineOpens) :
    originalAffineFrameChart U ''ᵁ ⊤ = U.1 := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact (Scheme.Hom.opensRange_comp_of_isIso U.2.isoSpec.inv U.1.ι).trans
    U.1.opensRange_ι

theorem originalAffineFrame_cokernel_app_surjective
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (U : X.affineOpens) (η : Γ(M, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1) :
    Function.Surjective (Scheme.Modules.Hom.app (cokernel.π φ) U.1) := by
  have h := originalAffineFrameCokernel_projection_surjective φ U η hη
  change Function.Surjective
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullback (originalAffineFrameChart U)).map (cokernel.π φ)) ⊤) at h
  have h' := Scheme.Modules.app_surjective_of_pullback
    (originalAffineFrameChart U) (cokernel.π φ) ⊤ h
  exact (congrArg (fun W : X.Opens =>
    Function.Surjective (Scheme.Modules.Hom.app (cokernel.π φ) W))
      (originalAffineFrameChart_image_top U)).mp h'

theorem originalAffineFrame_cokernel_app_exact
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (U : X.affineOpens) (η : Γ(M, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1) :
    Function.Exact (Scheme.Modules.Hom.app φ U.1) (Scheme.Modules.Hom.app (cokernel.π φ) U.1) := by
  let F := moduleSpecΓFunctor (R := Γ(X, U.1))
  let J := Scheme.Modules.pullback (originalAffineFrameChart U)
  let E := originalAffineFrameCokernelSectionsIso φ U η hη
  have hp : E.toLinearEquiv.toLinearMap.comp (F.map (J.map (cokernel.π φ))).hom =
      (LinearMap.range (F.map (J.map φ)).hom).mkQ := by
    exact congrArg ModuleCat.Hom.hom
      (originalAffineFrameCokernelSectionsIso_projection φ U η hη)
  have he : Function.Exact (F.map (J.map φ)).hom
      (F.map (J.map (cokernel.π φ))).hom := by
    apply (Function.Injective.comp_exact_iff_exact E.toLinearEquiv.injective).1
    rw [hp]
    exact LinearMap.exact_map_mkQ_range _
  change Function.Exact (Scheme.Modules.Hom.app (J.map φ) ⊤) (Scheme.Modules.Hom.app (J.map (cokernel.π φ)) ⊤) at he
  have h' := Scheme.Modules.app_exact_of_pullback
    (originalAffineFrameChart U) φ (cokernel.π φ) ⊤ he
  exact (congrArg (fun W : X.Opens =>
    Function.Exact (Scheme.Modules.Hom.app φ W)
      (Scheme.Modules.Hom.app (cokernel.π φ) W))
        (originalAffineFrameChart_image_top U)).mp h'

end VasiuICM

#print axioms VasiuICM.originalAffineFrame_cokernel_app_surjective
#print axioms VasiuICM.originalAffineFrame_cokernel_app_exact
