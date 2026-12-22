import RequestProject.Vasiu.AffineFramedCokernelSections
import RequestProject.Reuse.AnthropicModuleFramePullback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! # Actual sheaf cokernels on an original affine frame chart

We use the canonical Spec isomorphism of the original affine open and the
already constructed original-frame pullback isomorphism. The resulting
comparison concerns the original categorical cokernel, pulled back along
this actual chart map.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM

variable {X : Scheme.{u}} {M : X.Modules}

/-- The actual canonical affine chart map of an original affine open. -/
def originalAffineFrameChart (U : X.affineOpens) : Spec Γ(X, U.1) ⟶ X :=
  U.2.isoSpec.inv ≫ U.1.ι

/-- The original frame induces an actual unit isomorphism on its canonical
affine chart, using the already proved own-domain frame construction. -/
theorem exists_originalAffineFrame_unitIso (U : X.affineOpens)
    (η : Γ(M, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1) :
    Nonempty ((SheafOfModules.unit (Spec Γ(X, U.1)).ringCatSheaf :
      (Spec Γ(X, U.1)).Modules) ≅
        (Scheme.Modules.pullback (originalAffineFrameChart U)).obj M) := by
  obtain ⟨e, _⟩ := AnthropicModuleFramePullback.exists_iso_of_isFrameOn_self U.1 η hη
  exact ⟨(Scheme.Modules.pullbackUnitIso U.2.isoSpec.inv).symm ≪≫
    (Scheme.Modules.pullback U.2.isoSpec.inv).mapIso e ≪≫
      (Scheme.Modules.pullbackComp U.2.isoSpec.inv U.1.ι).app M⟩

/-- The actual cokernel sections on the canonical chart are the quotient
of the actual pulled-back section map. -/
def originalAffineFrameCokernelSectionsIso
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (U : X.affineOpens) (η : Γ(M, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1) :
    (moduleSpecΓFunctor (R := Γ(X, U.1))).obj
      ((Scheme.Modules.pullback (originalAffineFrameChart U)).obj (cokernel φ)) ≅
      ModuleCat.of Γ(X, U.1)
        ((moduleSpecΓFunctor (R := Γ(X, U.1))).obj
          ((Scheme.Modules.pullback (originalAffineFrameChart U)).obj M) ⧸
          LinearMap.range ((moduleSpecΓFunctor (R := Γ(X, U.1))).map
            ((Scheme.Modules.pullback (originalAffineFrameChart U)).map φ)).hom) :=
  (moduleSpecΓFunctor (R := Γ(X, U.1))).mapIso
    (PreservesCokernel.iso (Scheme.Modules.pullback (originalAffineFrameChart U)) φ) ≪≫
      affineFramedCokernelSectionsIso
        ((Scheme.Modules.pullback (originalAffineFrameChart U)).map φ)
        (Scheme.Modules.pullbackUnitIso (originalAffineFrameChart U)).symm
        (Classical.choice (exists_originalAffineFrame_unitIso U η hη))

@[reassoc]
theorem originalAffineFrameCokernelSectionsIso_projection
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (U : X.affineOpens) (η : Γ(M, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1) :
    (moduleSpecΓFunctor (R := Γ(X, U.1))).map
        ((Scheme.Modules.pullback (originalAffineFrameChart U)).map (cokernel.π φ)) ≫
      (originalAffineFrameCokernelSectionsIso φ U η hη).hom =
        ModuleCat.ofHom (LinearMap.range
          ((moduleSpecΓFunctor (R := Γ(X, U.1))).map
            ((Scheme.Modules.pullback (originalAffineFrameChart U)).map φ)).hom).mkQ := by
  dsimp only [originalAffineFrameCokernelSectionsIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, PreservesCokernel.π_iso_hom]
  exact affineFramedCokernelSectionsIso_projection _ _ _

/-- Every section of the original cokernel on this affine chart has an
actual local lift. This conclusion is derived from the affine comparison. -/
theorem originalAffineFrameCokernel_projection_surjective
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (U : X.affineOpens) (η : Γ(M, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1) :
    Function.Surjective
      ((moduleSpecΓFunctor (R := Γ(X, U.1))).map
        ((Scheme.Modules.pullback (originalAffineFrameChart U)).map (cokernel.π φ))).hom := by
  let E := originalAffineFrameCokernelSectionsIso φ U η hη
  intro z
  obtain ⟨v, hv⟩ := Submodule.mkQ_surjective
    (LinearMap.range ((moduleSpecΓFunctor (R := Γ(X, U.1))).map
      ((Scheme.Modules.pullback (originalAffineFrameChart U)).map φ)).hom) (E.hom z)
  refine ⟨v, E.toLinearEquiv.injective ?_⟩
  exact (ConcreteCategory.congr_hom
    (originalAffineFrameCokernelSectionsIso_projection φ U η hη) v).trans hv

end VasiuICM

#print axioms VasiuICM.exists_originalAffineFrame_unitIso
#print axioms VasiuICM.originalAffineFrameCokernelSectionsIso
#print axioms VasiuICM.originalAffineFrameCokernelSectionsIso_projection
#print axioms VasiuICM.originalAffineFrameCokernel_projection_surjective
