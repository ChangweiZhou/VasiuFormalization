import RequestProject.Vasiu.OriginalActualStageTensorComparison
import Mathlib.RingTheory.FiniteStability

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original-stage scalar-linear map descent with literal tensor comparison square. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
local instance scalarMapFullAlgebra : Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) :=
  actualStageFullAlgebra R i
local instance scalarMapTailAlgebra (j : Under i) : Algebra (actualStageRing R i) (actualStageRing R j.right) :=
  actualStageTailAlgebra R i j
variable (A B : Type) [CommRing A] [CommRing B]
  [Algebra (actualStageRing R i) A] [Algebra (actualStageRing R i) B]
  [Algebra.FinitePresentation (actualStageRing R i) A]

/-- A literal full scalar-linear map descends to a literal original index above i. -/
theorem originalActualStage_scalarMap_descends
    (f : originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] A →ₐ[
      originalPrescribedDrinfeldLimitRing R]
      originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] B) :
    ∃ j : Under i, ∃ f0 : actualStageRing R j.right ⊗[actualStageRing R i] A →ₐ[
      actualStageRing R j.right] actualStageRing R j.right ⊗[actualStageRing R i] B,
      (actualStageTensorToFull R i B j).comp (f0.restrictScalars (actualStageRing R i)) =
        (f.restrictScalars (actualStageRing R i)).comp (actualStageTensorToFull R i A j) := by
  let C := CommRingCat.of B
  let b : actualStageRing R i ⟶ C := CommRingCat.ofHom (algebraMap (actualStageRing R i) B)
  let S := CommRingCat.of (B ⊗[actualStageRing R i] A)
  let a : C ⟶ S := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let h : A →ₐ[actualStageRing R i]
      originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] B :=
    (f.restrictScalars (actualStageRing R i)).comp Algebra.TensorProduct.includeRight
  let g : B ⊗[actualStageRing R i] A →ₐ[actualStageRing R i]
      originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] B :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeRight h (fun _ _ => Commute.all _ _)
  let e := actualStageLimitTensorIso R i B
  let g' : S ⟶ (originalStageBaseChangeCocone R i C b).pt :=
    CommRingCat.ofHom g.toRingHom ≫ e.inv
  have ha : a.hom.FinitePresentation := by
    change (algebraMap B (B ⊗[actualStageRing R i] A)).FinitePresentation
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  have heground : (originalStageBaseChangeUnderCocone R i C b).pt.hom ≫ e.hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : B →+*
        originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] B) := by
    exact (CommRingCat.isPushout_tensorProduct (actualStageRing R i)
      (originalPrescribedDrinfeldLimitRing R) B).inr_isoPushout_inv
  have hg : a ≫ g' = (originalStageBaseChangeUnderCocone R i C b).pt.hom := by
    apply (cancel_mono e.hom).mp
    simp only [g', Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [heground]
    ext x
    change g (x ⊗ₜ[actualStageRing R i] (1:A)) = _
    simp [g]
    rfl
  obtain ⟨j, q, hq, hfac⟩ := originalStageBaseChange_map_descends R i C b S a ha g' hg
  let ej := actualStageTensorIso R i B j
  let qT : B ⊗[actualStageRing R i] A →+*
      actualStageRing R j.right ⊗[actualStageRing R i] B := (q ≫ ej.hom).hom
  have hejground : (originalStageBaseChangeGround R i C b).app j ≫ ej.hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : B →+*
        actualStageRing R j.right ⊗[actualStageRing R i] B) := by
    exact (CommRingCat.isPushout_tensorProduct (actualStageRing R i)
      (actualStageRing R j.right) B).inr_isoPushout_inv
  have hqB (x : B) : qT (x ⊗ₜ[actualStageRing R i] (1:A)) =
      (1 : actualStageRing R j.right) ⊗ₜ[actualStageRing R i] x := by
    have hcat : a ≫ q ≫ ej.hom =
        CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : B →+*
          actualStageRing R j.right ⊗[actualStageRing R i] B) := by
      rw [← Category.assoc, hq, hejground]
    exact congrArg (fun t : C ⟶ CommRingCat.of
      (actualStageRing R j.right ⊗[actualStageRing R i] B) => t x) hcat
  let qK : B ⊗[actualStageRing R i] A →ₐ[actualStageRing R i]
      actualStageRing R j.right ⊗[actualStageRing R i] B :=
    { qT with
      commutes' := fun x => by
        change qT ((algebraMap (actualStageRing R i) B x) ⊗ₜ[actualStageRing R i] (1:A)) = _
        rw [hqB]
        exact (Algebra.TensorProduct.includeRight : B →ₐ[actualStageRing R i]
          actualStageRing R j.right ⊗[actualStageRing R i] B).commutes x }
  let hj : A →ₐ[actualStageRing R i]
      actualStageRing R j.right ⊗[actualStageRing R i] B :=
    qK.comp Algebra.TensorProduct.includeRight
  let f0 : actualStageRing R j.right ⊗[actualStageRing R i] A →ₐ[
      actualStageRing R j.right] actualStageRing R j.right ⊗[actualStageRing R i] B :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft hj (fun _ _ => Commute.all _ _)
  have hqFull : (actualStageTensorToFull R i B j).toRingHom.comp qT = g.toRingHom := by
    have hh := congrArg (fun t => t ≫ e.hom) hfac
    have hc := actualStageTensor_cocone R i B j
    have hc' :
        (originalStageBaseChangeCocone R i C b).ι.app j ≫ e.hom =
          ej.hom ≫ CommRingCat.ofHom (actualStageTensorToFull R i B j).toRingHom := by
      simpa only [ej, e, C, b, Category.assoc, Iso.hom_inv_id_assoc] using!
        congrArg (fun t => ej.hom ≫ t) hc
    try dsimp only at hh
    simp only [Category.assoc] at hh
    rw [hc'] at hh
    simpa only [g', Category.assoc, Iso.inv_hom_id, Category.comp_id,
      CommRingCat.hom_comp] using! (congrArg (fun t : S ⟶ CommRingCat.of
      (originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] B) => t.hom) hh).symm
  have hright (x : A) : actualStageTensorToFull R i B j (hj x) =
      f ((1 : originalPrescribedDrinfeldLimitRing R) ⊗ₜ[actualStageRing R i] x) := by
    have hh := DFunLike.congr_fun hqFull ((1:B) ⊗ₜ[actualStageRing R i] x)
    simpa [hj, qK, g, h, ← Algebra.TensorProduct.one_def] using! hh
  refine ⟨j, f0, ?_⟩
  apply Algebra.TensorProduct.ext'
  intro r x
  change actualStageTensorToFull R i B j
      ((r ⊗ₜ[actualStageRing R i] (1:B)) * hj x) =
    f ((actualStageToFullAlgHom R i j r) ⊗ₜ[actualStageRing R i] x)
  rw [map_mul, hright]
  have he : (actualStageToFullAlgHom R i j r) ⊗ₜ[actualStageRing R i] x =
      (algebraMap (originalPrescribedDrinfeldLimitRing R)
        (originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] A)
        (actualStageToFullAlgHom R i j r)) * (1 ⊗ₜ[actualStageRing R i] x) := by
    simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
  rw [he, map_mul, f.commutes]
  rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalActualStage_scalarMap_descends
