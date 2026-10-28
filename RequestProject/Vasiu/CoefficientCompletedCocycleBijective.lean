import RequestProject.Vasiu.FirstZeroHomologyReconstruction
import RequestProject.Vasiu.CochainZeroKernelIsoInclusion
import RequestProject.Vasiu.CoefficientCompletedCocycleLinear
import RequestProject.Vasiu.CoefficientTensorCompletionExact

/-! A finite module identifying the ACTUAL zero-cocycles has bijective
canonical completed cocycle map if the ACTUAL H0(theta) is an isomorphism.
No general exactness of completion or assumed geometric effectivity is used. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R)
variable (C : CochainComplex (ModuleCat.{u} R) ℕ)
variable (A : Type u) [AddCommGroup A] [Module R A] [Module.Finite R A]

theorem coefficientCompletedCocycleLinear_bijective_of_theta
    (f : A →ₗ[R] C.X 0) (hf : ((C.d 0 1).hom).comp f = 0)
    (e : A ≃ₗ[R] LinearMap.ker (C.d 0 1).hom)
    (he : (LinearMap.ker (C.d 0 1).hom).subtype.comp e.toLinearMap = f)
    (hθ : IsIso (HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R I C) 0)) :
    Function.Bijective (coefficientCompletedCocycleLinear R I C A f hf) := by
  let F := coefficientTensorCompletionFunctor R I
  let G := coefficientCompletionFunctor R I
  let τ := coefficientTensorToCompletion R I
  let S := C.sc 0
  let Chat := coefficientCompletedCochainComplex R I C
  have hS : S.f = 0 := by exact C.shape _ _ (by simp)
  have hSF : (S.map F).f = 0 := by change F.map S.f = 0; rw [hS, F.map_zero]
  have hSG : (S.map G).f = 0 := by change G.map S.f = 0; rw [hS, G.map_zero]
  let eH : ModuleCat.of R A ≅ S.homology := e.toModuleIso ≪≫ (cochainZeroHomologyKernelIso C).symm
  letI : IsIso (τ.app (ModuleCat.of R A)) := by
    change IsIso ((AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I A).toModuleIso.hom)
    infer_instance
  letI : IsIso (ShortComplex.homologyMap (S.mapNatTrans τ)) := hθ
  let E₀ := firstZeroHomologyReconstructionIso S F G τ (ModuleCat.of R A) eH
  let E := E₀ ≪≫ cochainZeroHomologyKernelIso Chat
  have heH : eH.hom ≫ firstZeroHomologyInclusion S hS = ModuleCat.ofHom f := by
    rw [← cochainZeroHomologyKernelIso_inclusion C hS]
    dsimp only [eH, Iso.trans_hom, Iso.symm_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    change ModuleCat.ofHom ((LinearMap.ker (C.d 0 1).hom).subtype.comp e.toLinearMap) = _
    rw [he]
  have hE : E.hom ≫ ModuleCat.ofHom (LinearMap.ker (Chat.d 0 1).hom).subtype = G.map (ModuleCat.ofHom f) := by
    change E₀.hom ≫ (cochainZeroHomologyKernelIso Chat).hom ≫
      ModuleCat.ofHom (LinearMap.ker (Chat.d 0 1).hom).subtype = _
    rw [cochainZeroHomologyKernelIso_inclusion Chat hSG]
    change E₀.hom ≫ firstZeroHomologyInclusion (S.map G) hSG = _
    exact (firstZeroHomologyReconstruction_inclusion S hS F G τ
      (ModuleCat.of R A) eH hSF hSG).trans (congrArg G.map heH)
  have hfun : (coefficientCompletedCocycleLinear R I C A f hf :
      AdicCompletion I A → LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R I C).d 0 1).hom) =
      E.hom := by
    funext x
    apply Subtype.ext
    exact (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hE) x).symm
  rw [hfun]
  exact E.toLinearEquiv.bijective

end VasiuICM
#print axioms VasiuICM.coefficientCompletedCocycleLinear_bijective_of_theta
