import RequestProject.Vasiu.StructuralUnitUniversalCoefficients
import RequestProject.Vasiu.FiniteCechTensorSquare
import RequestProject.Vasiu.OriginalDivisorFlatPushforwardTop

/-!  Actual structural constants after arbitrary
affine base change from a noetherian affine source. The target need not be
noetherian, reduced, or flat over the source. No positive-divisor H0 claim. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    [IsNoetherianRing Γ(S,⊤)] (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom] (g : T ⟶ S)

theorem baseChange_appTop_bijective_of_noetherian_affine_source :
    Function.Bijective (A.baseChange g).hom.appTop := by
  classical
  obtain ⟨I,U,η,hcover,hη,haff,hflat⟩ :=
    A.exists_identityDivisor_finite_affine_framed_cover 0
  let f := pullback.fst A.hom g
  let B := A.baseChange g
  let q := B.hom
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let P := (Scheme.Modules.pullback f).obj M
  let N : B.carrier.Modules := SheafOfModules.unit B.carrier.ringCatSheaf
  let Ui := fun i : I => (U i).1
  let Oi := fun i : I => f ⁻¹ᵁ (U i).1
  let R := Γ(S,⊤)
  let D := Γ(T,⊤)
  let C₀ := C0 A.hom M Ui
  let C₁ := C1 A.hom M Ui
  let K₀ := C0 q P Oi
  let K₁ := C1 q P Oi
  let c : C₀ := fun i => unitSection (U i).1
  let δ := differential A.hom M Ui
  let δ' := differential q P Oi
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  have hcoeff : CoefficientH0Exact (R := R) c δ D :=
    A.structuralUnit_coefficientH0Exact_universal U hcover haff D
  obtain ⟨E0D,E1D,hcomm,hE0⟩ := exists_finite_framed_tensor_square A.hom g M U
    (fun i => unitSection (U i).1) (fun i => isFrameOn_unitSection (U i).1) haff
  letI : Module R K₀ := Module.compHom K₀ (algebraMap R D)
  letI : Module R K₁ := Module.compHom K₁ (algebraMap R D)
  letI : IsScalarTower R D K₀ := IsScalarTower.of_compHom R D K₀
  letI : IsScalarTower R D K₁ := IsScalarTower.of_compHom R D K₁
  let E0 : C₀ ⊗[R] D ≃ₗ[R] K₀ :=
    (TensorProduct.comm R C₀ D).trans ((show D ⊗[R] C₀ ≃ₗ[D] K₀ from E0D).restrictScalars R)
  let E1 : C₁ ⊗[R] D ≃ₗ[R] K₁ :=
    (TensorProduct.comm R C₁ D).trans ((show D ⊗[R] C₁ ≃ₗ[D] K₁ from E1D).restrictScalars R)
  have hδ (z : C₀ ⊗[R] D) : E1 (δ.rTensor D z) = δ' (E0 z) := by
    have ht : δ.baseChange D ((TensorProduct.comm R C₀ D) z) =
        (TensorProduct.comm R C₁ D) (δ.rTensor D z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => rfl
      | add x y hx hy => simp only [map_add,hx,hy]
    have h := LinearMap.congr_fun hcomm ((TensorProduct.comm R C₀ D) z)
    change E1D (δ.baseChange D ((TensorProduct.comm R C₀ D) z)) =
      δ' (E0D ((TensorProduct.comm R C₀ D) z)) at h
    rw [ht] at h
    exact h
  let J := pullbackUnitIso f
  let EJ := moduleIsoBaseSectionsEquiv q J ⊤
  have hcoverT : iSup Oi = ⊤ := f.iSup_preimage_eq_top hcover
  let ET := globalSectionsKernelEquiv q P Oi hcoverT
  have hunit (d : D) : E0D (d ⊗ₜ[R] c) =
      (ET (EJ.symm (q.appTop d : baseSections q N ⊤))).val := by
    funext i
    change E0D (d ⊗ₜ[R] c) i =
      P.presheaf.map (homOfLE (show Oi i ≤ ⊤ from le_top)).op
        (EJ.symm (q.appTop d : baseSections q N ⊤))
    apply (ConcreteCategory.bijective_of_isIso (Hom.app J.hom (Oi i))).1
    rw [hE0,Hom.app_smul]
    rw [pullbackUnitIso_hom_app_pullbackLocalSection_unitSection,smul_unitSection]
    rw [AnthropicModuleFrameIsomorphism.app_map]
    change (q.appLE ⊤ (Oi i) (by simp)).hom d =
      B.carrier.presheaf.map (homOfLE (show Oi i ≤ ⊤ from le_top)).op
        (EJ (EJ.symm (q.appTop d : baseSections q N ⊤)))
    rw [EJ.apply_symm_apply]
    have he : q.appLE ⊤ ⊤ (by simp) = q.appTop := q.appLE_eq_app
    rw [← he]
    exact (ConcreteCategory.congr_hom (q.appLE_map (by simp)
      (homOfLE (show Oi i ≤ ⊤ from le_top)).op) d).symm
  constructor
  · intro a b hab
    have hid : q.appTop ≫ B.one.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop,B.one_hom,Scheme.Hom.id_appTop]
    calc
      a = B.one.appTop (q.appTop a) := (ConcreteCategory.congr_hom hid a).symm
      _ = B.one.appTop (q.appTop b) := congrArg B.one.appTop hab
      _ = b := ConcreteCategory.congr_hom hid b
  · intro s
    let t := EJ.symm (s : baseSections q N ⊤)
    let k := ET t
    let z := E0.symm k.val
    have hz : δ.rTensor D z = 0 := by
      apply E1.injective
      rw [map_zero,hδ]
      change δ' (E0 (E0.symm k.val)) = 0
      rw [E0.apply_symm_apply]
      exact k.property
    obtain ⟨d,hd⟩ := (hcoeff.2 z).mp hz
    have htarget : E0D (d ⊗ₜ[R] c) = k.val := by
      have h := congrArg E0 hd
      change E0D (d ⊗ₜ[R] c) = E0 (E0.symm k.val) at h
      simpa only [E0.apply_symm_apply] using! h
    refine ⟨d,?_⟩
    apply EJ.symm.injective
    apply ET.injective
    apply Subtype.ext
    exact (hunit d).symm.trans htarget

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.baseChange_appTop_bijective_of_noetherian_affine_source
