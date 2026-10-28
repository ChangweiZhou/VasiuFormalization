import RequestProject.Vasiu.FiniteCechTensorSquare
import RequestProject.Vasiu.OriginalDivisorFlatPushforwardTop
import RequestProject.Vasiu.AbelianSchemeReducedNoetherianGlobalSections

/-! Actual reduced-target structural unit
comparison. The tensor square and kernel/constants equivalence are produced
from actual charts and actual global constants, not supplied hypotheses. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    (A : AbelianSchemeCore S) (g : T ⟶ S)
    [AlgebraicGeometry.IsReduced T] [IsLocallyNoetherian T]
    {ι : Type u} [Fintype ι]

/-- Produced unit tensor square together with actual reduced-target kernel
identification and its literal coefficient/unit readback. -/
theorem exists_structuralUnit_reducedTarget_cech_comparison
    (U : ι → A.carrier.affineOpens) (hcover : (⨆ i, (U i).1) = ⊤)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1)) :
    let f := pullback.fst A.hom g
    let B := A.baseChange g
    let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
    let P := (Scheme.Modules.pullback f).obj M
    let Ui := fun i => (U i).1
    let Oi := fun i => f ⁻¹ᵁ (U i).1
    let c : C0 A.hom M Ui := fun i => unitSection (U i).1
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    ∃ (E0 : Γ(T,⊤) ⊗[Γ(S,⊤)] C0 A.hom M Ui ≃ₗ[Γ(T,⊤)] C0 B.hom P Oi)
      (E1 : Γ(T,⊤) ⊗[Γ(S,⊤)] C1 A.hom M Ui ≃ₗ[Γ(T,⊤)] C1 B.hom P Oi)
      (EK : Γ(T,⊤) ≃ₗ[Γ(T,⊤)] LinearMap.ker (differential B.hom P Oi)),
      E1.toLinearMap.comp ((differential A.hom M Ui).baseChange Γ(T,⊤)) =
        (differential B.hom P Oi).comp E0.toLinearMap ∧
      ∀ d : Γ(T,⊤), E0 (d ⊗ₜ[Γ(S,⊤)] c) = (EK d).val := by
  classical
  dsimp only
  let f := pullback.fst A.hom g
  let B := A.baseChange g
  let q := B.hom
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let P := (Scheme.Modules.pullback f).obj M
  let N : B.carrier.Modules := SheafOfModules.unit B.carrier.ringCatSheaf
  let Ui := fun i => (U i).1
  let Oi := fun i => f ⁻¹ᵁ (U i).1
  let c : C0 A.hom M Ui := fun i => unitSection (U i).1
  letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  obtain ⟨E0,E1,hcomm,hE0⟩ := exists_finite_framed_tensor_square A.hom g M U
    (fun i => unitSection (U i).1) (fun i => isFrameOn_unitSection (U i).1) haff
  let const : Γ(T,⊤) →ₗ[Γ(T,⊤)] baseSections q N ⊤ :=
    { toFun := q.appTop
      map_add' := fun a b => map_add _ a b
      map_smul' := by
        intro a b
        change q.appTop (a * b) = (q.appLE ⊤ ⊤ (by simp)).hom a * q.appTop b
        have he : q.appLE ⊤ ⊤ (by simp) = q.appTop := q.appLE_eq_app
        rw [he,map_mul] }
  have hc : Function.Bijective const :=
    B.reducedLocallyNoetherianBaseGlobalSectionsRingEquiv.bijective
  let EC := LinearEquiv.ofBijective const hc
  let J := pullbackUnitIso f
  let EJ := moduleIsoBaseSectionsEquiv q J ⊤
  have hcoverT : iSup Oi = ⊤ := f.iSup_preimage_eq_top hcover
  let ET := globalSectionsKernelEquiv q P Oi hcoverT
  let EK := (EC.trans EJ.symm).trans ET
  refine ⟨E0,E1,EK,hcomm,?_⟩
  intro d
  funext i
  change E0 (d ⊗ₜ[Γ(S,⊤)] c) i =
    P.presheaf.map (homOfLE (show Oi i ≤ ⊤ from le_top)).op (EJ.symm (EC d))
  apply (ConcreteCategory.bijective_of_isIso (Hom.app J.hom (Oi i))).1
  rw [hE0,Hom.app_smul]
  rw [pullbackUnitIso_hom_app_pullbackLocalSection_unitSection,smul_unitSection]
  rw [AnthropicModuleFrameIsomorphism.app_map]
  change (q.appLE ⊤ (Oi i) (by simp)).hom d =
    B.carrier.presheaf.map (homOfLE (show Oi i ≤ ⊤ from le_top)).op
      (EJ (EJ.symm (EC d)))
  rw [EJ.apply_symm_apply]
  change (q.appLE ⊤ (Oi i) (by simp)).hom d =
    B.carrier.presheaf.map (homOfLE (show Oi i ≤ ⊤ from le_top)).op (q.appTop d)
  have he : q.appLE ⊤ ⊤ (by simp) = q.appTop := q.appLE_eq_app
  rw [← he]
  exact (ConcreteCategory.congr_hom (q.appLE_map (by simp)
    (homOfLE (show Oi i ≤ ⊤ from le_top)).op) d).symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_structuralUnit_reducedTarget_cech_comparison
