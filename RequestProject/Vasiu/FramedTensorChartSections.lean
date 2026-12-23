import RequestProject.Vasiu.RefinedTensorChartOpenEmbedding
import RequestProject.Vasiu.OpenTensorChartParameterReadback
import RequestProject.Vasiu.ModuleFramePrincipalParts
import RequestProject.Reuse.AnthropicModuleFramePullback
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Actual affine tensor-chart sections of a
framed sheaf. The open chart, its exact range and its tensor-section
isomorphism are outputs. The pure-tensor formula retains both original
geometric pullback maps. No pushforward basechange or finite-complex premise. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.IdentityChart
open Scheme.Modules
variable {X S T : Scheme.{u}}

/-- Literal tensor comparison on a produced actual pullback chart. -/
theorem exists_framed_tensorChart_sections
    (p : X ⟶ S) (g : T ⟶ S)
    (U : X.affineOpens) (V : S.affineOpens) (W : T.affineOpens)
    (hUV : U.1 ≤ p ⁻¹ᵁ V.1) (hWV : W.1 ≤ g ⁻¹ᵁ V.1)
    (M : X.Modules) (η : Γ(M,U.1)) (hη : IsFrameOn η U.1) :
    letI := coefficientAlgebra p U V hUV
    letI := coefficientAlgebra g W V hWV
    letI : Module Γ(S,V.1) Γ(M,U.1) :=
      Module.compHom _ (algebraMap Γ(S,V.1) Γ(X,U.1))
    ∃ (O : (CategoryTheory.Limits.pullback p g).affineOpens)
      (hO₁ : O.1 ≤ (CategoryTheory.Limits.pullback.fst p g) ⁻¹ᵁ U.1)
      (hO₂ : O.1 ≤ (CategoryTheory.Limits.pullback.snd p g) ⁻¹ᵁ W.1),
      O.1 = (CategoryTheory.Limits.pullback.fst p g) ⁻¹ᵁ U.1 ⊓
        (CategoryTheory.Limits.pullback.snd p g) ⁻¹ᵁ W.1 ∧
      letI : Algebra Γ(T,W.1) Γ(CategoryTheory.Limits.pullback p g,O.1) :=
        ((CategoryTheory.Limits.pullback.snd p g).appLE W.1 O.1 hO₂).hom.toAlgebra
      letI : Module Γ(T,W.1)
          Γ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst p g)).obj M,O.1) :=
        Module.compHom _ (algebraMap Γ(T,W.1) Γ(CategoryTheory.Limits.pullback p g,O.1))
      ∃ E : Γ(T,W.1) ⊗[Γ(S,V.1)] Γ(M,U.1) ≃ₗ[Γ(T,W.1)]
          Γ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst p g)).obj M,O.1),
        ∀ (d : Γ(T,W.1)) (s : Γ(M,U.1)),
          E (d ⊗ₜ[Γ(S,V.1)] s) =
            ((CategoryTheory.Limits.pullback.snd p g).appLE W.1 O.1 hO₂).hom d •
              ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst p g)).obj M).presheaf.map
                (homOfLE hO₁).op
                (pullbackLocalSection (CategoryTheory.Limits.pullback.fst p g) s) := by
  letI := coefficientAlgebra p U V hUV
  letI := coefficientAlgebra g W V hWV
  letI : Module Γ(S,V.1) Γ(M,U.1) :=
    Module.compHom _ (algebraMap Γ(S,V.1) Γ(X,U.1))
  letI : IsScalarTower Γ(S,V.1) Γ(X,U.1) Γ(M,U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let B := Γ(S,V.1)
  let C := Γ(X,U.1)
  let D := Γ(T,W.1)
  let Q := D ⊗[B] C
  let Y := CategoryTheory.Limits.pullback p g
  let f := CategoryTheory.Limits.pullback.fst p g
  let q := CategoryTheory.Limits.pullback.snd p g
  let P := (Scheme.Modules.pullback f).obj M
  obtain ⟨k,hk,hk₁,hk₂,hrange⟩ :=
    exists_refined_tensorChart_openEmbedding p g U V W hUV hWV
  letI := hk
  let O : Y.affineOpens :=
    ⟨k ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion k⟩
  have hOeq : O.1 = f ⁻¹ᵁ U.1 ⊓ q ⁻¹ᵁ W.1 :=
    (Scheme.Hom.image_top_eq_opensRange k).trans hrange
  have hO₁ : O.1 ≤ f ⁻¹ᵁ U.1 := hOeq.le.trans inf_le_left
  have hO₂ : O.1 ≤ q ⁻¹ᵁ W.1 := hOeq.le.trans inf_le_right
  refine ⟨O,hO₁,hO₂,hOeq,?_⟩
  letI : Algebra D Γ(Y,O.1) := (q.appLE W.1 O.1 hO₂).hom.toAlgebra
  letI : Module D Γ(P,O.1) := Module.compHom _ (algebraMap D Γ(Y,O.1))
  letI : IsScalarTower D Γ(Y,O.1) Γ(P,O.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let E₀ : Γ(Y,O.1) ≃+* Q :=
    ((k.appIso ⊤) ≪≫ Scheme.ΓSpecIso (.of Q)).commRingCatIsoToRingEquiv
  have hD (d : D) : E₀ ((q.appLE W.1 O.1 hO₂).hom d) = algebraMap D Q d :=
    openTensorChart_parameter_readback q k W
      (CommRingCat.ofHom (algebraMap D Q)) hO₂ hk₂ d
  let Ealg : Γ(Y,O.1) ≃ₐ[D] Q :=
    (AlgEquiv.ofCommutes (E₀) (hD))
  have hC (c : C) : E₀ ((f.appLE U.1 O.1 hO₁).hom c) =
      (1 : D) ⊗ₜ[B] c :=
    openTensorChart_parameter_readback f k U
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : C →ₐ[B] Q).toRingHom)
      hO₁ hk₁ c
  have hproduct (d : D) (c : C) :
      Ealg.symm (d ⊗ₜ[B] c) =
        (q.appLE W.1 O.1 hO₂).hom d * (f.appLE U.1 O.1 hO₁).hom c := by
    apply Ealg.injective
    rw [Ealg.apply_symm_apply, map_mul]
    change d ⊗ₜ[B] c =
      E₀ ((q.appLE W.1 O.1 hO₂).hom d) * E₀ ((f.appLE U.1 O.1 hO₁).hom c)
    rw [hD,hC]
    change d ⊗ₜ[B] c = (d ⊗ₜ[B] (1 : C)) * ((1 : D) ⊗ₜ[B] c)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let ξ : Γ(P,O.1) := P.presheaf.map (homOfLE hO₁).op (pullbackLocalSection f η)
  have hξ : IsFrameOn ξ O.1 :=
    ((hη.pullbackLocalSection f).map (homOfLE hO₁)).mono hO₁
  let e : C ≃ₗ[C] Γ(M,U.1) := frameSelfEquiv η hη
  let e' : Γ(Y,O.1) ≃ₗ[Γ(Y,O.1)] Γ(P,O.1) := frameSelfEquiv ξ hξ
  let E : D ⊗[B] Γ(M,U.1) ≃ₗ[D] Γ(P,O.1) :=
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D)
      ((e.restrictScalars B).symm)).trans Ealg.symm.toLinearEquiv).trans
      (e'.restrictScalars D)
  refine ⟨E,?_⟩
  intro d s
  have hspull : P.presheaf.map (homOfLE hO₁).op (pullbackLocalSection f s) =
      (f.appLE U.1 O.1 hO₁).hom (e.symm s) • ξ := by
    calc
      P.presheaf.map (homOfLE hO₁).op (pullbackLocalSection f s) =
          P.presheaf.map (homOfLE hO₁).op
            (pullbackLocalSection f ((e.symm s) • η)) := by
        exact congrArg (fun z => P.presheaf.map (homOfLE hO₁).op
          (pullbackLocalSection f z)) (e.apply_symm_apply s).symm
      _ = _ := by
        rw [pullbackLocalSection_smul, Scheme.Modules.map_smul]
        rfl
  calc
    E (d ⊗ₜ[B] s) = Ealg.symm (d ⊗ₜ[B] (e.symm s)) • ξ := by
      simp only [E,LinearEquiv.trans_apply,TensorProduct.AlgebraTensorModule.congr_tmul,
        LinearEquiv.refl_apply]
      rfl
    _ = ((q.appLE W.1 O.1 hO₂).hom d *
        (f.appLE U.1 O.1 hO₁).hom (e.symm s)) • ξ := by rw [hproduct]
    _ = (q.appLE W.1 O.1 hO₂).hom d •
        P.presheaf.map (homOfLE hO₁).op (pullbackLocalSection f s) := by
      rw [hspull, mul_smul]

end VasiuICM.IdentityChart
#print axioms VasiuICM.IdentityChart.exists_framed_tensorChart_sections
