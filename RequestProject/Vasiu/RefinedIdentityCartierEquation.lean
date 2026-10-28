import RequestProject.Vasiu.RefinedTensorChartIdentityPullback
import RequestProject.Vasiu.OpenTensorChartCartierEquation
import RequestProject.Vasiu.OpenTensorChartParameterReadback
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! A supplied original saturated regular section equation remains the SAME
regular equation on a genuine affine chart of the arbitrary base change.
The target equation and chart are outputs, not assumptions. Producing the
original saturated cover over arbitrary S is a separate obligation. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.IdentityChart
variable {X S T : Scheme.{u}}

theorem exists_refined_identity_cartierEquation
    (p : X ⟶ S) [IsSeparated p] (e : S ⟶ X) (he : e ≫ p = 𝟙 S)
    (g : T ⟶ S) (U : X.affineOpens) (V : S.affineOpens) (W : T.affineOpens)
    (hUV : U.1 ≤ p ⁻¹ᵁ V.1) (hWV : W.1 ≤ g ⁻¹ᵁ V.1)
    (hpre : e ⁻¹ᵁ U.1 = V.1)
    (t : Γ(X,U.1)) (ht : t ∈ nonZeroDivisors Γ(X,U.1))
    (hI : e.ker.ideal U = Ideal.span {t}) :
    ∃ (O : (pullback p g).affineOpens)
      (hO : O.1 ≤ (pullback.fst p g) ⁻¹ᵁ U.1),
      O.1 = (pullback.fst p g) ⁻¹ᵁ U.1 ⊓ (pullback.snd p g) ⁻¹ᵁ W.1 ∧
      ((pullback.fst p g).appLE U.1 O.1 hO).hom t ∈
        nonZeroDivisors Γ(pullback p g,O.1) ∧
      (originalSectionBaseChange p e he g).ker.ideal O =
        Ideal.span {((pullback.fst p g).appLE U.1 O.1 hO).hom t} := by
  letI := coefficientAlgebra p U V hUV
  letI := coefficientAlgebra g W V hWV
  letI : IsClosedImmersion (e ≫ p) := by rw [he]; infer_instance
  letI : IsClosedImmersion e := IsClosedImmersion.of_comp e p
  let eT := originalSectionBaseChange p e he g
  letI : IsClosedImmersion (eT ≫ pullback.snd p g) := by
    have hh : eT ≫ pullback.snd p g = 𝟙 T := by
      simp only [eT, originalSectionBaseChange, pullback.lift_snd]
    rw [hh]
    infer_instance
  letI : IsClosedImmersion eT := IsClosedImmersion.of_comp eT (pullback.snd p g)
  obtain ⟨k,hk,hk₁,hk₂,hrange,hs,hcart⟩ :=
    exists_refined_tensorChart_identityPullback p e he g U V W hUV hWV hpre
  letI := hk
  let O : (pullback p g).affineOpens :=
    ⟨k ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion k⟩
  have hOeq : O.1 = (pullback.fst p g) ⁻¹ᵁ U.1 ⊓ (pullback.snd p g) ⁻¹ᵁ W.1 := by
    exact (Scheme.Hom.image_top_eq_opensRange k).trans hrange
  have hO : O.1 ≤ (pullback.fst p g) ⁻¹ᵁ U.1 := hOeq.le.trans inf_le_left
  let σ := augmentation p e he U V hUV hpre
  have hσ : RingHom.ker σ.toRingHom = Ideal.span {t} :=
    (augmentation_ker p e he U V hUV hpre).trans hI
  have ht' := baseChangedParameter_mem_nonZeroDivisors (D := Γ(T,W.1)) σ ht hσ
  have hker := baseChangedPrincipalAugmentation_ker (D := Γ(T,W.1)) σ ht hσ
  have hread := openTensorChart_parameter_readback (pullback.fst p g) k U
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      Γ(X,U.1) →ₐ[Γ(S,V.1)] Γ(T,W.1) ⊗[Γ(S,V.1)] Γ(X,U.1)).toRingHom)
    hO hk₁ t
  have hout := openTensorChart_cartierEquation
    (CommRingCat.ofHom (baseChangedPrincipalAugmentation (D := Γ(T,W.1)) σ).toRingHom)
    eT k W.2.fromSpec hcart
    (1 ⊗ₜ[Γ(S,V.1)] t) ht' hker
    (((pullback.fst p g).appLE U.1 O.1 hO).hom t) hread
  exact ⟨O,hO,hOeq,hout⟩
end VasiuICM.IdentityChart
#print axioms VasiuICM.IdentityChart.exists_refined_identity_cartierEquation
