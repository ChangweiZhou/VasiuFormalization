import RequestProject.Vasiu.RefinedTensorChartSectionSquare
import RequestProject.Vasiu.SplitSectionCartesianSquare

/-! Actual tensor-chart square with the original base-changed section is
cartesian. No cartesian or target ideal equation hypothesis is supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.IdentityChart
variable {X S T : Scheme.{u}}

theorem exists_refined_tensorChart_identityPullback
    (p : X ⟶ S) (e : S ⟶ X) (he : e ≫ p = 𝟙 S) (g : T ⟶ S)
    (U : X.affineOpens) (V : S.affineOpens) (W : T.affineOpens)
    (hUV : U.1 ≤ p ⁻¹ᵁ V.1) (hWV : W.1 ≤ g ⁻¹ᵁ V.1)
    (hpre : e ⁻¹ᵁ U.1 = V.1) :
    letI := coefficientAlgebra p U V hUV
    letI := coefficientAlgebra g W V hWV
    ∃ (k : Spec (.of (Γ(T,W.1) ⊗[Γ(S,V.1)] Γ(X,U.1))) ⟶ pullback p g)
      (hk : IsOpenImmersion k),
      letI := hk
      k ≫ pullback.fst p g =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : Γ(X,U.1) →ₐ[Γ(S,V.1)]
            Γ(T,W.1) ⊗[Γ(S,V.1)] Γ(X,U.1)).toRingHom) ≫ U.2.fromSpec ∧
      k ≫ pullback.snd p g =
        Spec.map (CommRingCat.ofHom
          (algebraMap Γ(T,W.1) (Γ(T,W.1) ⊗[Γ(S,V.1)] Γ(X,U.1)))) ≫ W.2.fromSpec ∧
      k.opensRange = (pullback.fst p g) ⁻¹ᵁ U.1 ⊓ (pullback.snd p g) ⁻¹ᵁ W.1 ∧
      Spec.map (CommRingCat.ofHom
        (baseChangedPrincipalAugmentation (D := Γ(T,W.1))
          (augmentation p e he U V hUV hpre)).toRingHom) ≫ k =
        W.2.fromSpec ≫ originalSectionBaseChange p e he g ∧
      IsPullback
        (Spec.map (CommRingCat.ofHom
          (baseChangedPrincipalAugmentation (D := Γ(T,W.1))
            (augmentation p e he U V hUV hpre)).toRingHom))
        W.2.fromSpec k (originalSectionBaseChange p e he g) := by
  letI := coefficientAlgebra p U V hUV
  letI := coefficientAlgebra g W V hWV
  obtain ⟨k,hk,hk₁,hk₂,hrange,hs⟩ :=
    exists_refined_tensorChart_sectionSquare p e he g U V W hUV hWV hpre
  letI := hk
  refine ⟨k,hk,hk₁,hk₂,hrange,hs,?_⟩
  let r := Spec.map (CommRingCat.ofHom
    (algebraMap Γ(T,W.1) (Γ(T,W.1) ⊗[Γ(S,V.1)] Γ(X,U.1))))
  apply splitSection_isPullback _ r _ _ _ (pullback.snd p g) _ _ hk₂.symm hs
  · dsimp only [r]
    rw [← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom
      ((baseChangedPrincipalAugmentation (D := Γ(T,W.1))
        (augmentation p e he U V hUV hpre)).toRingHom.comp
        (algebraMap Γ(T,W.1) (Γ(T,W.1) ⊗[Γ(S,V.1)] Γ(X,U.1))))) = _
    rw [baseChangedPrincipalAugmentation_comp_left]
    exact Scheme.Spec.map_id _
  · simp only [originalSectionBaseChange, pullback.lift_snd]
end VasiuICM.IdentityChart
#print axioms VasiuICM.IdentityChart.exists_refined_tensorChart_identityPullback
