import RequestProject.Vasiu.RefinedTensorChartOpenEmbedding
import RequestProject.Vasiu.SplitAugmentationTensorChart

/-! The actual refined tensor chart carries the base-changed ORIGINAL section.
All coefficient maps are original appLE maps. No global cover or final divisor
comparison is used. The base S and target T remain arbitrary schemes. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.IdentityChart
variable {X S T : Scheme.{u}}

def originalSectionBaseChange (p : X ⟶ S) (e : S ⟶ X)
    (he : e ≫ p = 𝟙 S) (g : T ⟶ S) : T ⟶ pullback p g :=
  pullback.lift (g ≫ e) (𝟙 T) (by simp only [Category.assoc, he, Category.comp_id,
    Category.id_comp])

theorem exists_refined_tensorChart_sectionSquare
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
        W.2.fromSpec ≫ originalSectionBaseChange p e he g := by
  letI := coefficientAlgebra p U V hUV
  letI := coefficientAlgebra g W V hWV
  obtain ⟨k,hk,hk₁,hk₂,hrange⟩ :=
    exists_refined_tensorChart_openEmbedding p g U V W hUV hWV
  letI := hk
  refine ⟨k,hk,hk₁,hk₂,hrange,?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, hk₁]
    simp only [originalSectionBaseChange, Category.assoc, pullback.lift_fst]
    rw [← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom
      ((baseChangedPrincipalAugmentation (D := Γ(T,W.1))
        (augmentation p e he U V hUV hpre)).toRingHom.comp
        (Algebra.TensorProduct.includeRight : Γ(X,U.1) →ₐ[Γ(S,V.1)]
          Γ(T,W.1) ⊗[Γ(S,V.1)] Γ(X,U.1)).toRingHom)) ≫ U.2.fromSpec = _
    rw [baseChangedPrincipalAugmentation_comp_right]
    change Spec.map (CommRingCat.ofHom
      (augmentation p e he U V hUV hpre).toRingHom ≫
      CommRingCat.ofHom (algebraMap Γ(S,V.1) Γ(T,W.1))) ≫ U.2.fromSpec = _
    rw [Spec.map_comp, Category.assoc, augmentation_Spec_fromSpec]
    rw [← Category.assoc]
    exact (congrArg (fun a => a ≫ e)
      (structureMap_Spec_fromSpec g W V hWV)).trans (Category.assoc _ _ _)
  · rw [Category.assoc, hk₂]
    simp only [originalSectionBaseChange, Category.assoc, pullback.lift_snd,
      Category.comp_id]
    rw [← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom
      ((baseChangedPrincipalAugmentation (D := Γ(T,W.1))
        (augmentation p e he U V hUV hpre)).toRingHom.comp
        (algebraMap Γ(T,W.1) (Γ(T,W.1) ⊗[Γ(S,V.1)] Γ(X,U.1))))) ≫
        W.2.fromSpec = W.2.fromSpec
    rw [baseChangedPrincipalAugmentation_comp_left]
    change Spec.map (𝟙 (CommRingCat.of Γ(T,W.1))) ≫ W.2.fromSpec = W.2.fromSpec
    have hid : Spec.map (𝟙 (CommRingCat.of Γ(T,W.1))) =
        𝟙 (Spec (CommRingCat.of Γ(T,W.1))) := Scheme.Spec.map_id _
    rw [hid, Category.id_comp]
end VasiuICM.IdentityChart
#print axioms VasiuICM.IdentityChart.exists_refined_tensorChart_sectionSquare
