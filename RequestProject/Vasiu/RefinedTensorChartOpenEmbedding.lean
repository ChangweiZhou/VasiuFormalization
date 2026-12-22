import RequestProject.Vasiu.IdentityChartSpecSquares
import RequestProject.Vasiu.PullbackOpenChartRange

/-! An actual tensor chart inside the entire original pullback, over arbitrary
schemes S and T. The chosen affine U,V,W have their literal appLE coefficient
maps; the chart image is exactly fst-preimage(U) intersect snd-preimage(W).
No affine-preimage, covering, or family-comparison hypothesis is introduced. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.IdentityChart
variable {X S T : Scheme.{u}}

theorem exists_refined_tensorChart_openEmbedding
    (p : X ⟶ S) (g : T ⟶ S)
    (U : X.affineOpens) (V : S.affineOpens) (W : T.affineOpens)
    (hUV : U.1 ≤ p ⁻¹ᵁ V.1) (hWV : W.1 ≤ g ⁻¹ᵁ V.1) :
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
      k.opensRange = (pullback.fst p g) ⁻¹ᵁ U.1 ⊓ (pullback.snd p g) ⁻¹ᵁ W.1 := by
  letI := coefficientAlgebra p U V hUV
  letI := coefficientAlgebra g W V hWV
  let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(S,V.1) Γ(X,U.1)))
  let h := Spec.map (CommRingCat.ofHom (algebraMap Γ(S,V.1) Γ(T,W.1)))
  have ef : f ≫ V.2.fromSpec = U.2.fromSpec ≫ p :=
    structureMap_Spec_fromSpec p U V hUV
  have eh : h ≫ V.2.fromSpec = W.2.fromSpec ≫ g :=
    structureMap_Spec_fromSpec g W V hWV
  let m := pullback.map f h p g U.2.fromSpec W.2.fromSpec V.2.fromSpec ef eh
  let E : Spec (.of (Γ(T,W.1) ⊗[Γ(S,V.1)] Γ(X,U.1))) ≅ pullback f h :=
    (pullbackSpecIso Γ(S,V.1) Γ(T,W.1) Γ(X,U.1)).symm ≪≫ pullbackSymmetry h f
  let k := E.hom ≫ m
  have hk : IsOpenImmersion k := by dsimp [k,m]; infer_instance
  refine ⟨k,hk,?_,?_,?_⟩
  · dsimp only [k,m,E,Iso.trans_hom,Iso.symm_hom]
    simp only [Category.assoc, pullback.lift_fst,
      pullbackSymmetry_hom_comp_fst_assoc]
    dsimp only [f,h]
    rw [pullbackSpecIso_inv_snd_assoc]
    rfl
  · dsimp only [k,m,E,Iso.trans_hom,Iso.symm_hom]
    simp only [Category.assoc, pullback.lift_snd,
      pullbackSymmetry_hom_comp_snd_assoc]
    dsimp only [f,h]
    rw [pullbackSpecIso_inv_fst'_assoc]
  · change (E.hom ≫ m).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    simpa only [m, U.2.opensRange_fromSpec, W.2.opensRange_fromSpec] using!
      pullbackOpenChart_opensRange f h p g U.2.fromSpec W.2.fromSpec V.2.fromSpec ef eh
end VasiuICM.IdentityChart
#print axioms VasiuICM.IdentityChart.exists_refined_tensorChart_openEmbedding
