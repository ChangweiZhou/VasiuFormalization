import RequestProject.Vasiu.ProjectiveThickeningChartsAffineQuotient
import RequestProject.Vasiu.OriginalAffineDifferentialCoordinate
import RequestProject.Vasiu.PullbackOpenChartRange

/-! The original affine open U pulls back to the actual coefficient-quotient
chart inside the whole original family. The open immersion, its exact range
and its original first projection are all constructed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] {X : Scheme.{u}}

theorem exists_originalAffine_coefficientQuotient_chart
    (p : X ⟶ Spec (.of R)) (U : X.affineOpens) (I : Ideal R) :
    letI := p.sectionsAlgebra U.1
    ∃ k : Spec (.of (Γ(X,U.1) ⧸ I.map (algebraMap R Γ(X,U.1)))) ⟶
        pullback p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))),
      ∃ hk : IsOpenImmersion k,
      letI := hk
      k ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (I.map (algebraMap R Γ(X,U.1))))) ≫ U.2.fromSpec ∧
      k.opensRange = pullback.fst p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ⁻¹ᵁ U.1 := by
  letI := p.sectionsAlgebra U.1
  let a := Spec.map (CommRingCat.ofHom (algebraMap R Γ(X,U.1)))
  let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have ha : a ≫ 𝟙 _ = U.2.fromSpec ≫ p := by
    rw [Category.comp_id]
    exact originalAffine_structural_eq p U.1 U.2
  have hg : g ≫ 𝟙 _ = 𝟙 _ ≫ g := by simp
  let m := pullback.map a g p g U.2.fromSpec (𝟙 _) (𝟙 _) ha hg
  let E := affineCoefficientQuotientPullbackIso R Γ(X,U.1) I
  let k := E.inv ≫ m
  have hk : IsOpenImmersion k := by dsimp only [k,m]; infer_instance
  refine ⟨k,hk,?_,?_⟩
  · change (E.inv ≫ m) ≫ pullback.fst _ _ = _
    rw [Category.assoc]
    dsimp only [m,pullback.map]
    rw [pullback.lift_fst,← Category.assoc]
    exact congrArg (fun f => f ≫ U.2.fromSpec)
      (affineCoefficientQuotientPullbackIso_inv_fst R Γ(X,U.1) I)
  · change (E.inv ≫ m).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    have hr := pullbackOpenChart_opensRange a g p g U.2.fromSpec (𝟙 _) (𝟙 _) ha hg
    simpa only [m,U.2.opensRange_fromSpec,Scheme.Hom.opensRange_of_isIso,
      Scheme.Hom.preimage_top,inf_top_eq] using hr

end VasiuICM
#print axioms VasiuICM.exists_originalAffine_coefficientQuotient_chart
