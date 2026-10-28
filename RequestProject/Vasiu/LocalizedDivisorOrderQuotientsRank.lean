-- ONE produced neighborhood carries all actual
-- positive-order H0 filtration quotients as finite projective modules of
-- their actual rank n-m, using the SAME geometric comparison neighborhood.
import RequestProject.Vasiu.OriginalDivisorOrderQuotientProjective
import RequestProject.Vasiu.LocalizedPositiveProjectiveComparison
import RequestProject.Vasiu.OriginalDivisorOrderQuotientTensorRank

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

theorem exists_localized_positive_order_quotients_projective_rank
    (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      let B := A.baseChange V.1.ι
      ∀ (m n : ℕ) (h : m ≤ n),
        let Q := Γ((pushforward B.hom).obj (B.identityDivisorModule (n+1)),⊤) ⧸
          LinearMap.range (B.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1))
        Module.Finite Γ(V.1,⊤) Q ∧ Module.FinitePresentation Γ(V.1,⊤) Q ∧
          Module.Projective Γ(V.1,⊤) Q ∧
          ∀ p : PrimeSpectrum Γ(V.1,⊤), Module.rankAtStalk Q p = n-m := by
  obtain ⟨V,hs,hdata⟩ := A.exists_localized_positive_projective_and_comparison s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : IsLocallyNoetherian V.1.toScheme :=
    isLocallyNoetherian_of_isOpenImmersion V.1.ι
  letI : IsNoetherianRing Γ(V.1,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top V.1.toScheme⟩
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  refine ⟨V,hs,?_⟩
  dsimp only
  intro m n h
  letI := (hdata m).2.2.1
  letI := (hdata n).2.2.1
  letI := (hdata n).1
  have hp := B.identityDivisorBaseOrderMap_quotient_finite_projective h
    (fun K _ g => ⟨(hdata m).2.2.2 (Spec (.of K)) g,
      (hdata n).2.2.2 (Spec (.of K)) g⟩)
  letI := hp.1
  letI := hp.2.2
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  intro p
  let g := affineCoefficientSpecMap V.1.toScheme (CommRingCat.ofHom
    (algebraMap Γ(V.1,⊤) p.asIdeal.ResidueField))
  exact B.identityDivisor_order_quotient_rankAtStalk h p
    ((hdata m).2.2.2 (Spec (.of p.asIdeal.ResidueField)) g)
    ((hdata n).2.2.2 (Spec (.of p.asIdeal.ResidueField)) g)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_positive_order_quotients_projective_rank
