-- ONE initial geometric neighborhood and ONE
-- common product-basic shrinking carry both low-order quotient bases AND
-- the actual constant-section normalization, without mixing existential opens.
import RequestProject.Vasiu.OriginalLowOrderQuotientCommonBasis
import RequestProject.Vasiu.OriginalDivisorOrderQuotientProjective
import RequestProject.Vasiu.LocalizedPositiveProjectiveComparison
import RequestProject.Vasiu.OriginalOrderOneRelativeConstants
import RequestProject.Vasiu.OriginalOrderOneConstantsBaseChange

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

theorem exists_localized_lowOrder_quotient_bases_and_constants
    (s : Spec (.of R)) :
    ∃ (V : (Spec (.of R)).affineOpens) (hs : s ∈ V.1),
      ∃ r : Γ(V.1,⊤), (⟨s,hs⟩ : V.1.toScheme) ∈ V.1.toScheme.basicOpen r ∧
        let C := (A.baseChange V.1.ι).baseChange (V.1.toScheme.basicOpen r).ι
        Function.Bijective (C.identityDivisorBaseConstants 1 ⊤) ∧
        Nonempty (Module.Basis (Fin 1) Γ(V.1.toScheme.basicOpen r,⊤)
          (C.identityDivisorPositiveOrderQuotient (Nat.zero_le 1))) ∧
        Nonempty (Module.Basis (Fin 1) Γ(V.1.toScheme.basicOpen r,⊤)
          (C.identityDivisorPositiveOrderQuotient (Nat.le_succ 1))) := by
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
  have hq (m n : ℕ) (h : m ≤ n) :
      Module.Finite Γ(V.1,⊤) (B.identityDivisorPositiveOrderQuotient h) ∧
      Module.Projective Γ(V.1,⊤) (B.identityDivisorPositiveOrderQuotient h) ∧
      ∀ p : PrimeSpectrum Γ(V.1,⊤),
        Module.rankAtStalk (B.identityDivisorPositiveOrderQuotient h) p = n-m := by
    letI := (hdata m).2.2.1
    letI := (hdata n).2.2.1
    letI := (hdata n).1
    have hp := B.identityDivisorBaseOrderMap_quotient_finite_projective h
      (fun K _ g => ⟨(hdata m).2.2.2 (Spec (.of K)) g,
        (hdata n).2.2.2 (Spec (.of K)) g⟩)
    letI := hp.1
    letI := hp.2.2
    refine ⟨hp.1,hp.2.2,?_⟩
    intro p
    let g := affineCoefficientSpecMap V.1.toScheme (CommRingCat.ofHom
      (algebraMap Γ(V.1,⊤) p.asIdeal.ResidueField))
    exact B.identityDivisor_order_quotient_rankAtStalk h p
      ((hdata m).2.2.2 (Spec (.of p.asIdeal.ResidueField)) g)
      ((hdata n).2.2.2 (Spec (.of p.asIdeal.ResidueField)) g)
  have hp12 := hq 0 1 (Nat.zero_le 1)
  have hp23 := hq 1 2 (Nat.le_succ 1)
  letI := hp12.1
  letI := hp12.2.1
  letI := hp23.1
  letI := hp23.2.1
  let x : V.1.toScheme := ⟨s,hs⟩
  obtain ⟨r,hr,br12,br23⟩ := B.exists_identityDivisor_lowOrder_quotient_common_basicOpen_basis
    x (hp12.2.2 (V.1.toScheme.toSpecΓ.base x))
    (hp23.2.2 (V.1.toScheme.toSpecΓ.base x))
    (fun r => ⟨(hdata 0).2.2.2 _ (V.1.toScheme.basicOpen r).ι,
      (hdata 1).2.2.2 _ (V.1.toScheme.basicOpen r).ι,
      (hdata 2).2.2.2 _ (V.1.toScheme.basicOpen r).ι⟩)
  letI := (hdata 0).1
  letI := (hdata 0).2.2.1
  have hc := B.identityDivisor_orderOne_relative_constants_bijective
    (fun K _ g => (hdata 0).2.2.2 (Spec (.of K)) g)
  have hc' := B.identityDivisor_orderOne_constants_bijective_of_baseChange
    (V.1.toScheme.basicOpen r).ι hc ((hdata 0).2.2.2 _ (V.1.toScheme.basicOpen r).ι)
  exact ⟨V,hs,r,hr,hc',br12,br23⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_lowOrder_quotient_bases_and_constants
