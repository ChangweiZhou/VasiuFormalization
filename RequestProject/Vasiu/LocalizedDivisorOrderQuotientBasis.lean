-- A genuine actual quotient basis near each
-- original point, retaining the same initial geometric comparison data.
import RequestProject.Vasiu.OriginalDivisorOrderQuotientOpenBasis
import RequestProject.Vasiu.OriginalDivisorOrderQuotientProjective
import RequestProject.Vasiu.LocalizedPositiveProjectiveComparison

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- For each fixed positive filtration step, a produced twice-open actual
family has a literal Fin(n-m) basis of its native H0 quotient. -/
theorem exists_localized_positive_order_quotient_basis
    (s : Spec (.of R)) (m n : ℕ) (h : m ≤ n) :
    ∃ (V : (Spec (.of R)).affineOpens) (hs : s ∈ V.1),
      ∃ r : Γ(V.1,⊤), (⟨s,hs⟩ : V.1.toScheme) ∈ V.1.toScheme.basicOpen r ∧
        let C := (A.baseChange V.1.ι).baseChange (V.1.toScheme.basicOpen r).ι
        Nonempty (Module.Basis (Fin (n-m)) Γ(V.1.toScheme.basicOpen r,⊤)
          (Γ((pushforward C.hom).obj (C.identityDivisorModule (n+1)),⊤) ⧸
            LinearMap.range (C.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1)))) := by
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
  letI := (hdata m).2.2.1
  letI := (hdata n).2.2.1
  letI := (hdata n).1
  have hp := B.identityDivisorBaseOrderMap_quotient_finite_projective h
    (fun K _ g => ⟨(hdata m).2.2.2 (Spec (.of K)) g,
      (hdata n).2.2.2 (Spec (.of K)) g⟩)
  letI := hp.1
  letI := hp.2.2
  let x : V.1.toScheme := ⟨s,hs⟩
  let p := V.1.toScheme.toSpecΓ.base x
  let g := affineCoefficientSpecMap V.1.toScheme (CommRingCat.ofHom
    (algebraMap Γ(V.1,⊤) p.asIdeal.ResidueField))
  have hrank := B.identityDivisor_order_quotient_rankAtStalk h p
    ((hdata m).2.2.2 (Spec (.of p.asIdeal.ResidueField)) g)
    ((hdata n).2.2.2 (Spec (.of p.asIdeal.ResidueField)) g)
  obtain ⟨r,hr,br⟩ := B.exists_identityDivisor_order_quotient_basicOpen_basis h x (n-m)
    hrank (fun r => ⟨(hdata m).2.2.2 _ (V.1.toScheme.basicOpen r).ι,
      (hdata n).2.2.2 _ (V.1.toScheme.basicOpen r).ι⟩)
  exact ⟨V,hs,r,hr,br⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_positive_order_quotient_basis
