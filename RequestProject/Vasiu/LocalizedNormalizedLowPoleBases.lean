import RequestProject.Vasiu.LocalizedNormalizedLeadingFiltration
import RequestProject.Vasiu.NormalizedLowPoleBasisData

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- On the SAME produced localization and SAME Cartier chart, choose actual
sections x of order two and y of order three with leading coefficient one.
The produced bases contain these exact sections, not different quotient lifts.
All ideal frames and the all-order leading filtration remain available. -/
theorem exists_localized_normalized_lowPole_bases (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      letI : IsAffine V.1.toScheme := V.2
      let B := A.baseChange V.1.ι
      ∃ (O : B.carrier.affineOpens) (hpre : B.one ⁻¹ᵁ O.1 = ⊤)
        (t : Γ(B.carrier,O.1)), t ∈ nonZeroDivisors Γ(B.carrier,O.1) ∧
        B.one.ker.ideal O = Ideal.span {t} ∧
        ∃ ξ : ∀ n : ℕ, Γ((B.one.ker ^ n).toModules,O.1),
          (∀ n, IsFrameOn (ξ n) O.1) ∧
          (∀ n, Hom.app (B.one.ker ^ n).toModulesι O.1 (ξ n) = t^n) ∧
          Function.Bijective (B.identityDivisorBaseConstants 1 ⊤) ∧
          HasNativeLeadingFiltration B O hpre ξ ∧
          ∃ (x : Γ((pushforward B.hom).obj (B.identityDivisorModule 2),⊤))
            (y : Γ((pushforward B.hom).obj (B.identityDivisorModule 3),⊤)),
            B.identityDivisorLeadingCoefficient 2 O ⟨⊤,isAffineOpen_top V.1.toScheme⟩
              le_top hpre (ξ 2) x = 1 ∧
            B.identityDivisorLeadingCoefficient 3 O ⟨⊤,isAffineOpen_top V.1.toScheme⟩
              le_top hpre (ξ 3) y = 1 ∧
            HasPrescribedLowPoleBases B x y := by
  classical
  obtain ⟨V,hs,O,hpre,t,ht,hI,ξ,hξ,hξimage,hconst,hcmp,hfiltration⟩ :=
    A.exists_localized_normalized_nativeLeadingFiltration s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  obtain ⟨x,hx⟩ := (hfiltration 1 (by omega)).1 1
  obtain ⟨y,hy⟩ := (hfiltration 2 (by omega)).1 1
  have hb : HasPrescribedLowPoleBases B x y :=
    B.exists_identityDivisor_normalized_lowPole_bases hconst O hpre t hI
      (ξ 1) (hξ 1) (ξ 2) (hξ 2) (ξ 3) (hξ 3)
      (hξimage 1) (hξimage 2) (hξimage 3) x y hx hy
  exact ⟨V,hs,O,hpre,t,ht,hI,ξ,hξ,hξimage,hconst,hfiltration,x,y,hx,hy,hb⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_normalized_lowPole_bases
