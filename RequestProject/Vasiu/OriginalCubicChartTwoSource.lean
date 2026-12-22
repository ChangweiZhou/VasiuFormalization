import RequestProject.Vasiu.OriginalIdentityComplementAffine
import RequestProject.Vasiu.OriginalIdentityChartQuotient
import RequestProject.Vasiu.OriginalComplementChartCartesian

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The ENTIRE original identity lies in the genuine inverse image of chart2,
by the supported normalized-y chart, not by a chosen target point. -/
theorem identityDivisor_globalProj_preimage_two_contains_identity
    (U : A.carrier.Opens)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (hφ : HasOrderThreeSupportedGlobalProjReadback A U x y φ) :
    A.one ⁻¹ᵁ (φ ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)) (MvPolynomial.X (2 : Fin 3))) = ⊤ := by
  obtain ⟨D,C,hDU,hpre,hcover,hoff,hD,hC,h0,hφD,hφC⟩ := hφ
  let P := φ ⁻¹ᵁ Proj.basicOpen
    (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)) (MvPolynomial.X (2 : Fin 3))
  have hDP : D.1 ⊓ P = D.1 := by
    have him := D.1.ι.image_preimage_eq_opensRange_inf P
    rw [Scheme.Opens.opensRange_ι] at him
    rw [← him]
    change D.1.ι ''ᵁ (D.1.ι ⁻¹ᵁ (φ ⁻¹ᵁ _)) = _
    rw [← Scheme.Hom.comp_preimage,hφD,
      framedThreeSectionsLocalProj_preimage_basicOpen,
      framedThreeSectionCoordinates_normalized _ _ _ _ _ 2 rfl,
      Scheme.basicOpen_one,D.1.ι_image_top]
  apply top_unique
  intro s _
  have hs : s ∈ A.one ⁻¹ᵁ D.1 := by rw [hpre]; trivial
  exact (inf_eq_left.mp hDP) hs

variable [IsAffine S]

/-- Actual chart2 source kept as an open in the ORIGINAL carrier. Finiteness
of the same g makes this open affine; its literal identity ideal and structural
quotient are therefore available without any change of model. -/
theorem exists_identityDivisor_cubicChartTwo_source
    (U : A.carrier.Opens)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (hφ : HasOrderThreeSupportedGlobalProjReadback A U x y φ)
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (g : A.carrier ⟶ HomogeneousCubicScheme F hF) [IsFinite g]
    (hg : g ≫ homogeneousCubicSchemeι F hF = φ) :
    ∃ (U2 : A.carrier.affineOpens),
      U2.1 = g ⁻¹ᵁ (homogeneousCubicChartToScheme F hF 2).opensRange ∧
      A.one ⁻¹ᵁ U2.1 = ⊤ ∧
      ∃ γ2 : U2.1.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF 2)),
        γ2 ≫ homogeneousCubicChartToScheme F hF 2 = U2.1.ι ≫ g ∧
        IsPullback γ2 U2.1.ι (homogeneousCubicChartToScheme F hF 2) g ∧
        Function.Surjective ((Ideal.Quotient.mk (A.one.ker.ideal U2)).comp
          (A.hom.appLE ⊤ U2.1 (by simp)).hom) := by
  let W := (homogeneousCubicChartToScheme F hF 2).opensRange
  have hW : IsAffineOpen W := isAffineOpen_opensRange (homogeneousCubicChartToScheme F hF 2)
  let U2 : A.carrier.affineOpens := ⟨g ⁻¹ᵁ W,hW.preimage g⟩
  have hpre : A.one ⁻¹ᵁ U2.1 = ⊤ := by
    change A.one ⁻¹ᵁ (g ⁻¹ᵁ W) = ⊤
    dsimp only [W]
    rw [homogeneousCubicChartToScheme_opensRange,
      ← Scheme.Hom.comp_preimage g (homogeneousCubicSchemeι F hF),hg]
    exact A.identityDivisor_globalProj_preimage_two_contains_identity U x y φ hφ
  have hrange : Set.range (U2.1.ι ≫ g).base ⊆
      Set.range (homogeneousCubicChartToScheme F hF 2).base := by
    rintro _ ⟨a,rfl⟩
    exact a.property
  let γ2 := IsOpenImmersion.lift (homogeneousCubicChartToScheme F hF 2)
    (U2.1.ι ≫ g) hrange
  have hγ : γ2 ≫ homogeneousCubicChartToScheme F hF 2 = U2.1.ι ≫ g :=
    IsOpenImmersion.lift_fac _ _ _
  exact ⟨U2,rfl,hpre,γ2,hγ,
    isPullback_openChart_of_exact_preimage g (homogeneousCubicChartToScheme F hF 2)
      U2.1 γ2 hγ rfl,
    A.identityChart_structural_quotient_surjective U2 hpre⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_cubicChartTwo_source
