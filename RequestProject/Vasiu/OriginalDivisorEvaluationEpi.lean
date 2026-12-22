import RequestProject.Vasiu.OriginalDivisorBasepointFreeCover
import RequestProject.Vasiu.TwoSectionFrameCoverEpi
import RequestProject.Vasiu.LocalizedNormalizedLowPoleBases

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace AlgebraicGeometry.Scheme.Modules

/-- The unit-sheaf morphism represented by a global section reads back its
literal restriction on every open, not just on top. -/
theorem globalSectionHomEquiv_app_one_on_open {X : Scheme.{u}} {M : X.Modules}
    (y : Γ(M,⊤)) (W : X.Opens) :
    Hom.app (globalSectionHomEquiv y) W (1 : Γ(X,W)) =
      M.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op y := by
  have hh := ConcreteCategory.congr_hom
    ((Hom.mapPresheaf (globalSectionHomEquiv y)).naturality
      (homOfLE (show W ≤ ⊤ from le_top)).op) (1 : Γ(X,⊤))
  change Hom.app (globalSectionHomEquiv y) W
      (X.presheaf.map (homOfLE le_top).op (1 : Γ(X,⊤))) =
    M.presheaf.map (homOfLE le_top).op
      (Hom.app (globalSectionHomEquiv y) ⊤ (1 : Γ(X,⊤))) at hh
  simpa only [map_one,globalSectionHomEquiv_app_one] using! hh

end AlgebraicGeometry.Scheme.Modules
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Actual two-section evaluation is epi, from normalized leading coefficient.
This is sheaf generation, not a closed immersion or model isomorphism. -/
theorem identityDivisor_two_section_evaluation_epi
    (n : ℕ) (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (ξ : Γ((A.one.ker ^ n).toModules,U.1)) (hξ : IsFrameOn ξ U.1)
    (y : Γ(A.identityDivisorModule n,⊤))
    (hy : IdentityChart.augmentationRingHom A.one U ⟨⊤,isAffineOpen_top S⟩ hpre
      (A.identityDivisorFrameCoefficient n U.1 ξ
        ((A.identityDivisorModule n).presheaf.map (homOfLE le_top).op y)) = 1) :
    Epi (coprod.desc (A.unitToIdentityDivisor n) (globalSectionHomEquiv y)) := by
  obtain ⟨D,C,hDU,hDpre,hcover,hC,hyD,hunitC⟩ :=
    A.exists_identityDivisor_two_section_frame_cover n U hpre ξ hξ y hy
  let cover : Bool → A.carrier.Opens := fun b => if b then C else D.1
  have hc : iSup cover = ⊤ := by
    apply top_unique
    intro x _
    have hx : x ∈ D.1 ⊔ C := by rw [hcover]; trivial
    rcases hx with hx | hx
    · exact Opens.mem_iSup.mpr ⟨false,hx⟩
    · exact Opens.mem_iSup.mpr ⟨true,hx⟩
  apply epi_coprod_desc_of_two_sections_frame_cover
    (A.unitToIdentityDivisor n) (globalSectionHomEquiv y) cover hc
  intro b
  cases b
  · right
    change IsFrameOn (Hom.app (globalSectionHomEquiv y) D.1 (1 : Γ(A.carrier,D.1))) D.1
    rw [globalSectionHomEquiv_app_one_on_open]
    exact hyD
  · exact Or.inl hunitC

end VasiuICM.AbelianSchemeCore

namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- The same genuinely produced normalized x,y and low-pole bases give an
actual epi onto L3 on the localized original family. No supplied section or
projective model is an input. -/
theorem exists_localized_orderThree_evaluation_epi (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      let B := A.baseChange V.1.ι
      ∃ (x : Γ((pushforward B.hom).obj (B.identityDivisorModule 2),⊤))
        (y : Γ((pushforward B.hom).obj (B.identityDivisorModule 3),⊤)),
        HasPrescribedLowPoleBases B x y ∧
        Epi (coprod.desc (B.unitToIdentityDivisor 3)
          (globalSectionHomEquiv (y : Γ(B.identityDivisorModule 3,⊤)))) := by
  obtain ⟨V,hs,O,hpre,t,ht,hI,ξ,hξ,himage,hconst,hfiltration,x,y,hx,hy,hbases⟩ :=
    A.exists_localized_normalized_lowPole_bases s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  exact ⟨V,hs,x,y,hbases,
    B.identityDivisor_two_section_evaluation_epi 3 O hpre (ξ 3) (hξ 3) y hy⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_two_section_evaluation_epi
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_orderThree_evaluation_epi
