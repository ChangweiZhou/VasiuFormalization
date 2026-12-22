import RequestProject.Vasiu.OriginalSupportedGlobalProj
import RequestProject.Vasiu.OriginalIdentityComplementFractions
import RequestProject.Vasiu.GlobalCubicChartCover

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
  [SmoothOfRelativeDimension 1 A.hom]

/-- The supported global map has the canonical unit-frame readback on the
ENTIRE identity complement, not merely the initially chosen smaller chart. -/
theorem identityDivisor_globalProj_identityComplement_readback
    (U : A.carrier.Opens)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (hφ : HasOrderThreeSupportedGlobalProjReadback A U x y φ) :
    ∃ h0 : (A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op
        (A.identityDivisorOrderThreeSections x y 0) =
        Hom.app (A.unitToIdentityDivisor 3) A.identityComplement
          (1 : Γ(A.carrier,A.identityComplement)),
      A.identityComplement.ι ≫ φ = framedThreeSectionsLocalProj A.hom
        (A.identityDivisorModule 3) (A.identityDivisorOrderThreeSections x y)
        A.identityComplement _
        (A.identityDivisor_unit_section_frame_off_identity 3 A.identityComplement
          (fun _ h => h)) 0 h0 := by
  let M := A.identityDivisorModule 3
  let s := A.identityDivisorOrderThreeSections x y
  let W := A.identityComplement
  have hW := A.identityDivisor_unit_section_frame_off_identity 3 W (fun _ h => h)
  have h0W : M.presheaf.map (homOfLE le_top).op (s 0) =
      Hom.app (A.unitToIdentityDivisor 3) W (1 : Γ(A.carrier,W)) := by
    simpa only [s,identityDivisorOrderThreeSections,if_pos rfl] using!
      A.identityDivisor_unit_global_restrict 3 W
  let φW := framedThreeSectionsLocalProj A.hom M s W _ hW 0 h0W
  obtain ⟨D,C,hDU,hpre,hcover,hoff,hD,hC,h0,hφD,hφC⟩ := hφ
  let φD := framedThreeSectionsLocalProj A.hom M s D.1 _ hD 2 rfl
  let φC := framedThreeSectionsLocalProj A.hom M s C _ hC 0 h0
  have hCW : C ≤ W := fun p hp => hoff p hp
  have hcoverW : D.1 ⊔ W = ⊤ := top_unique (hcover ▸ sup_le_sup_left hCW D.1)
  have hDW := framedThreeSectionsLocalProj_overlap A.hom M s D.1 W (D.1 ⊓ W)
    inf_le_left inf_le_right _ _ hD hW 2 0 rfl h0W
  obtain ⟨ψ,hψ,huniqueW⟩ := existsUnique_scheme_morphism_of_two_open_cover
    D.1 W hcoverW φD φW hDW
  have hψC : C.ι ≫ ψ = φC := by
    calc
      C.ι ≫ ψ = A.carrier.homOfLE hCW ≫ (W.ι ≫ ψ) := by simp
      _ = A.carrier.homOfLE hCW ≫ φW := by rw [hψ.2]
      _ = φC := by
        have hh := framedThreeSectionsLocalProj_overlap A.hom M s W C C
          hCW le_rfl _ _ hW hC 0 0 h0W h0
        simpa using! hh
  have hDC := framedThreeSectionsLocalProj_overlap A.hom M s D.1 C (D.1 ⊓ C)
    inf_le_left inf_le_right _ _ hD hC 2 0 rfl h0
  obtain ⟨χ,hχ,hunique⟩ := existsUnique_scheme_morphism_of_two_open_cover
    D.1 C hcover φD φC hDC
  have heq : φ = ψ := (hunique φ ⟨hφD,hφC⟩).trans
    (hunique ψ ⟨hψ.1,hψC⟩).symm
  refine ⟨h0W,?_⟩
  rw [heq]
  exact hψ.2

/-- The actual cubic quotient chart receives the full canonical complement
by its genuine cartesian square. This is the SAME original factor g. -/
theorem exists_identityComplement_cubicChart_lift
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (g : A.carrier ⟶ HomogeneousCubicScheme F hF)
    (hpre : g ⁻¹ᵁ (homogeneousCubicSchemeι F hF ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
        (MvPolynomial.X (0 : Fin 3))) = A.identityComplement) :
    ∃ γ : A.identityComplement.toScheme ⟶
        Spec (.of (HomogeneousCubicChartRing F hF 0)),
      γ ≫ homogeneousCubicChartToScheme F hF 0 = A.identityComplement.ι ≫ g := by
  have hle : A.identityComplement ≤ g ⁻¹ᵁ
      (homogeneousCubicChartToScheme F hF 0).opensRange := by
    rw [homogeneousCubicChartToScheme_opensRange,hpre]
  let h := A.identityComplement.ι ≫ g
  have hrange : Set.range h.base ⊆ Set.range (homogeneousCubicChartToScheme F hF 0).base := by
    rintro _ ⟨a,rfl⟩
    exact hle a.property
  exact ⟨IsOpenImmersion.lift (homogeneousCubicChartToScheme F hF 0) h hrange,
    IsOpenImmersion.lift_fac _ _ _⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_globalProj_identityComplement_readback
#print axioms VasiuICM.AbelianSchemeCore.exists_identityComplement_cubicChart_lift
