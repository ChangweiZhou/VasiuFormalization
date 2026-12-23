import RequestProject.Vasiu.CubicChartZeroSurjectivity
import RequestProject.Vasiu.NativeProjCubicChartFactorization
import RequestProject.Vasiu.GlobalHomogeneousCubicScheme

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Transport only the actual function-ring generation statement. -/
theorem subring_generation_transport
    {R : Type u} {C : Type v} {D : Type w} [CommRing R] [CommRing C] [CommRing D]
    (ρ : R →+* C) (σ : C →+* D) (hσ : Function.Surjective σ) (x y : C)
    (hgen : ∀ T : Subring C, (∀ r, ρ r ∈ T) → x ∈ T → y ∈ T → T = ⊤) :
    ∀ T : Subring D, (∀ r, σ (ρ r) ∈ T) → σ x ∈ T → σ y ∈ T → T = ⊤ := by
  intro T hs hx hy
  have hT : T.comap σ = ⊤ := hgen (T.comap σ) hs hx hy
  apply top_unique
  intro z _
  obtain ⟨c,rfl⟩ := hσ z
  change c ∈ T.comap σ
  rw [hT]
  trivial

namespace AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Exact native open-scheme coordinates of the SAME sections, in canonical
unit frames. Proof extracted from the accepted cubic-vanishing calculation. -/
theorem identityDivisor_offIdentity_native_coordinates
    (W : A.carrier.Opens) (hW : ∀ p ∈ W, p ∉ Set.range A.one.base)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤)) :
    framedThreeSectionCoordinates (A.identityDivisorModule 3)
      (A.identityDivisorOrderThreeSections x y) W
      (Hom.app (A.unitToIdentityDivisor 3) W (1 : Γ(A.carrier,W)))
      (A.identityDivisor_unit_section_frame_off_identity 3 W hW) =
    fun i => (openRestrictionCoefficientIso W).inv.hom
      (![1,A.identityDivisorOffIdentityCoordinate 2 W hW x,
          A.identityDivisorOffIdentityCoordinate 3 W hW y] i) := by
  let η (n : ℕ) := Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W))
  let hη (n : ℕ) := A.identityDivisor_unit_section_frame_off_identity n W hW
  let s := A.identityDivisorOrderThreeSections x y
  have h0 : (A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op (s 0) = η 3 := by
    simpa only [s,identityDivisorOrderThreeSections,if_pos rfl] using!
      A.identityDivisor_unit_global_restrict 3 W
  have h1 : (A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op (s 1) =
      Hom.app (A.identityDivisorOrderMap (show 2 ≤ 3 by decide)) W
        ((A.identityDivisorModule 2).presheaf.map (homOfLE le_top).op x) := by
    simpa only [s,identityDivisorOrderThreeSections,if_neg (by decide : (1 : Fin 3) ≠ 0),
      if_pos rfl] using! A.identityDivisorBaseOrderMap_restrict (show 2 ≤ 3 by decide) x W
  funext i
  fin_cases i
  · change framedThreeSectionCoordinates (A.identityDivisorModule 3) s W (η 3) (hη 3) 0 =
      (openRestrictionCoefficientIso W).inv.hom 1
    rw [map_one]
    exact framedThreeSectionCoordinates_normalized (A.identityDivisorModule 3) s W (η 3) (hη 3) 0 h0
  · change (openRestrictionCoefficientIso W).inv.hom
      ((frameSelfEquiv (η 3) (hη 3)).symm
        ((A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op (s 1))) = _
    rw [h1]
    exact congrArg (openRestrictionCoefficientIso W).inv.hom
      (A.identityDivisor_orderMap_unitFrame_coordinate (show 2 ≤ 3 by decide) W hW _)
  · rfl

/-- Once the canonical complement is affine, the explicit native quotient
chart factor is a closed immersion. hgen is supplied by the checked actual
identityComplement_subring_eq_top, retaining all original filtration data. -/
theorem identityComplement_native_cubic_chart_closedImmersion
    [IsAffine A.identityComplement.toScheme]
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hgen : ∀ T : Subring Γ(A.carrier,A.identityComplement),
      (∀ r, (A.hom.appLE ⊤ A.identityComplement (by simp)).hom r ∈ T) →
      A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x ∈ T →
      A.identityDivisorOffIdentityCoordinate 3 A.identityComplement (fun _ h => h) y ∈ T → T = ⊤)
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hrel : A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6) :
    let W := A.identityComplement
    let a := framedThreeSectionCoordinates (A.identityDivisorModule 3)
      (A.identityDivisorOrderThreeSections x y) W
      (Hom.app (A.unitToIdentityDivisor 3) W (1 : Γ(A.carrier,W)))
      (A.identityDivisor_unit_section_frame_off_identity 3 W (fun _ h => h))
    let hz := A.identityDivisor_offIdentity_native_cubic_vanishing W (fun _ h => h)
      x y a1 a2 a3 a4 a6 hrel
    ∃ ha : IsUnit (a 0),
      IsClosedImmersion (homogeneousCoordinatesToCubicChart W.toScheme
        (W.ι ≫ A.hom).appTop.hom a 0 ha
        (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) hz) := by
  dsimp only
  let W := A.identityComplement
  let σ := (openRestrictionCoefficientIso W).inv.hom
  let ρ := (A.hom.appLE ⊤ W (by simp)).hom
  have hc := A.identityDivisor_offIdentity_native_coordinates W (fun _ h => h) x y
  have hs : (W.ι ≫ A.hom).appTop.hom = σ.comp ρ :=
    congrArg (fun k => k.hom) (open_chart_structural_appTop A.hom W)
  have h0 : framedThreeSectionCoordinates (A.identityDivisorModule 3)
      (A.identityDivisorOrderThreeSections x y) W
      (Hom.app (A.unitToIdentityDivisor 3) W (1 : Γ(A.carrier,W)))
      (A.identityDivisor_unit_section_frame_off_identity 3 W (fun _ h => h)) 0 = 1 := by
    rw [hc]
    exact map_one σ
  have ha : IsUnit (framedThreeSectionCoordinates (A.identityDivisorModule 3)
      (A.identityDivisorOrderThreeSections x y) W
      (Hom.app (A.unitToIdentityDivisor 3) W (1 : Γ(A.carrier,W)))
      (A.identityDivisor_unit_section_frame_off_identity 3 W (fun _ h => h)) 0) := by
    rw [h0]
    exact isUnit_one
  refine ⟨ha, ?_⟩
  apply homogeneousCoordinatesToCubicChart_zero_closedImmersion
  · exact h0
  · intro T hscalar hxT hyT
    have hσ : Function.Surjective σ :=
      (openRestrictionCoefficientIso W).symm.commRingCatIsoToRingEquiv.surjective
    apply subring_generation_transport ρ σ hσ
      (A.identityDivisorOffIdentityCoordinate 2 W (fun _ h => h) x)
      (A.identityDivisorOffIdentityCoordinate 3 W (fun _ h => h) y) hgen T
    · intro r
      dsimp only [W] at hs
      simpa only [hs,RingHom.comp_apply] using! hscalar r
    · dsimp only [W] at hc
      simpa only [hc,Matrix.cons_val_one] using! hxT
    · dsimp only [W] at hc
      simpa only [hc,Matrix.cons_val_fin_one] using! hyT

end AbelianSchemeCore
end VasiuICM

namespace VasiuICM
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Literal readback to the SAME global φ whenever its normalized frame
restriction is known (including via the checked any-frame receiver). -/
theorem native_cubic_chart_factor_eq_global_restriction
    {S X : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    (W : X.Opens) (η : Γ(M,W)) (hη : IsFrameOn η W)
    (h0 : M.presheaf.map (homOfLE le_top).op (s 0) = η)
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (hφ : W.ι ≫ φ = framedThreeSectionsLocalProj p M s W η hη 0 h0)
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (hz : MvPolynomial.eval₂Hom (W.ι ≫ p).appTop.hom
      (framedThreeSectionCoordinates M s W η hη) F = 0)
    (ha : IsUnit (framedThreeSectionCoordinates M s W η hη 0)) :
    homogeneousCoordinatesToCubicChart W.toScheme (W.ι ≫ p).appTop.hom
        (framedThreeSectionCoordinates M s W η hη) 0 ha F hF hz ≫
      homogeneousCubicChartToBasicOpen F hF 0 ≫
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
          (MvPolynomial.X 0)).ι = W.ι ≫ φ := by
  rw [← Category.assoc,homogeneousCoordinatesToCubicChart_fac,hφ]
  exact (fromOfGlobalSections_eq_homogeneousCoordinatesToProjViaChart
    W.toScheme (W.ι ≫ p).appTop.hom (framedThreeSectionCoordinates M s W η hη)
    0 ha (threeCoordinates_map_irrelevant_eq_top (W.ι ≫ p).appTop.hom
      (framedThreeSectionCoordinates M s W η hη) 0
      (framedThreeSectionCoordinates_normalized M s W η hη 0 h0))).symm

end VasiuICM

namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Transfer the explicit chart closed immersion to the actual restriction
of the SAME global cubic factor. hψ is supplied by the preceding literal
normalized-frame readback, not an independently chosen global map. -/
theorem actual_cubic_chart_restriction_closedImmersion
    {R : Type u} [CommRing R] {X : Scheme.{u}} (W : X.Opens)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) R))
    (g : X ⟶ HomogeneousCubicScheme F hF)
    (hg : g ≫ homogeneousCubicSchemeι F hF = φ)
    (ψ γ : W.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF 0)))
    [IsClosedImmersion ψ]
    (hψ : ψ ≫ homogeneousCubicChartToBasicOpen F hF 0 ≫
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R)
        (MvPolynomial.X 0)).ι = W.ι ≫ φ)
    (hγ : γ ≫ homogeneousCubicChartToScheme F hF 0 = W.ι ≫ g) :
    IsClosedImmersion γ := by
  have he : γ = ψ := by
    apply (cancel_mono (homogeneousCubicChartToScheme F hF 0 ≫
      homogeneousCubicSchemeι F hF)).mp
    calc
      γ ≫ (homogeneousCubicChartToScheme F hF 0 ≫ homogeneousCubicSchemeι F hF) =
          W.ι ≫ φ := by rw [← Category.assoc,hγ,Category.assoc,hg]
      _ = ψ ≫ (homogeneousCubicChartToScheme F hF 0 ≫ homogeneousCubicSchemeι F hF) := by
        rw [homogeneousCubicChartToScheme_fac]
        exact hψ.symm
  rw [he]
  infer_instance

end VasiuICM

#print axioms VasiuICM.AbelianSchemeCore.identityComplement_native_cubic_chart_closedImmersion
#print axioms VasiuICM.actual_cubic_chart_restriction_closedImmersion
