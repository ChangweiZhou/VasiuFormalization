import RequestProject.Vasiu.OriginalComplementNativeCubicChart
import RequestProject.Vasiu.OriginalIdentityComplementAffine
import RequestProject.Vasiu.OriginalGlobalProjComplementReadback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Closed immersion of the actual identity-complement chart of the same cubic map. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The SAME original cubic morphism restricts to a unique closed immersion
of its full identity complement into the literal zero-coordinate cubic chart.
Affineness, generation, and full-complement readback are produced internally. -/
theorem existsUnique_identityComplement_cubic_chart_closedImmersion
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : ∀ n, IsFrameOn (ξ n) U.1)
    (he : ∀ n, Hom.app (A.one.ker ^ n).toModulesι U.1 (ξ n) = t^n)
    (hconst : Function.Bijective (A.identityDivisorBaseConstants 1 ⊤))
    (hfil : HasNativeLeadingFiltration A U hpre ξ)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 2) x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 3) y = 1)
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hrel : A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6)
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (hφ : HasOrderThreeSupportedGlobalProjReadback A U.1 x y φ)
    (g : A.carrier ⟶ HomogeneousCubicScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6))
    (hg : g ≫ homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) = φ)
    (hover : φ ≫ threeProjectiveSpaceOverAffine S = A.hom) :
    ∃! γ : A.identityComplement.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing
        (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0)),
      IsClosedImmersion γ ∧ γ ≫ homogeneousCubicChartToScheme
        (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 =
        A.identityComplement.ι ≫ g := by
  let W := A.identityComplement
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  let M := A.identityDivisorModule 3
  let s := A.identityDivisorOrderThreeSections x y
  let η := Hom.app (A.unitToIdentityDivisor 3) W (1 : Γ(A.carrier,W))
  let hη := A.identityDivisor_unit_section_frame_off_identity 3 W (fun _ h => h)
  let a := framedThreeSectionCoordinates M s W η hη
  let hz := A.identityDivisor_offIdentity_native_cubic_vanishing W (fun _ h => h)
    x y a1 a2 a3 a4 a6 hrel
  letI : IsAffine W.toScheme := A.identityDivisor_orderThree_identityComplement_isAffineOpen
    U t hI (ξ 3) (hξ 3) (he 3) x y φ hφ F hF g hg hover
  have hgen := A.identityComplement_subring_eq_top U hpre t ht hI ξ hξ he
    hconst hfil x y hx hy
  obtain ⟨ha,hclosed⟩ := A.identityComplement_native_cubic_chart_closedImmersion
    x y hgen a1 a2 a3 a4 a6 hrel
  let ψ := homogeneousCoordinatesToCubicChart W.toScheme
    (W.ι ≫ A.hom).appTop.hom a 0 ha F hF hz
  obtain ⟨h0,hφC⟩ := A.identityDivisor_globalProj_identityComplement_readback U.1 x y φ hφ
  have hψ := native_cubic_chart_factor_eq_global_restriction A.hom M s W η hη h0
    φ hφC F hF hz ha
  have hfac : ψ ≫ homogeneousCubicChartToScheme F hF 0 = W.ι ≫ g := by
    apply (cancel_mono (homogeneousCubicSchemeι F hF)).mp
    rw [Category.assoc,homogeneousCubicChartToScheme_fac,Category.assoc,hg]
    exact hψ
  refine ⟨ψ,⟨hclosed,hfac⟩,?_⟩
  intro γ hγ
  exact (cancel_mono (homogeneousCubicChartToScheme F hF 0)).mp (hγ.2.trans hfac.symm)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.existsUnique_identityComplement_cubic_chart_closedImmersion
