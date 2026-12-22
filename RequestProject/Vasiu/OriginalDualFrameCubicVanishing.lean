import RequestProject.Vasiu.OriginalOrderThreeFrameCoordinates
import RequestProject.Vasiu.OriginalGlobalFilteredScalarRelation
import RequestProject.Vasiu.FilteredWeierstrassCubic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The real Cartier-chart coordinates satisfy the native polynomial
vanishing equation after exact open-scheme coefficient-ring transport. -/
theorem identityDivisor_dualFrame_cubic_vanishing_of_scalar_relation
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (ξ2 : Γ((A.one.ker ^ 2).toModules,U.1))
    (ξ3 : Γ((A.one.ker ^ 3).toModules,U.1)) (hξ3 : IsFrameOn ξ3 U.1)
    (he2 : Hom.app (A.one.ker ^ 2).toModulesι U.1 ξ2 = t^2)
    (he3 : Hom.app (A.one.ker ^ 3).toModulesι U.1 ξ3 = t^3)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hscalar :
      let ρ := (A.hom.appLE ⊤ U.1 (by simp)).hom
      let X := A.identityDivisorFrameCoefficient 2 U.1 ξ2
        ((A.identityDivisorModule 2).presheaf.map (homOfLE le_top).op x)
      let Y := A.identityDivisorFrameCoefficient 3 U.1 ξ3
        ((A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op y)
      Y^2 - X^3 = (((ρ a6 * t^6 + ρ a4 * (t^4 * X)) +
        ρ a3 * (t^3 * Y)) + ρ a2 * (t^2 * X^2)) + ρ a1 * (t * (X*Y))) :
    MvPolynomial.eval₂Hom (U.1.ι ≫ A.hom).appTop.hom
      (framedThreeSectionCoordinates (A.identityDivisorModule 3)
        (A.identityDivisorOrderThreeSections x y) U.1
        (dualFrame ξ3 hξ3) (isFrameOn_dualFrame ξ3 hξ3))
      (filteredWeierstrassCubic a1 a2 a3 a4 a6) = 0 := by
  let ρ := (A.hom.appLE ⊤ U.1 (by simp)).hom
  let σ := (openRestrictionCoefficientIso U.1).inv.hom
  let X := A.identityDivisorFrameCoefficient 2 U.1 ξ2
    ((A.identityDivisorModule 2).presheaf.map (homOfLE le_top).op x)
  let Y := A.identityDivisorFrameCoefficient 3 U.1 ξ3
    ((A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op y)
  have hr : Y*Y - X*(X*X) = ρ a6*t^6 + ρ a4*t^4*X + ρ a3*t^3*Y +
      ρ a2*t^2*(X*X) + ρ a1*t*(X*Y) := by
    simpa only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using! hscalar
  have hz := filteredWeierstrassCubic_eval_from_filtered_relation ρ a1 a2 a3 a4 a6 t X Y hr
  have hz' := congrArg σ hz
  rw [MvPolynomial.map_eval₂Hom,map_zero] at hz'
  have hs : (U.1.ι ≫ A.hom).appTop.hom = σ.comp ρ := by
    exact congrArg (fun k => k.hom) (open_chart_structural_appTop A.hom U.1)
  obtain ⟨h0,h1,h2⟩ := A.identityDivisor_orderThree_dualFrame_coordinates
    U t ξ2 ξ3 hξ3 he2 he3 x y
  have hc : framedThreeSectionCoordinates (A.identityDivisorModule 3)
      (A.identityDivisorOrderThreeSections x y) U.1
      (dualFrame ξ3 hξ3) (isFrameOn_dualFrame ξ3 hξ3) =
      (fun i => σ (![t^3,t*X,Y] i)) := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  rw [hs,hc]
  exact hz'

variable [IsAffine S] [SmoothOfRelativeDimension 1 A.hom]

/-- Coefficients are produced by the original filtered section relation, not
supplied as a cubic vanishing premise. The native chart equation is literal. -/
theorem exists_identityDivisor_dualFrame_cubic_vanishing
    (hconst : Function.Bijective (A.identityDivisorBaseConstants 1 ⊤))
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : (k : ℕ) → Γ((A.one.ker ^ k).toModules,U.1))
    (hξ : ∀ k, IsFrameOn (ξ k) U.1)
    (he : ∀ k, Hom.app (A.one.ker ^ k).toModulesι U.1 (ξ k) = t^k)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 2) x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 3) y = 1) :
    ∃ a1 a2 a3 a4 a6 : Γ(S,⊤),
      MvPolynomial.eval₂Hom (U.1.ι ≫ A.hom).appTop.hom
        (framedThreeSectionCoordinates (A.identityDivisorModule 3)
          (A.identityDivisorOrderThreeSections x y) U.1
          (dualFrame (ξ 3) (hξ 3)) (isFrameOn_dualFrame (ξ 3) (hξ 3)))
        (filteredWeierstrassCubic a1 a2 a3 a4 a6) = 0 := by
  obtain ⟨a1,a2,a3,a4,a6,hscalar⟩ :=
    A.exists_identityDivisor_global_filtered_scalar_relation
      hconst U hpre t ht hI ξ hξ he x y hx hy
  exact ⟨a1,a2,a3,a4,a6,
    A.identityDivisor_dualFrame_cubic_vanishing_of_scalar_relation
      U t (ξ 2) (ξ 3) (hξ 3) (he 2) (he 3) x y a1 a2 a3 a4 a6 hscalar⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_dualFrame_cubic_vanishing_of_scalar_relation
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_dualFrame_cubic_vanishing
