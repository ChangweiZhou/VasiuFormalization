import RequestProject.Vasiu.HomogeneousCubicChartFactorization
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import RequestProject.Vasiu.OriginalIdentityComplementGeneration

/-! Range argument for the literal degree-zero
chart map: no polynomial equivalence and no affine-source assumption here. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem homogeneousCoordinateAwayEvaluation_zero_surjective
    {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : Fin 3 → C) (ha : IsUnit (a 0)) (h0 : a 0 = 1)
    (hgen : ∀ T : Subring C, (∀ r, ρ r ∈ T) → a 1 ∈ T → a 2 ∈ T → T = ⊤) :
    Function.Surjective (homogeneousCoordinateAwayEvaluation ρ a 0 ha) := by
  let e := homogeneousCoordinateAwayEvaluation ρ a 0 ha
  apply RingHom.range_eq_top.mp
  apply hgen e.range
  · intro r
    let hp : MvPolynomial.C r ∈ MvPolynomial.homogeneousSubmodule (Fin 3) R
        (0 • (1 : ℕ)) := by simpa using! (MvPolynomial.isHomogeneous_C (σ := Fin 3) r)
    refine ⟨Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.isHomogeneous_X R 0) 0 (MvPolynomial.C r) hp, ?_⟩
    simpa only [e,h0,pow_zero,one_mul,MvPolynomial.eval₂Hom_C] using!
      homogeneousCoordinateAwayEvaluation_mk_spec ρ a 0 ha 0 (MvPolynomial.C r) hp
  · let hp : MvPolynomial.X (1 : Fin 3) ∈ MvPolynomial.homogeneousSubmodule (Fin 3) R
        (1 • (1 : ℕ)) := by simpa using! (MvPolynomial.isHomogeneous_X R (1 : Fin 3))
    refine ⟨Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.isHomogeneous_X R 0) 1 (MvPolynomial.X 1) hp, ?_⟩
    simpa only [e,h0,one_pow,one_mul,MvPolynomial.eval₂Hom_X'] using!
      homogeneousCoordinateAwayEvaluation_mk_spec ρ a 0 ha 1 (MvPolynomial.X 1) hp
  · let hp : MvPolynomial.X (2 : Fin 3) ∈ MvPolynomial.homogeneousSubmodule (Fin 3) R
        (1 • (1 : ℕ)) := by simpa using! (MvPolynomial.isHomogeneous_X R (2 : Fin 3))
    refine ⟨Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.isHomogeneous_X R 0) 1 (MvPolynomial.X 2) hp, ?_⟩
    simpa only [e,h0,one_pow,one_mul,MvPolynomial.eval₂Hom_X'] using!
      homogeneousCoordinateAwayEvaluation_mk_spec ρ a 0 ha 1 (MvPolynomial.X 2) hp

theorem homogeneousCubicChart_zero_lift_surjective
    {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : Fin 3 → C) (ha : IsUnit (a 0)) (h0 : a 0 = 1)
    (hgen : ∀ T : Subring C, (∀ r, ρ r ∈ T) → a 1 ∈ T → a 2 ∈ T → T = ⊤)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (hz : MvPolynomial.eval₂Hom ρ a F = 0) :
    Function.Surjective (Ideal.Quotient.lift (homogeneousCubicChartIdeal F hF 0)
      (homogeneousCoordinateAwayEvaluation ρ a 0 ha)
      (homogeneousCubicChartIdeal_le_evaluation_ker ρ a 0 ha F hF hz)) := by
  intro z
  obtain ⟨p,hp⟩ := homogeneousCoordinateAwayEvaluation_zero_surjective ρ a ha h0 hgen z
  exact ⟨Ideal.Quotient.mk _ p, hp⟩

/-- Only AFTER affineness of the actual source has been proved. -/
theorem homogeneousCoordinatesToCubicChart_zero_closedImmersion
    {R : Type u} [CommRing R] (X : Scheme.{u}) [IsAffine X]
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤))
    (ha : IsUnit (a 0)) (h0 : a 0 = 1)
    (hgen : ∀ T : Subring Γ(X,⊤),
      (∀ r, ρ r ∈ T) → a 1 ∈ T → a 2 ∈ T → T = ⊤)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (hz : MvPolynomial.eval₂Hom ρ a F = 0) :
    IsClosedImmersion (homogeneousCoordinatesToCubicChart X ρ a 0 ha F hF hz) := by
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.lift (homogeneousCubicChartIdeal F hF 0)
        (homogeneousCoordinateAwayEvaluation ρ a 0 ha)
        (homogeneousCubicChartIdeal_le_evaluation_ker ρ a 0 ha F hF hz)))) :=
    IsClosedImmersion.spec_of_surjective _
      (homogeneousCubicChart_zero_lift_surjective ρ a ha h0 hgen F hF hz)
  unfold homogeneousCoordinatesToCubicChart
  infer_instance

end VasiuICM

namespace VasiuICM.AbelianSchemeCore
attribute [local instance] MvPolynomial.gradedAlgebra
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Raw Γ(carrier,C) chart-zero evaluation; no σ transport or affineness. -/
theorem identityComplement_raw_cubic_vanishing
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hrel : A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6) :
    MvPolynomial.eval₂Hom (A.hom.appLE ⊤ A.identityComplement (by simp)).hom
      ![1,A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x,
          A.identityDivisorOffIdentityCoordinate 3 A.identityComplement (fun _ h => h) y]
      (filteredWeierstrassCubic a1 a2 a3 a4 a6) = 0 := by
  let ρ := (A.hom.appLE ⊤ A.identityComplement (by simp)).hom
  let X := A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x
  let Y := A.identityDivisorOffIdentityCoordinate 3 A.identityComplement (fun _ h => h) y
  have hs := A.identityDivisor_filtered_scalar_relation_off_identity
    A.identityComplement (fun _ h => h) x y a1 a2 a3 a4 a6 hrel
  have hr : Y*Y-X*(X*X) = ρ a6*1^6 + ρ a4*1^4*X + ρ a3*1^3*Y +
      ρ a2*1^2*(X*X) + ρ a1*1*(X*Y) := by
    simpa only [X,Y,identityDivisorOffIdentityCoordinate,ρ,pow_succ,pow_zero,
      mul_one,one_mul,mul_assoc] using hs
  simpa only [one_pow,one_mul] using!
    filteredWeierstrassCubic_eval_from_filtered_relation ρ a1 a2 a3 a4 a6 1 X Y hr

/-- Surjectivity of the literal quotient ring map, obtained from the original
bounded-pole and normalized leading-filtration generator theorem. -/
theorem identityComplement_raw_cubic_quotient_surjective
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
    (hrel : A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6) :
    let ρ := (A.hom.appLE ⊤ A.identityComplement (by simp)).hom
    let a : Fin 3 → Γ(A.carrier,A.identityComplement) :=
      ![1,A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x,
          A.identityDivisorOffIdentityCoordinate 3 A.identityComplement (fun _ h => h) y]
    let ha : IsUnit (a 0) := by exact isUnit_one
    let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
    let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
    Function.Surjective (Ideal.Quotient.lift (homogeneousCubicChartIdeal F hF 0)
      (homogeneousCoordinateAwayEvaluation ρ a 0 ha)
      (homogeneousCubicChartIdeal_le_evaluation_ker ρ a 0 ha F hF
        (A.identityComplement_raw_cubic_vanishing x y a1 a2 a3 a4 a6 hrel))) := by
  dsimp only
  apply homogeneousCubicChart_zero_lift_surjective
  · rfl
  · intro T hs hxT hyT
    exact A.identityComplement_subring_eq_top U hpre t ht hI ξ hξ he
      hconst hfil x y hx hy T hs hxT hyT
  · exact A.identityComplement_raw_cubic_vanishing x y a1 a2 a3 a4 a6 hrel

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.homogeneousCoordinatesToCubicChart_zero_closedImmersion
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_raw_cubic_quotient_surjective
