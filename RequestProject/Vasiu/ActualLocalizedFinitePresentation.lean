import RequestProject.Vasiu.ActualLocalizedFiniteCoefficients
import RequestProject.Vasiu.ActualLocalizedTailComparison
import RequestProject.Vasiu.PolynomialQuotientBaseChangeEquiv
import Mathlib.RingTheory.FinitePresentation

/-! Finite presentation over the canonical localization of the ORIGINAL full ring
descends to the canonical localization of an ACTUAL original tail stage, with native tensor readback.
No new limit, comparison premise, noetherianity, or flatness is assumed. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i)

theorem actualLocalized_exists_actualStage_finitePresentation_model
    (B : Type) [CommRing B] [Algebra (actualLocalizedFullRing R i s) B]
    [Algebra.FinitePresentation (actualLocalizedFullRing R i s) B] :
    ∃ j : Under i, ∃ n m : ℕ, ∃ p0 : Fin m → MvPolynomial (Fin n)
        (actualLocalizedStageRing R i s j),
      letI actualLocalizedFinitePresentationGroundInstance := (actualLocalizedStageToFull R i s j).toAlgebra
      Algebra.FinitePresentation (actualLocalizedStageRing R i s j)
        (MvPolynomial (Fin n) (actualLocalizedStageRing R i s j) ⧸
          Ideal.span (Set.range p0)) ∧
      Nonempty ((actualLocalizedFullRing R i s) ⊗[
        (actualLocalizedStageRing R i s j)]
        (MvPolynomial (Fin n) (actualLocalizedStageRing R i s j) ⧸
          Ideal.span (Set.range p0)) ≃ₐ[(actualLocalizedFullRing R i s)] B) := by
  classical
  obtain ⟨n,I,e,hI⟩ := (Algebra.FinitePresentation.iff
    (R := (actualLocalizedFullRing R i s)) (A := B)).mp inferInstance
  obtain ⟨m,p,hp⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  obtain ⟨j,p0,hp0⟩ := actualLocalized_exists_stage_polynomial_lifts R i s n m p
  letI actualLocalizedFinitePresentationGroundInstance := (actualLocalizedStageToFull R i s j).toAlgebra
  let I0 := Ideal.span (Set.range p0)
  have hfg : I0.FG := Submodule.fg_iff_exists_fin_generating_family.mpr ⟨m,p0,rfl⟩
  have hfp := Algebra.FinitePresentation.quotient (R :=
    (actualLocalizedStageRing R i s j)) hfg
  have hmap : I0.map (MvPolynomial.map (actualLocalizedStageToFull R i s j)) = I := by
    change (Ideal.span (Set.range p0)).map
      (MvPolynomial.map (actualLocalizedStageToFull R i s j)) = I
    rw [Ideal.map_span]
    have hset : MvPolynomial.map (actualLocalizedStageToFull R i s j) '' Set.range p0 =
        Set.range p := by
      ext z
      constructor
      · rintro ⟨q,⟨k,rfl⟩,rfl⟩
        exact ⟨k,(hp0 k).symm⟩
      · rintro ⟨k,rfl⟩
        exact ⟨p0 k,⟨k,rfl⟩,hp0 k⟩
    rw [hset]
    exact hp
  have e' : (MvPolynomial (Fin n) (actualLocalizedFullRing R i s) ⧸
      I0.map (MvPolynomial.map (algebraMap
        (actualLocalizedStageRing R i s j)
        (actualLocalizedFullRing R i s)))) ≃ₐ[(actualLocalizedFullRing R i s)] B := by
    change (MvPolynomial (Fin n) (actualLocalizedFullRing R i s) ⧸
      I0.map (MvPolynomial.map (actualLocalizedStageToFull R i s j))) ≃ₐ[
        (actualLocalizedFullRing R i s)] B
    rw [hmap]
    exact e
  exact ⟨j,n,m,p0,hfp,⟨(VasiuICM.polynomialQuotientBaseChangeEquiv
    (actualLocalizedFullRing R i s) (Fin n) I0).trans e'⟩⟩
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalized_exists_actualStage_finitePresentation_model
