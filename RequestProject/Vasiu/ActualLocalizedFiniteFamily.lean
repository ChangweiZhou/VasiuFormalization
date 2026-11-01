import RequestProject.Vasiu.ActualLocalizedFiniteCoefficients
import RequestProject.Vasiu.PolynomialQuotientBaseChangeEquiv
import Mathlib.RingTheory.FinitePresentation

/-! A finite family of arbitrary finitely presented algebras descends to ONE
canonical localization of one actual original stage in Under i, retaining tensor isomorphisms.
This includes chart, pair-overlap and triple-overlap families simultaneously. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i)

theorem actualLocalized_exists_stage_polynomialFamily_lifts
    (t : ℕ) (n m : Fin t → ℕ)
    (p : ∀ z, Fin (m z) → MvPolynomial (Fin (n z)) (actualLocalizedFullRing R i s)) :
    ∃ j : Under i, ∃ p0 : ∀ z, Fin (m z) → MvPolynomial (Fin (n z))
      (actualLocalizedStageRing R i s j),
      ∀ z k, MvPolynomial.map (actualLocalizedStageToFull R i s j) (p0 z k) = p z k := by
  classical
  let coeffs := Finset.univ.biUnion (fun z => Finset.univ.biUnion (fun k => (p z k).coeffs))
  obtain ⟨j,hj⟩ := actualLocalized_exists_stage_finset R i s coeffs
  have h (z : Fin t) (k : Fin (m z)) : p z k ∈ Set.range
      (MvPolynomial.map (actualLocalizedStageToFull R i s j)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    exact hj a (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ z,
      Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,ha⟩⟩)
  choose p0 hp0 using h
  exact ⟨j,p0,hp0⟩

theorem actualLocalized_exists_actualStage_finiteFamily_models
    (t : ℕ) (B : Fin t → Type)
    [∀ z, CommRing (B z)] [∀ z, Algebra (actualLocalizedFullRing R i s) (B z)]
    [∀ z, Algebra.FinitePresentation (actualLocalizedFullRing R i s) (B z)] :
    ∃ j : Under i, ∃ n m : Fin t → ℕ, ∃ p0 : ∀ z, Fin (m z) → MvPolynomial (Fin (n z))
        (actualLocalizedStageRing R i s j),
      letI actualLocalizedFiniteFamilyGroundInstance := (actualLocalizedStageToFull R i s j).toAlgebra
      ∀ z, Algebra.FinitePresentation (actualLocalizedStageRing R i s j)
        (MvPolynomial (Fin (n z)) (actualLocalizedStageRing R i s j) ⧸
          Ideal.span (Set.range (p0 z))) ∧
      Nonempty ((actualLocalizedFullRing R i s) ⊗[
        (actualLocalizedStageRing R i s j)]
        (MvPolynomial (Fin (n z)) (actualLocalizedStageRing R i s j) ⧸
          Ideal.span (Set.range (p0 z))) ≃ₐ[actualLocalizedFullRing R i s] B z) := by
  classical
  choose n I e hI using fun z => (Algebra.FinitePresentation.iff
    (R := actualLocalizedFullRing R i s) (A := B z)).mp inferInstance
  choose m p hp using fun z => Submodule.fg_iff_exists_fin_generating_family.mp (hI z)
  obtain ⟨j,p0,hp0⟩ := actualLocalized_exists_stage_polynomialFamily_lifts R i s t n m p
  letI actualLocalizedFiniteFamilyGroundInstance := (actualLocalizedStageToFull R i s j).toAlgebra
  refine ⟨j,n,m,p0,?_⟩
  intro z
  let I0 := Ideal.span (Set.range (p0 z))
  have hfg : I0.FG := Submodule.fg_iff_exists_fin_generating_family.mpr ⟨m z,p0 z,rfl⟩
  have hfp := Algebra.FinitePresentation.quotient (R :=
    (actualLocalizedStageRing R i s j)) hfg
  have hmap : I0.map (MvPolynomial.map (actualLocalizedStageToFull R i s j)) = I z := by
    change (Ideal.span (Set.range (p0 z))).map
      (MvPolynomial.map (actualLocalizedStageToFull R i s j)) = I z
    rw [Ideal.map_span]
    have hset : MvPolynomial.map (actualLocalizedStageToFull R i s j) '' Set.range (p0 z) =
        Set.range (p z) := by
      ext y
      constructor
      · rintro ⟨q,⟨k,rfl⟩,rfl⟩
        exact ⟨k,(hp0 z k).symm⟩
      · rintro ⟨k,rfl⟩
        exact ⟨p0 z k,⟨k,rfl⟩,hp0 z k⟩
    rw [hset]
    exact hp z
  have e' : (MvPolynomial (Fin (n z)) (actualLocalizedFullRing R i s) ⧸
      I0.map (MvPolynomial.map (algebraMap
        (actualLocalizedStageRing R i s j)
        (actualLocalizedFullRing R i s)))) ≃ₐ[actualLocalizedFullRing R i s] B z := by
    change (MvPolynomial (Fin (n z)) (actualLocalizedFullRing R i s) ⧸
      I0.map (MvPolynomial.map (actualLocalizedStageToFull R i s j))) ≃ₐ[
        actualLocalizedFullRing R i s] B z
    rw [hmap]
    exact e z
  exact ⟨hfp,⟨(VasiuICM.polynomialQuotientBaseChangeEquiv
    (actualLocalizedFullRing R i s) (Fin (n z)) I0).trans e'⟩⟩
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalized_exists_actualStage_finiteFamily_models
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalized_exists_stage_polynomialFamily_lifts
