import RequestProject.Vasiu.OriginalPrescribedLimitRingRepresentatives
import RequestProject.Vasiu.PolynomialQuotientBaseChangeEquiv
import Mathlib.RingTheory.FinitePresentation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Finite presentations descend to an ACTUAL original Drinfeld stage, with
an actual tensor scalar-extension isomorphism. No dimension, Noetherianity,
injectivity of stage transitions, or healthy predicate is assumed. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem originalLimit_exists_stage_finset_above
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (s : Finset (originalPrescribedDrinfeldLimitRing R)) :
    ∃ j, i ≤ j ∧ ∀ x ∈ s, x ∈ Set.range (originalPrescribedLevelToLimitRing R j) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => exact ⟨i,le_rfl,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨j,hij,b,hb⟩ := originalPrescribedLimitRing_exists_representative_above R i a
    obtain ⟨k,hjk,hk⟩ := ih j
    refine ⟨k,hij.trans hjk,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨(originalPrescribedDrinfeldRingDiagram R).map (homOfLE hjk) b,
        (originalPrescribedLevelToLimitRing_transition R hjk b).trans hb⟩
    · exact hk x hx

theorem originalLimit_exists_stage_polynomial_lifts
    (i : ThreeDivisibleUnitDrinfeldLevel R) (n m : ℕ)
    (p : Fin m → MvPolynomial (Fin n) (originalPrescribedDrinfeldLimitRing R)) :
    ∃ j, i ≤ j ∧ ∃ p0 : Fin m → MvPolynomial (Fin n)
      (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier,
      ∀ k, MvPolynomial.map (originalPrescribedLevelToLimitRing R j) (p0 k) = p k := by
  classical
  let s := Finset.univ.biUnion (fun k => (p k).coeffs)
  obtain ⟨j,hij,hj⟩ := originalLimit_exists_stage_finset_above R i s
  have h (k : Fin m) : p k ∈ Set.range
      (MvPolynomial.map (originalPrescribedLevelToLimitRing R j)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    exact hj a (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,ha⟩)
  choose p0 hp0 using h
  exact ⟨j,hij,p0,hp0⟩

theorem originalLimit_exists_actualStage_finitePresentation_model
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (B : Type) [CommRing B] [Algebra (originalPrescribedDrinfeldLimitRing R) B]
    [Algebra.FinitePresentation (originalPrescribedDrinfeldLimitRing R) B] :
    ∃ j, i ≤ j ∧ ∃ n m : ℕ, ∃ p0 : Fin m → MvPolynomial (Fin n)
        (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier,
      letI := (originalPrescribedLevelToLimitRing R j).toAlgebra
      Algebra.FinitePresentation (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier
        (MvPolynomial (Fin n) (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier ⧸
          Ideal.span (Set.range p0)) ∧
      Nonempty ((originalPrescribedDrinfeldLimitRing R) ⊗[
        (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier]
        (MvPolynomial (Fin n) (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier ⧸
          Ideal.span (Set.range p0)) ≃ₐ[originalPrescribedDrinfeldLimitRing R] B) := by
  classical
  obtain ⟨n,I,e,hI⟩ := (Algebra.FinitePresentation.iff
    (R := originalPrescribedDrinfeldLimitRing R) (A := B)).mp inferInstance
  obtain ⟨m,p,hp⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  obtain ⟨j,hij,p0,hp0⟩ := originalLimit_exists_stage_polynomial_lifts R i n m p
  letI := (originalPrescribedLevelToLimitRing R j).toAlgebra
  let I0 := Ideal.span (Set.range p0)
  have hfg : I0.FG := Submodule.fg_iff_exists_fin_generating_family.mpr ⟨m,p0,rfl⟩
  have hfp := Algebra.FinitePresentation.quotient (R :=
    (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier) hfg
  have hmap : I0.map (MvPolynomial.map (originalPrescribedLevelToLimitRing R j)) = I := by
    change (Ideal.span (Set.range p0)).map
      (MvPolynomial.map (originalPrescribedLevelToLimitRing R j)) = I
    rw [Ideal.map_span]
    have hset : MvPolynomial.map (originalPrescribedLevelToLimitRing R j) '' Set.range p0 =
        Set.range p := by
      ext z
      constructor
      · rintro ⟨q,⟨k,rfl⟩,rfl⟩
        exact ⟨k,(hp0 k).symm⟩
      · rintro ⟨k,rfl⟩
        exact ⟨p0 k,⟨k,rfl⟩,hp0 k⟩
    rw [hset]
    exact hp
  have e' : (MvPolynomial (Fin n) (originalPrescribedDrinfeldLimitRing R) ⧸
      I0.map (MvPolynomial.map (algebraMap
        (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier
        (originalPrescribedDrinfeldLimitRing R)))) ≃ₐ[originalPrescribedDrinfeldLimitRing R] B := by
    change (MvPolynomial (Fin n) (originalPrescribedDrinfeldLimitRing R) ⧸
      I0.map (MvPolynomial.map (originalPrescribedLevelToLimitRing R j))) ≃ₐ[
        originalPrescribedDrinfeldLimitRing R] B
    rw [hmap]
    exact e
  exact ⟨j,hij,n,m,p0,hfp,⟨(VasiuICM.polynomialQuotientBaseChangeEquiv
    (originalPrescribedDrinfeldLimitRing R) (Fin n) I0).trans e'⟩⟩
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalLimit_exists_actualStage_finitePresentation_model
