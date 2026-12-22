import RequestProject.Vasiu.OriginalActualStageFinitePresentationModel

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A finite family of arbitrary finitely presented algebras descends to ONE
actual original stage above any prescribed index, retaining tensor isomorphisms.
This includes chart, pair-overlap and triple-overlap families simultaneously. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem originalLimit_exists_stage_polynomialFamily_lifts
    (i : ThreeDivisibleUnitDrinfeldLevel R) (t : ℕ) (n m : Fin t → ℕ)
    (p : ∀ z, Fin (m z) → MvPolynomial (Fin (n z)) (originalPrescribedDrinfeldLimitRing R)) :
    ∃ j, i ≤ j ∧ ∃ p0 : ∀ z, Fin (m z) → MvPolynomial (Fin (n z))
      (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier,
      ∀ z k, MvPolynomial.map (originalPrescribedLevelToLimitRing R j) (p0 z k) = p z k := by
  classical
  let s := Finset.univ.biUnion (fun z => Finset.univ.biUnion (fun k => (p z k).coeffs))
  obtain ⟨j,hij,hj⟩ := originalLimit_exists_stage_finset_above R i s
  have h (z : Fin t) (k : Fin (m z)) : p z k ∈ Set.range
      (MvPolynomial.map (originalPrescribedLevelToLimitRing R j)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    exact hj a (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ z,
      Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,ha⟩⟩)
  choose p0 hp0 using h
  exact ⟨j,hij,p0,hp0⟩

theorem originalLimit_exists_actualStage_finiteFamily_models
    (i : ThreeDivisibleUnitDrinfeldLevel R) (t : ℕ) (B : Fin t → Type)
    [∀ z, CommRing (B z)] [∀ z, Algebra (originalPrescribedDrinfeldLimitRing R) (B z)]
    [∀ z, Algebra.FinitePresentation (originalPrescribedDrinfeldLimitRing R) (B z)] :
    ∃ j, i ≤ j ∧ ∃ n m : Fin t → ℕ, ∃ p0 : ∀ z, Fin (m z) → MvPolynomial (Fin (n z))
        (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier,
      letI := (originalPrescribedLevelToLimitRing R j).toAlgebra
      ∀ z, Algebra.FinitePresentation (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier
        (MvPolynomial (Fin (n z)) (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier ⧸
          Ideal.span (Set.range (p0 z))) ∧
      Nonempty ((originalPrescribedDrinfeldLimitRing R) ⊗[
        (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier]
        (MvPolynomial (Fin (n z)) (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier ⧸
          Ideal.span (Set.range (p0 z))) ≃ₐ[originalPrescribedDrinfeldLimitRing R] B z) := by
  classical
  choose n I e hI using fun z => (Algebra.FinitePresentation.iff
    (R := originalPrescribedDrinfeldLimitRing R) (A := B z)).mp inferInstance
  choose m p hp using fun z => Submodule.fg_iff_exists_fin_generating_family.mp (hI z)
  obtain ⟨j,hij,p0,hp0⟩ := originalLimit_exists_stage_polynomialFamily_lifts R i t n m p
  letI := (originalPrescribedLevelToLimitRing R j).toAlgebra
  refine ⟨j,hij,n,m,p0,?_⟩
  intro z
  let I0 := Ideal.span (Set.range (p0 z))
  have hfg : I0.FG := Submodule.fg_iff_exists_fin_generating_family.mpr ⟨m z,p0 z,rfl⟩
  have hfp := Algebra.FinitePresentation.quotient (R :=
    (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier) hfg
  have hmap : I0.map (MvPolynomial.map (originalPrescribedLevelToLimitRing R j)) = I z := by
    change (Ideal.span (Set.range (p0 z))).map
      (MvPolynomial.map (originalPrescribedLevelToLimitRing R j)) = I z
    rw [Ideal.map_span]
    have hset : MvPolynomial.map (originalPrescribedLevelToLimitRing R j) '' Set.range (p0 z) =
        Set.range (p z) := by
      ext y
      constructor
      · rintro ⟨q,⟨k,rfl⟩,rfl⟩
        exact ⟨k,(hp0 z k).symm⟩
      · rintro ⟨k,rfl⟩
        exact ⟨p0 z k,⟨k,rfl⟩,hp0 z k⟩
    rw [hset]
    exact hp z
  have e' : (MvPolynomial (Fin (n z)) (originalPrescribedDrinfeldLimitRing R) ⧸
      I0.map (MvPolynomial.map (algebraMap
        (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier
        (originalPrescribedDrinfeldLimitRing R)))) ≃ₐ[originalPrescribedDrinfeldLimitRing R] B z := by
    change (MvPolynomial (Fin (n z)) (originalPrescribedDrinfeldLimitRing R) ⧸
      I0.map (MvPolynomial.map (originalPrescribedLevelToLimitRing R j))) ≃ₐ[
        originalPrescribedDrinfeldLimitRing R] B z
    rw [hmap]
    exact e z
  exact ⟨hfp,⟨(VasiuICM.polynomialQuotientBaseChangeEquiv
    (originalPrescribedDrinfeldLimitRing R) (Fin (n z)) I0).trans e'⟩⟩
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalLimit_exists_actualStage_finiteFamily_models
