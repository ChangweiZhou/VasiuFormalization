import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import RequestProject.Vasiu.StandardModularFineLevelThreeGroupScheme

/-!
The quadratic cyclotomic field carried by the actual fine level-three ring.
Its generator maps injectively to the universal cube root. This separates
component constants from the rational reflex field; it does not yet construct
the integral finite-etale Galois base required by Va3 source data.
-/

noncomputable section
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
open Polynomial
namespace VasiuICM.StandardModularComponentField
def polynomial : ℚ[X] := X^2 + X + 1
theorem polynomial_degree : polynomial.natDegree = 2 := by
  unfold polynomial
  compute_degree
  norm_num
theorem polynomial_monic : polynomial.Monic := by
  unfold polynomial
  monicity
  norm_num
theorem no_rational_root (x : ℚ) : x^2+x+1 ≠ 0 := by
  nlinarith [sq_nonneg (2*x+1)]
theorem polynomial_irreducible : Irreducible polynomial := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [polynomial_degree]
  · intro x hx
    apply no_rational_root x
    simpa [Polynomial.IsRoot, polynomial] using! hx
instance : Fact (Irreducible polynomial) := ⟨polynomial_irreducible⟩
abbrev K := AdjoinRoot polynomial
instance : Module.Finite ℚ K := polynomial_monic.finite_adjoinRoot
theorem degree_two : Module.finrank ℚ K = 2 := by
  change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {polynomial}) = 2
  rw [finrank_quotient_span_eq_natDegree, polynomial_degree]
instance : Algebra.IsQuadraticExtension ℚ K := ⟨degree_two⟩
theorem componentField_isGalois : IsGalois ℚ K := inferInstance

open StandardModularFineLevelThreeScheme
def intoCoordinateRing : K →ₐ[ℚ] CoordinateRing :=
  AdjoinRoot.liftAlgHom polynomial (Algebra.ofId ℚ CoordinateRing) zeta
    (by simpa [polynomial] using! zeta_cyclotomic)
theorem intoCoordinateRing_injective : Function.Injective intoCoordinateRing :=
  RingHom.injective intoCoordinateRing.toRingHom
theorem root_maps_to_zeta : intoCoordinateRing (AdjoinRoot.root polynomial) = zeta :=
  AdjoinRoot.liftAlgHom_root _ _ _ _
end VasiuICM.StandardModularComponentField

