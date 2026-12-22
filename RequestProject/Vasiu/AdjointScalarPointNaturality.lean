import RequestProject.Vasiu.AdjointPointKernelScalarUnits
import RequestProject.Vasiu.StandardModularToricClassSet
import RequestProject.Vasiu.ModularAdelicDoubleQuotientComparison

noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.GL2Adjoint
open AffineGroupHopf GeneralLinearCoordinate

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem scalarPointHom_commute (u : Rˣ) (g : gl2.Points R) :
    scalarPointHom R u * g = g * scalarPointHom R u := by
  apply (affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  simp only [map_mul, scalarPointHom_matrix]
  have hc : Matrix.GeneralLinearGroup.scalar (Fin 2) u ∈
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) R) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨u, rfl⟩
  exact (Subgroup.mem_center_iff.mp hc _).symm

theorem gl2_matrix_mapAlg (φ : R →ₐ[ℚ] S) (g : gl2.Points R) :
    affineGroupPointsMulEquiv (Fin 2) ℚ (Points.mapAlg gl2 φ g) =
      Matrix.GeneralLinearGroup.map φ.toRingHom (affineGroupPointsMulEquiv (Fin 2) ℚ g) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rfl

theorem scalarPointHom_mapAlg (φ : R →ₐ[ℚ] S) (u : Rˣ) :
    Points.mapAlg gl2 φ (scalarPointHom R u) =
      scalarPointHom S (Units.map (φ : R →* S) u) := by
  apply (affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  rw [gl2_matrix_mapAlg, scalarPointHom_matrix, scalarPointHom_matrix]
  apply Units.ext
  apply Matrix.ext
  intro i j
  change φ (if i = j then (u : R) else 0) =
    if i = j then φ (u : R) else 0
  split_ifs <;> simp

open StandardModularMultiplicativePoints StandardModularToricClassSet

/-- Actual toric factorization expressed in scalar GL2 points, retaining the
literal production toric-level witness. -/
theorem scalarPointHom_adelic_factorization (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (u : RationalFiniteAdeleRingˣ) :
    ∃ r : ℚˣ, ∃ h ∈ multiplicativePrimeToPAssembledPrincipalSubgroup p hp 3,
      scalarPointHom RationalFiniteAdeleRing u =
        rationalPointToFiniteAdele gl2 (scalarPointHom ℚ r) *
          scalarPointHom RationalFiniteAdeleRing (unitOfPoint h) := by
  obtain ⟨q, h, hh, he⟩ := toric_double_coset_singleton hp hp5 (pointOfUnit u)
  refine ⟨unitOfPoint q, h, hh, ?_⟩
  have hu := congrArg unitOfPoint he
  rw [unitOfPoint_pointOfUnit, unitOfPoint_mul] at hu
  change u = unitOfPoint (Points.mapAlg (multiplicativeGroup ℚ)
    (Algebra.ofId ℚ RationalFiniteAdeleRing) q) * unitOfPoint h at hu
  rw [unitOfPoint_mapAlg] at hu
  rw [hu, map_mul]
  change _ = Points.mapAlg gl2 (Algebra.ofId ℚ RationalFiniteAdeleRing)
    (scalarPointHom ℚ (unitOfPoint q)) * _
  rw [scalarPointHom_mapAlg]

#print axioms scalarPointHom_commute
#print axioms scalarPointHom_mapAlg
#print axioms scalarPointHom_adelic_factorization
end VasiuICM.GL2Adjoint
