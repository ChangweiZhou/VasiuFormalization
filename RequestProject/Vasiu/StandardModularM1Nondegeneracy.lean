import RequestProject.Vasiu.ModularCurveLiteralSemantics
import RequestProject.Vasiu.ModularCurveSpecialPoints

/-!
# Nondegeneracy of the standard modular Target-M datum

The standard modular cover has a two-dimensional symplectic space, a
nontrivial faithful action, and an actual nonzero root subgroup.  These are
the three group-theoretic anti-vacuity clauses required by `HonestM1Witness`.
-/

namespace VasiuICM
namespace StandardModularM1Nondegeneracy

/-- The standard modular symplectic space has positive dimension. -/
theorem positiveDimension (p : ℕ) (hp : p.Prime) :
    0 < Module.finrank ℚ (ModularCurveGoodLattice.space p hp).W := by
  simp [ModularCurveGoodLattice.space]

/-- The rational matrix representing multiplication by `i` is not the
identity element of represented `GL₂(ℚ)`. -/
theorem rationalImaginaryPoint_ne_one :
    ModularCurveShimura.rationalImaginaryPoint ≠ 1 := by
  intro h
  apply ModularCurveShimura.rationalImaginaryPoint_noncentral
  rw [h, map_one]
  exact Subgroup.one_mem _

/-- The faithful standard action on the rational plane is nontrivial. -/
theorem symplecticRepresentation_nontrivial (p : ℕ) (hp : p.Prime) :
    ∃ g : ModularCurveShimura.rationalGroup.Points ℚ,
      (ModularCurveGoodLattice.embedding p hp).f g ≠ 1 := by
  refine ⟨ModularCurveShimura.rationalImaginaryPoint, ?_⟩
  intro h
  apply rationalImaginaryPoint_ne_one
  exact (ModularCurveGoodLattice.embedding p hp).f_injective
    (by simpa using! h)

/-- The upper unipotent subgroup is an actual nonzero root subgroup of the
standard modular cover for the diagonal split torus. -/
noncomputable def nonemptyRootSystem :
    NonemptyRootSubgroupWitness ModularCurveShimura.rationalGroup where
  rank := 2
  torusEmb := GL2SplitReductive.diagonalTorus
  root := GL2SplitReductive.upperWeight
  root_ne_zero := GL2SplitReductive.upperWeight_ne_zero
  rootEmb := GL2SplitReductive.upperRoot
  rootEmb_surjective := GL2SplitReductive.upperRoot_surjective
  root_weight := GL2SplitReductive.upperRoot_weight

end StandardModularM1Nondegeneracy
end VasiuICM
