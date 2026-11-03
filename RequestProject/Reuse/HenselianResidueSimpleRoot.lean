import Mathlib.RingTheory.Henselian

noncomputable section
namespace VasiuICM
open IsLocalRing Polynomial
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable [HenselianRing R (maximalIdeal R)]

/-- Lift a simple residue root through the actual residue map, retaining its exact value. -/
theorem henselianResidue_simpleRoot (f : R[X]) (hf : f.Monic)
    (α : ResidueField R) (hroot : (f.map (residue R)).eval α = 0)
    (hderiv : ((f.derivative).map (residue R)).eval α ≠ 0) :
    ∃ a : R, f.IsRoot a ∧ residue R a = α := by
  obtain ⟨a₀, ha₀⟩ := residue_surjective α
  have hzero : f.eval a₀ ∈ maximalIdeal R := by
    apply (residue_eq_zero_iff _).mp
    rw [← Polynomial.eval_map_apply, ha₀]
    exact hroot
  have hunit : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (f.derivative.eval a₀)) := by
    change IsUnit (residue R (f.derivative.eval a₀))
    apply isUnit_iff_ne_zero.mpr
    rw [← Polynomial.eval_map_apply, ha₀]
    exact hderiv
  obtain ⟨a, ha, hres⟩ := HenselianRing.is_henselian f hf a₀ hzero hunit
  refine ⟨a, ha, ?_⟩
  have h := (residue_eq_zero_iff (a - a₀)).mpr hres
  rw [map_sub, sub_eq_zero] at h
  exact h.trans ha₀
end VasiuICM
#print axioms VasiuICM.henselianResidue_simpleRoot
