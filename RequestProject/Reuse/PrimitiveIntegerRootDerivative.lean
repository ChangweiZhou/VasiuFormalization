import RequestProject.Reuse.HenselianFiniteResiduePrimitiveLift

noncomputable section
namespace VasiuICM
open IsLocalRing Polynomial
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [Finite (ResidueField R)]

/-- A lift of the separable residue minimal polynomial has unit derivative at its residue lift. -/
theorem primitiveIntegerRoot_derivative_isUnit :
    letI : Algebra (ZMod p) (ResidueField R) := ZMod.algebra (ResidueField R) p
    ∀ (α : ResidueField R) (F : ℤ[X]) (a : R),
      F.map (Int.castRingHom (ZMod p)) = minpoly (ZMod p) α →
      residue R a = α → IsUnit ((F.map (Int.castRingHom R)).derivative.eval a) := by
  letI : Algebra (ZMod p) (ResidueField R) := ZMod.algebra (ResidueField R) p
  intro α F a hF hres
  have hmap : (F.map (Int.castRingHom R)).map (residue R) =
      (minpoly (ZMod p) α).map (algebraMap (ZMod p) (ResidueField R)) := by
    rw [← hF, Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext z
    simp
  have hmapd : (F.map (Int.castRingHom R)).derivative.map (residue R) =
      (minpoly (ZMod p) α).derivative.map (algebraMap (ZMod p) (ResidueField R)) := by
    simpa only [Polynomial.derivative_map] using! congrArg Polynomial.derivative hmap
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [← Polynomial.eval_map_apply, hres, hmapd, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact (PerfectField.separable_of_irreducible
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral α))).aeval_derivative_ne_zero
      (minpoly.aeval _ _)
end VasiuICM
#print axioms VasiuICM.primitiveIntegerRoot_derivative_isUnit
