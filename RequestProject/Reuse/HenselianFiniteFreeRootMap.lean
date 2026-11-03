import RequestProject.Reuse.HenselianFiniteResiduePrimitiveLift
import RequestProject.Reuse.PrimitiveIntegerRootDerivative
import RequestProject.Reuse.MonicIntegerRootMap

noncomputable section
namespace VasiuICM
open IsLocalRing Polynomial
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable [HenselianRing R (maximalIdeal R)]
variable (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [Finite (ResidueField R)]

/-- A produced finite-free integer algebra maps to the original Henselian local ring. -/
theorem henselianFiniteResidue_finiteFreeRootMap :
    letI : Algebra (ZMod p) (ResidueField R) := ZMod.algebra (ResidueField R) p
    ∃ α : ResidueField R, ∃ F : ℤ[X], ∃ a : R,
    ∃ ha : (F.map (Int.castRingHom R)).IsRoot a,
      IntermediateField.adjoin (ZMod p) {α} = ⊤ ∧
      F.map (Int.castRingHom (ZMod p)) = minpoly (ZMod p) α ∧ F.Monic ∧
      residue R a = α ∧ IsUnit ((F.map (Int.castRingHom R)).derivative.eval a) ∧
      Module.Finite ℤ (AdjoinRoot F) ∧ Module.Free ℤ (AdjoinRoot F) ∧
      monicIntegerRootMap R F a ha (AdjoinRoot.root F) = a ∧
      (monicIntegerRootMap R F a ha).comp (AdjoinRoot.of F) = Int.castRingHom R := by
  letI : Algebra (ZMod p) (ResidueField R) := ZMod.algebra (ResidueField R) p
  have hd := henselianFiniteResidue_primitiveLift R p
  obtain ⟨α, F, a, hα, hF, hmonic, ha, hres⟩ := hd
  have hu := primitiveIntegerRoot_derivative_isUnit R p α F a hF hres
  have hff := monicIntegerRootMap_finite_free F hmonic
  exact ⟨α, F, a, ha, hα, hF, hmonic, hres, hu, hff.1, hff.2,
    monicIntegerRootMap_root R F a ha, monicIntegerRootMap_scalar R F a ha⟩
end VasiuICM
#print axioms VasiuICM.henselianFiniteResidue_finiteFreeRootMap
