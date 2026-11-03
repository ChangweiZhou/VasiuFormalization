import RequestProject.Reuse.HenselianResidueSimpleRoot
import RequestProject.Reuse.FiniteFieldPrimitiveIntegerLift

noncomputable section
namespace VasiuICM
open IsLocalRing Polynomial
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable [HenselianRing R (maximalIdeal R)]
variable (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [Finite (ResidueField R)]

/-- Produce, rather than assume, a primitive residue element and its monic integer root lift. -/
theorem henselianFiniteResidue_primitiveLift :
    letI : Algebra (ZMod p) (ResidueField R) := ZMod.algebra (ResidueField R) p
    ∃ α : ResidueField R, ∃ F : ℤ[X], ∃ a : R,
      IntermediateField.adjoin (ZMod p) {α} = ⊤ ∧
      F.map (Int.castRingHom (ZMod p)) = minpoly (ZMod p) α ∧
      F.Monic ∧ (F.map (Int.castRingHom R)).IsRoot a ∧ residue R a = α := by
  letI : Algebra (ZMod p) (ResidueField R) := ZMod.algebra (ResidueField R) p
  have hd := finiteField_primitive_integerLift p (ResidueField R)
  obtain ⟨α, F, hα, hF, hmonic, hroot, hderiv⟩ := hd
  have hmap : (F.map (Int.castRingHom R)).map (residue R) =
      (minpoly (ZMod p) α).map (algebraMap (ZMod p) (ResidueField R)) := by
    rw [← hF, Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext z
    simp
  have hroot' : ((F.map (Int.castRingHom R)).map (residue R)).eval α = 0 := by
    rw [hmap, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hroot
  have hderiv' : ((F.map (Int.castRingHom R)).derivative.map (residue R)).eval α ≠ 0 := by
    have he := congrArg Polynomial.derivative hmap
    simp only [Polynomial.derivative_map] at he
    rw [Polynomial.derivative_map, he, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hderiv
  obtain ⟨a, ha, hres⟩ := henselianResidue_simpleRoot R
    (F.map (Int.castRingHom R)) (hmonic.map _) α hroot' hderiv'
  exact ⟨α, F, a, hα, hF, hmonic, ha, hres⟩
end VasiuICM
#print axioms VasiuICM.henselianFiniteResidue_primitiveLift
