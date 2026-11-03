import RequestProject.Reuse.HenselianFiniteFreeRootMap
import RequestProject.Reuse.MonicIntegerEtaleResiduePoint

noncomputable section
namespace VasiuICM
open IsLocalRing Polynomial
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable [HenselianRing R (maximalIdeal R)]
variable (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [Finite (ResidueField R)]

theorem henselianFiniteResidue_etalePoint :
    letI : Algebra (ZMod p) (ResidueField R) := ZMod.algebra (ResidueField R) p
    ∃ α : ResidueField R, ∃ F : ℤ[X], ∃ a : R,
    ∃ ha : (F.map (Int.castRingHom R)).IsRoot a, ∃ hF : F.Monic,
    ∃ hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a),
      IntermediateField.adjoin (ZMod p) {α} = ⊤ ∧
      F.map (Int.castRingHom (ZMod p)) = minpoly (ZMod p) α ∧ residue R a = α ∧
      Algebra.Etale ℤ (monicIntegerEtalePair F hF).Ring ∧
      Function.Surjective (monicIntegerEtaleResidueMap R F hF a ha hu) ∧
      (monicIntegerEtaleResiduePrime R F hF a ha hu).IsMaximal ∧
      (p : (monicIntegerEtalePair F hF).Ring) ∈ monicIntegerEtaleResiduePrime R F hF a ha hu := by
  letI : Algebra (ZMod p) (ResidueField R) := ZMod.algebra (ResidueField R) p
  have hd := henselianFiniteResidue_finiteFreeRootMap R p
  obtain ⟨α, F, a, ha, hα, hF, hmonic, hres, hu, _⟩ := hd
  have hs := monicIntegerEtaleResidueMap_surjective R F hmonic a ha hu p α hα hres
  exact ⟨α, F, a, ha, hmonic, hu, hα, hF, hres, monicIntegerEtalePair_etale F hmonic, hs,
    monicIntegerEtaleResiduePrime_isMaximal R F hmonic a ha hu hs,
    monicIntegerEtaleResiduePrime_contains_prime R F hmonic a ha hu p⟩
end VasiuICM
#print axioms VasiuICM.henselianFiniteResidue_etalePoint
