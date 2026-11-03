import RequestProject.Reuse.HenselianFiniteEtaleResiduePoint
import RequestProject.Reuse.MonicIntegerEtaleLocalResidue

noncomputable section
namespace VasiuICM
open IsLocalRing Polynomial
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable [HenselianRing R (maximalIdeal R)]
variable (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [Finite (ResidueField R)]

theorem henselianFiniteResidue_etaleLocalPoint :
    letI : Algebra (ZMod p) (ResidueField R) := ZMod.algebra (ResidueField R) p
    ∃ α : ResidueField R, ∃ F : ℤ[X], ∃ a : R,
    ∃ ha : (F.map (Int.castRingHom R)).IsRoot a, ∃ hF : F.Monic,
    ∃ hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a),
    ∃ hs : Function.Surjective (monicIntegerEtaleResidueMap R F hF a ha hu),
    ∃ hm : (monicIntegerEtaleResiduePrime R F hF a ha hu).IsMaximal,
    letI := hm;
      IntermediateField.adjoin (ZMod p) {α} = ⊤ ∧
      F.map (Int.castRingHom (ZMod p)) = minpoly (ZMod p) α ∧ residue R a = α ∧
      Algebra.Etale ℤ (monicIntegerEtalePair F hF).Ring ∧
      (p : (monicIntegerEtalePair F hF).Ring) ∈ monicIntegerEtaleResiduePrime R F hF a ha hu ∧
      IsLocalHom (monicIntegerEtaleLocalMap R F hF a ha hu) ∧
      monicIntegerEtaleLocalMap R F hF a ha hu
        (algebraMap _ _ (monicIntegerEtalePair F hF).X) = a ∧
      ∀ z : Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu),
        monicIntegerEtaleLocalResidueEquiv R F hF a ha hu hs (residue _ z) =
          residue R (monicIntegerEtaleLocalMap R F hF a ha hu z) := by
  letI : Algebra (ZMod p) (ResidueField R) := ZMod.algebra (ResidueField R) p
  have hd := henselianFiniteResidue_etalePoint R p
  obtain ⟨α, F, a, ha, hF, hu, hα, hmin, hres, he, hs, hm, hp⟩ := hd
  refine ⟨α, F, a, ha, hF, hu, hs, hm, ?_⟩
  letI := hm
  exact ⟨hα, hmin, hres, he, hp, monicIntegerEtaleLocalMap_isLocalHom R F hF a ha hu,
    monicIntegerEtaleLocalMap_root R F hF a ha hu,
    monicIntegerEtaleLocalResidueEquiv_residue R F hF a ha hu hs⟩
end VasiuICM
#print axioms VasiuICM.henselianFiniteResidue_etaleLocalPoint
