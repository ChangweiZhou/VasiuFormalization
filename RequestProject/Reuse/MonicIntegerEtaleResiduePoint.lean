import RequestProject.Reuse.MonicIntegerEtaleResidue

noncomputable section
namespace VasiuICM
open IsLocalRing Polynomial
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (F : ℤ[X]) (hF : F.Monic) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))
variable (hs : Function.Surjective (monicIntegerEtaleResidueMap R F hF a ha hu))

include hs in
theorem monicIntegerEtaleResiduePrime_isMaximal :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ hs

def monicIntegerEtaleResidueQuotientEquiv :
    ((monicIntegerEtalePair F hF).Ring ⧸ monicIntegerEtaleResiduePrime R F hF a ha hu) ≃+*
      ResidueField R :=
  (monicIntegerEtaleResidueMap R F hF a ha hu).quotientKerEquivOfSurjective hs

theorem monicIntegerEtaleResidueQuotientEquiv_mk (b : (monicIntegerEtalePair F hF).Ring) :
    monicIntegerEtaleResidueQuotientEquiv R F hF a ha hu hs (Ideal.Quotient.mk _ b) =
      monicIntegerEtaleResidueMap R F hF a ha hu b := rfl

theorem monicIntegerEtaleResiduePrime_contains_prime (p : ℕ) [CharP (ResidueField R) p] :
    (p : (monicIntegerEtalePair F hF).Ring) ∈ monicIntegerEtaleResiduePrime R F hF a ha hu := by
  change monicIntegerEtaleResidueMap R F hF a ha hu (p : _) = 0
  simp only [map_natCast, CharP.cast_eq_zero]
end VasiuICM
#print axioms VasiuICM.monicIntegerEtaleResiduePrime_isMaximal
#print axioms VasiuICM.monicIntegerEtaleResidueQuotientEquiv
#print axioms VasiuICM.monicIntegerEtaleResidueQuotientEquiv_mk
#print axioms VasiuICM.monicIntegerEtaleResiduePrime_contains_prime
