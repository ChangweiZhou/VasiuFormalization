import RequestProject.Reuse.MonicIntegerEtaleResiduePoint
import Mathlib.Algebra.CharP.Quotient

noncomputable section
namespace VasiuICM
open IsLocalRing Polynomial
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (F : ℤ[X]) (hF : F.Monic) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))

theorem monicIntegerEtaleResiduePrime_comap_int (p : ℕ) [CharP (ResidueField R) p] :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).comap
      (algebraMap ℤ (monicIntegerEtalePair F hF).Ring) = Ideal.span {(p : ℤ)} := by
  have h : (monicIntegerEtaleResidueMap R F hF a ha hu).comp
      (algebraMap ℤ (monicIntegerEtalePair F hF).Ring) = algebraMap ℤ (ResidueField R) := by
    ext n
    simp
  change (RingHom.ker (monicIntegerEtaleResidueMap R F hF a ha hu)).comap _ = _
  rw [RingHom.comap_ker, h]
  exact CharP.ker_intAlgebraMap_eq_span p
end VasiuICM
#print axioms VasiuICM.monicIntegerEtaleResiduePrime_comap_int
