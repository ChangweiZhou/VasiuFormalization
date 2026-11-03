import RequestProject.Reuse.WittEtalePointLocalMap
import RequestProject.Reuse.IntLocalizedEtalePointUnramified
import RequestProject.Reuse.AdicCompletionRingMap

noncomputable section
namespace VasiuICM
open Polynomial IsLocalRing
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
variable (F : ℤ[X]) (hF : F.Monic) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))
variable (w : WittVector p (ResidueField R))
variable (hw : (F.map (Int.castRingHom (WittVector p (ResidueField R)))).IsRoot w)
variable (hwu : IsUnit ((F.map (Int.castRingHom (WittVector p (ResidueField R)))).derivative.eval w))
variable (hc : WittVector.constantCoeff w = residue R a)
local instance wittCompletedPointOriginalPrime :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).IsPrime :=
  monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu
local notation "q" => monicIntegerEtaleResiduePrime R F hF a ha hu
local notation "T" => Localization.AtPrime q

variable [PerfectRing (ResidueField R) p]
local notation "W" => WittVector p (ResidueField R)

theorem wittEtalePointLocalMap_maximal_le :
    maximalIdeal T ≤ (Ideal.span {(p : W)}).comap
      (wittEtalePointLocalMap R p F hF a ha hu w hw hwu hc) := by
  rw [intLocalizedEtalePoint_maximalIdeal R F hF a ha hu p (Fact.out : p.Prime)]
  apply Ideal.span_le.mpr
  intro z hz
  obtain rfl := Set.mem_singleton_iff.mp hz
  change wittEtalePointLocalMap R p F hF a ha hu w hw hwu hc (p : T) ∈ Ideal.span {(p : W)}
  rw [map_natCast]
  exact Ideal.subset_span (Set.mem_singleton _)

def wittEtaleCompletedMap : AdicCompletion (maximalIdeal T) T →+* W :=
  adicCompletionRingMap (maximalIdeal T) (Ideal.span {(p : W)})
    (wittEtalePointLocalMap R p F hF a ha hu w hw hwu hc)
    (wittEtalePointLocalMap_maximal_le R p F hF a ha hu w hw hwu hc)

@[simp]
theorem wittEtaleCompletedMap_of (z : T) :
    wittEtaleCompletedMap R p F hF a ha hu w hw hwu hc
      (AdicCompletion.of (maximalIdeal T) T z) =
      wittEtalePointLocalMap R p F hF a ha hu w hw hwu hc z :=
  adicCompletionRingMap_of _ _ _ _ z

theorem wittEtaleCompletedMap_numerator (z : (monicIntegerEtalePair F hF).Ring) :
    WittVector.constantCoeff
      (wittEtaleCompletedMap R p F hF a ha hu w hw hwu hc
        (AdicCompletion.of (maximalIdeal T) T (algebraMap _ T z))) =
      monicIntegerEtaleResidueMap R F hF a ha hu z := by
  rw [wittEtaleCompletedMap_of, wittEtalePointLocalMap_algebraMap]
  exact RingHom.congr_fun (wittEtale_constantCoeff_map R p F hF a ha hu w hw hwu hc) z
end VasiuICM
#print axioms VasiuICM.wittEtalePointLocalMap_maximal_le
#print axioms VasiuICM.wittEtaleCompletedMap
#print axioms VasiuICM.wittEtaleCompletedMap_of
#print axioms VasiuICM.wittEtaleCompletedMap_numerator
