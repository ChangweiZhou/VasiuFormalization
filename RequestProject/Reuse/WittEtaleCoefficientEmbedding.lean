import RequestProject.Reuse.WittEtaleCompletedEquiv
import RequestProject.Reuse.CompletionResidueHomExt
import RequestProject.Reuse.CompletionPrincipalNatPowersInjection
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
local instance wittCoefficientEmbeddingOriginalPrime :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).IsPrime :=
  monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu
local notation "q" => monicIntegerEtaleResiduePrime R F hF a ha hu
local notation "T" => Localization.AtPrime q

variable [PerfectRing (ResidueField R) p]
local notation "W" => WittVector p (ResidueField R)

local notation "TC" => AdicCompletion (maximalIdeal T) T
variable (c : (AdicCompletion (maximalIdeal (Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu))) (Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu))) →+* R)
variable (he : c.comp (algebraMap (Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu)) (AdicCompletion (maximalIdeal (Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu))) (Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu)))) = monicIntegerEtaleLocalMap R F hF a ha hu)

include he in
theorem wittEtaleCompletedMap_residue :
    (residue R).comp c = WittVector.constantCoeff.comp
      (wittEtaleCompletedMap R p F hF a ha hu w hw hwu hc) := by
  have hm := intLocalizedEtalePoint_maximalIdeal R F hF a ha hu p (Fact.out : p.Prime)
  have hmap : (maximalIdeal T).map (algebraMap T TC) = Ideal.span {(p : TC)} := by
    calc
      _ = (Ideal.span {(p : T)}).map (algebraMap T TC) := congrArg (Ideal.map (algebraMap T TC)) hm
      _ = _ := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hkill (f : TC →+* ResidueField R) :
      (maximalIdeal T).map (algebraMap T TC) ≤ RingHom.ker f := by
    rw [hmap]
    apply Ideal.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    change f (p : TC) = 0
    rw [map_natCast, CharP.cast_eq_zero]
  apply completionResidueHom_ext T (ResidueField R) (maximalIdeal T)
    (principalMaximal_finitelyGenerated T (p : T) hm)
    ((residue R).comp c)
    (WittVector.constantCoeff.comp (wittEtaleCompletedMap R p F hF a ha hu w hw hwu hc))
    (hkill _) (hkill _)
  ext z
  have hz := RingHom.congr_fun he z
  change c (algebraMap T TC z) = monicIntegerEtaleLocalMap R F hF a ha hu z at hz
  change residue R (c (algebraMap T TC z)) = WittVector.constantCoeff
    (wittEtaleCompletedMap R p F hF a ha hu w hw hwu hc (AdicCompletion.of (maximalIdeal T) T z))
  rw [hz, wittEtaleCompletedMap_of]
  exact (RingHom.congr_fun (wittEtalePointLocalMap_constantCoeff R p F hF a ha hu w hw hwu hc) z).symm

variable (hs : Function.Surjective (monicIntegerEtaleResidueMap R F hF a ha hu))

def wittEtaleCoefficientEmbedding : W →+* R :=
  c.comp (wittEtaleCompletedEquiv R p F hF a ha hu w hw hwu hc hs).symm.toRingHom

theorem wittEtaleCoefficientEmbedding_injective (hinj : Function.Injective c) :
    Function.Injective (wittEtaleCoefficientEmbedding R p F hF a ha hu w hw hwu hc c hs) :=
  hinj.comp (wittEtaleCompletedEquiv R p F hF a ha hu w hw hwu hc hs).symm.injective

include he in
theorem wittEtaleCoefficientEmbedding_residue :
    (residue R).comp (wittEtaleCoefficientEmbedding R p F hF a ha hu w hw hwu hc c hs) =
      WittVector.constantCoeff := by
  ext z
  have h := RingHom.congr_fun (wittEtaleCompletedMap_residue R p F hF a ha hu w hw hwu hc c he)
    ((wittEtaleCompletedEquiv R p F hF a ha hu w hw hwu hc hs).symm z)
  change residue R (c ((wittEtaleCompletedEquiv R p F hF a ha hu w hw hwu hc hs).symm z)) = WittVector.constantCoeff
    (wittEtaleCompletedMap R p F hF a ha hu w hw hwu hc
      ((wittEtaleCompletedEquiv R p F hF a ha hu w hw hwu hc hs).symm z)) at h
  change residue R (c ((wittEtaleCompletedEquiv R p F hF a ha hu w hw hwu hc hs).symm z)) = _
  rw [show wittEtaleCompletedMap R p F hF a ha hu w hw hwu hc
      ((wittEtaleCompletedEquiv R p F hF a ha hu w hw hwu hc hs).symm z) = z from
    (wittEtaleCompletedEquiv R p F hF a ha hu w hw hwu hc hs).apply_symm_apply z] at h
  exact h
end VasiuICM
#print axioms VasiuICM.wittEtaleCompletedMap_residue
#print axioms VasiuICM.wittEtaleCoefficientEmbedding
#print axioms VasiuICM.wittEtaleCoefficientEmbedding_injective
#print axioms VasiuICM.wittEtaleCoefficientEmbedding_residue
