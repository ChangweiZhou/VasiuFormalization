import RequestProject.Reuse.WittEtaleCompletedInjection
import Mathlib.RingTheory.AdicCompletion.Functoriality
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
local instance wittCompletedSurjectionOriginalPrime :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).IsPrime :=
  monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu
local notation "q" => monicIntegerEtaleResiduePrime R F hF a ha hu
local notation "T" => Localization.AtPrime q

variable [PerfectRing (ResidueField R) p]
local notation "W" => WittVector p (ResidueField R)

include hc in
theorem wittEtaleCompletedMap_surjective
    (hs : Function.Surjective (monicIntegerEtaleResidueMap R F hF a ha hu)) :
    Function.Surjective (wittEtaleCompletedMap R p F hF a ha hu w hw hwu hc) := by
  let e := wittEtaleCompletedMap R p F hF a ha hu w hw hwu hc
  let I : Ideal (AdicCompletion (maximalIdeal T) T) :=
    (maximalIdeal T).map (algebraMap T (AdicCompletion (maximalIdeal T) T))
  have hm := intLocalizedEtalePoint_maximalIdeal R F hF a ha hu p (Fact.out : p.Prime)
  have hI : I.map e = Ideal.span {(p : W)} := by
    dsimp only [I]
    rw [Ideal.map_map]
    calc
      (maximalIdeal T).map (e.comp (algebraMap T (AdicCompletion (maximalIdeal T) T))) =
          (Ideal.span {(p : T)}).map (e.comp (algebraMap T (AdicCompletion (maximalIdeal T) T))) :=
        congrArg (Ideal.map (e.comp (algebraMap T (AdicCompletion (maximalIdeal T) T)))) hm
      _ = Ideal.span {(p : W)} := by
        rw [Ideal.map_span, Set.image_singleton]
        simp only [RingHom.comp_apply, map_natCast]
  letI : IsAdicComplete I (AdicCompletion (maximalIdeal T) T) :=
    PinnedCompletion.selfComplete_of_fg (maximalIdeal T)
      (principalMaximal_finitelyGenerated T (p : T) hm)
  letI : IsHausdorff (I.map e) W := by
    rw [hI]
    infer_instance
  apply surjective_of_mk_map_comp_surjective (I := I) e
  intro z
  let eqv : W ⧸ I.map e ≃+* ResidueField R :=
    (Ideal.quotEquivOfEq hI).trans WittVector.quotientPEquiv
  obtain ⟨b, hb⟩ := hs (eqv z)
  refine ⟨AdicCompletion.of (maximalIdeal T) T (algebraMap _ T b), eqv.injective ?_⟩
  change eqv (Ideal.Quotient.mk (I.map e) (e _)) = eqv z
  have hread (u : W) : eqv (Ideal.Quotient.mk (I.map e) u) = WittVector.constantCoeff u := by
    dsimp only [eqv]
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
    rfl
  rw [hread]
  exact (wittEtaleCompletedMap_numerator R p F hF a ha hu w hw hwu hc b).trans hb
end VasiuICM
#print axioms VasiuICM.wittEtaleCompletedMap_surjective
