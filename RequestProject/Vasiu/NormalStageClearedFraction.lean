import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! A cleared monic equation at one normal domain suffices to recover a
fraction in any domain receiving it. No injectivity of the receiving map and
no Noetherian hypothesis on the receiving ring are required. -/
noncomputable section
open Polynomial
namespace VasiuICM

 theorem normalStage_clearedFraction
    {A S : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing S] [IsDomain S]
    (f : A →+* S) (a b : A) (hb : f b ≠ 0)
    (q : A[X]) (hq : q.Monic) (heq : (q.scaleRoots b).eval a = 0) :
    ∃ c : A, f a = f b * f c := by
  have hbA : b ≠ 0 := by
    intro h
    apply hb
    rw [h, map_zero]
  have hbK : algebraMap A (FractionRing A) b ≠ 0 :=
    by
    simpa only [map_zero] using! (IsFractionRing.injective A (FractionRing A)).ne hbA
  have hz : IsIntegral A
      (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b) := by
    refine ⟨q, hq, ?_⟩
    have hc : eval₂ (algebraMap A (FractionRing A))
        (algebraMap A (FractionRing A) b *
          (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b))
        (q.scaleRoots b) = 0 := by
      rw [mul_div_cancel₀ _ hbK, eval₂_at_apply, heq, map_zero]
    rw [scaleRoots_eval₂_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ hbK)
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz
  have hab : a = b * c := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_mul, hc, mul_div_cancel₀ _ hbK]
  exact ⟨c, by rw [hab, map_mul]⟩

 theorem normalStage_fraction_mem_range
    {A S : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing S] [IsDomain S]
    (f : A →+* S) (a b : A) (hb : f b ≠ 0)
    (q : A[X]) (hq : q.Monic) (heq : (q.scaleRoots b).eval a = 0) :
    ∃ c : S, algebraMap S (FractionRing S) c =
      algebraMap S (FractionRing S) (f a) /
        algebraMap S (FractionRing S) (f b) := by
  obtain ⟨c, hc⟩ := normalStage_clearedFraction f a b hb q hq heq
  refine ⟨f c, ?_⟩
  have hbK : algebraMap S (FractionRing S) (f b) ≠ 0 :=
    by
    simpa only [map_zero] using! (IsFractionRing.injective S (FractionRing S)).ne hb
  rw [hc, map_mul, mul_div_cancel_left₀ _ hbK]

end VasiuICM
#print axioms VasiuICM.normalStage_clearedFraction
#print axioms VasiuICM.normalStage_fraction_mem_range
