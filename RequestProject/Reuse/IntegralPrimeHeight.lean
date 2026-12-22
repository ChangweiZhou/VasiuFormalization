import RequestProject.Reuse.PrimeHeightCompat
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.AlgebraicGeometry.StructureSheaf

/-! Integral contraction: integral maps cannot decrease prime height under contraction.
No noetherian, flat, finite-dimensional, or finite-presentation hypothesis.
This is the direction needed for the closed-image saturated-open construction. -/
noncomputable section
namespace VasiuICM.SaturatedOpenIntegralHeight

variable {R S : Type*} [CommRing R] [CommRing S]

 theorem strictMono_primeComap (f : R →+* S) (hf : f.IsIntegral) :
    StrictMono (PrimeSpectrum.comap f) := by
  letI integralPrimeHeightAlgebra : Algebra R S := f.toAlgebra
  intro p q hpq
  change p.asIdeal < q.asIdeal at hpq
  obtain ⟨hle,x,hxq,hxp⟩ := SetLike.lt_iff_le_and_exists.mp hpq
  change p.asIdeal.comap f < q.asIdeal.comap f
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hxq,hxp⟩ (hf x)

 theorem primeHeight_le_comap (f : R →+* S) (hf : f.IsIntegral)
    (p : PrimeSpectrum S) :
    p.asIdeal.height ≤ (PrimeSpectrum.comap f p).asIdeal.height := by
  rw [Ideal.height_eq_primeHeight, Ideal.height_eq_primeHeight]
  exact Order.height_le_height_apply_of_strictMono
    (PrimeSpectrum.comap f) (strictMono_primeComap f hf) p

 theorem idealHeight_le_comap (f : R →+* S) (hf : f.IsIntegral)
    (P : Ideal S) [P.IsPrime] : P.height ≤ (P.comap f).height :=
  primeHeight_le_comap f hf ⟨P,inferInstance⟩

 theorem localization_ringKrullDim_le (f : R →+* S) (hf : f.IsIntegral)
    (P : Ideal S) [P.IsPrime]
    (SP RP : Type*) [CommRing SP] [CommRing RP]
    [Algebra S SP] [IsLocalization.AtPrime SP P]
    [Algebra R RP] [IsLocalization.AtPrime RP (P.comap f)] :
    ringKrullDim SP ≤ ringKrullDim RP := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P SP,
    IsLocalization.AtPrime.ringKrullDim_eq_height (P.comap f) RP]
  exact WithBot.coe_le_coe.mpr (idealHeight_le_comap f hf P)

 theorem affineStalk_ringKrullDim_le (f : R →+* S) (hf : f.IsIntegral)
    (p : PrimeSpectrum S) :
    ringKrullDim ((AlgebraicGeometry.Spec.structureSheaf S).presheaf.stalk p) ≤
      ringKrullDim ((AlgebraicGeometry.Spec.structureSheaf R).presheaf.stalk
        (PrimeSpectrum.comap f p)) := by
  letI : IsLocalization.AtPrime
      ((AlgebraicGeometry.Spec.structureSheaf R).presheaf.stalk (PrimeSpectrum.comap f p))
      (p.asIdeal.comap f) :=
    inferInstanceAs (IsLocalization.AtPrime
      ((AlgebraicGeometry.Spec.structureSheaf R).presheaf.stalk (PrimeSpectrum.comap f p))
      (PrimeSpectrum.comap f p).asIdeal)
  exact localization_ringKrullDim_le f hf p.asIdeal
    ((AlgebraicGeometry.Spec.structureSheaf S).presheaf.stalk p)
    ((AlgebraicGeometry.Spec.structureSheaf R).presheaf.stalk (PrimeSpectrum.comap f p))

end VasiuICM.SaturatedOpenIntegralHeight
#print axioms VasiuICM.SaturatedOpenIntegralHeight.strictMono_primeComap
#print axioms VasiuICM.SaturatedOpenIntegralHeight.idealHeight_le_comap
#print axioms VasiuICM.SaturatedOpenIntegralHeight.affineStalk_ringKrullDim_le
