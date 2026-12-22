import RequestProject.Reuse.AffineRingHomDescentFromMaximalLifts
import Mathlib.RingTheory.Localization.FractionRing

/-! Own denominator-clearing comparison for the literal local module used in
affine ring-hom descent. No global domain or Noetherian assumption is made.
The only injection is the actual local domain into its fraction field. -/
noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (t : A) (m : Ideal A) [m.IsPrime]

/-- Equality after an injective local coefficient map implies equality in the
actual localization module, provided the generic-open map has the same A-leg. -/
theorem affineAwayLocalCoefficient_eq_of_injective_comparison
    {F : Type*} [CommRing F]
    (i : Localization.AtPrime m →+* F) (hi : Function.Injective i)
    (j : Localization.Away t →+* F)
    (hcomm : ∀ b : A,
      j (algebraMap A (Localization.Away t) b) =
        i (algebraMap A (Localization.AtPrime m) b))
    (a : Localization.AtPrime m) (x : Localization.Away t)
    (hax : i a = j x) :
    affineLocalCoefficientMap A (Localization.Away t) m a =
      LocalizedModule.mkLinearMap m.primeCompl (Localization.Away t) x := by
  let L := LocalizedModule m.primeCompl (Localization.Away t)
  let l := affineLocalCoefficientMap A (Localization.Away t) m
  let k := LocalizedModule.mkLinearMap m.primeCompl (Localization.Away t)
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj t x
  have hb' : algebraMap A (Localization.Away t) (t ^ n) * x =
      algebraMap A (Localization.Away t) b := by
    simpa only [map_pow, mul_comm] using! hb
  have ha : (t ^ n) • a = algebraMap A (Localization.AtPrime m) b := by
    apply hi
    calc
      i ((t ^ n) • a) =
          j (algebraMap A (Localization.Away t) (t ^ n)) * j x := by
        rw [Algebra.smul_def, map_mul, hax, ← hcomm (t ^ n)]
      _ = j (algebraMap A (Localization.Away t) b) := by
        rw [← map_mul, hb']
      _ = i (algebraMap A (Localization.AtPrime m) b) := hcomm b
  have hs : (t ^ n) • l a = (t ^ n) • k x := by
    calc
      (t ^ n) • l a = l ((t ^ n) • a) := (l.map_smul _ _).symm
      _ = k (algebraMap A (Localization.Away t) b) := by
        rw [ha]
        exact affineLocalCoefficientMap_algebraMap A (Localization.Away t) m b
      _ = (t ^ n) • k x := by
        rw [← k.map_smul]
        exact congrArg k (by simpa only [Algebra.smul_def] using! hb'.symm)
  have hu : IsUnit (algebraMap A L (t ^ n)) := by
    change IsUnit ((LocalizedModule.numeratorRingHom (S := m.primeCompl)
      (A := Localization.Away t)) (algebraMap A (Localization.Away t) (t ^ n)))
    rw [map_pow]
    exact ((IsLocalization.Away.algebraMap_isUnit t
      (S := Localization.Away t)).pow n).map _
  have hright : (t ^ n) • k x = algebraMap A L (t ^ n) * k x := by
    change (t ^ n) • LocalizedModule.mk x (1 : m.primeCompl) =
      LocalizedModule.mk (algebraMap A (Localization.Away t) (t ^ n))
        (1 : m.primeCompl) * LocalizedModule.mk x (1 : m.primeCompl)
    rw [LocalizedModule.smul'_mk, LocalizedModule.mk_mul_mk, one_mul,
      Algebra.smul_def]
  apply hu.mul_right_inj.mp
  calc
    algebraMap A L (t ^ n) * l a = (t ^ n) • l a :=
      (Algebra.smul_def (t ^ n) (l a)).symm
    _ = (t ^ n) • k x := hs
    _ = algebraMap A L (t ^ n) * k x := hright

section FractionField
variable [IsDomain (Localization.AtPrime m)]
variable (ht : algebraMap A (Localization.AtPrime m) t ≠ 0)

/-- The actual map from the generic open into the fraction field of A_m. -/
def affineAwayToLocalFraction : Localization.Away t →+*
    FractionRing (Localization.AtPrime m) :=
  IsLocalization.Away.lift t (g :=
    (algebraMap (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))).comp
      (algebraMap A (Localization.AtPrime m)))
    (isUnit_iff_ne_zero.mpr (by
      change algebraMap (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))
        (algebraMap A (Localization.AtPrime m) t) ≠ 0
      exact fun h => ht ((IsFractionRing.injective (Localization.AtPrime m)
        (FractionRing (Localization.AtPrime m))) (h.trans (map_zero _).symm))))

@[simp] theorem affineAwayToLocalFraction_algebraMap (b : A) :
    affineAwayToLocalFraction A t m ht (algebraMap A (Localization.Away t) b) =
      algebraMap (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))
        (algebraMap A (Localization.AtPrime m) b) := by
  exact IsLocalization.Away.lift_eq _ _ _

/-- Canonical local fraction-field equality supplies exactly the local equality
required by affineAwayRingHom_existsUnique_of_maximal_local_lifts. -/
theorem affineAwayLocalCoefficient_eq_of_fraction_eq
    (a : Localization.AtPrime m) (x : Localization.Away t)
    (hax : algebraMap (Localization.AtPrime m) (FractionRing (Localization.AtPrime m)) a =
      affineAwayToLocalFraction A t m ht x) :
    affineLocalCoefficientMap A (Localization.Away t) m a =
      LocalizedModule.mkLinearMap m.primeCompl (Localization.Away t) x :=
  affineAwayLocalCoefficient_eq_of_injective_comparison A t m
    (algebraMap _ _) (IsFractionRing.injective _ _)
    (affineAwayToLocalFraction A t m ht)
    (affineAwayToLocalFraction_algebraMap A t m ht) a x hax

end FractionField
end VasiuICM
#print axioms VasiuICM.affineAwayLocalCoefficient_eq_of_injective_comparison
#print axioms VasiuICM.affineAwayLocalCoefficient_eq_of_fraction_eq
