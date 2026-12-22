import RequestProject.Vasiu.OriginalPrescribedDrinfeldAffineLimit
import RequestProject.Vasiu.ModularCoordinateUnitIndexConverse

/-! Independent rational prescribed moduli objects at exactly prime-to-p
numerical levels. No object is defined as an integral generic fibre. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree

structure AwayRationalDrinfeldIndex (p : ℕ) where
  val : ℕ
  two_le : 2 ≤ val
  three_dvd : 3 ∣ val
  coprime : Nat.Coprime val p

instance (p : ℕ) : Preorder (AwayRationalDrinfeldIndex p) where
  le i j := i.val ∣ j.val
  le_refl i := dvd_refl i.val
  le_trans _ _ _ := dvd_trans

/-- Explicit rational-level subtype; every positive integer is a rational unit. -/
def AwayRationalDrinfeldIndex.toRational {p : ℕ} (i : AwayRationalDrinfeldIndex p) :
    ThreeDivisibleUnitDrinfeldLevel ℚ :=
  ⟨⟨i.val, i.two_le, by
      have hn : (i.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have h := i.two_le; omega)
      simpa only [map_natCast] using! (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℚ (CoordinateRing ℚ))⟩,
    i.three_dvd⟩

def awayRationalNumericalIndexFunctor (p : ℕ) :
    AwayRationalDrinfeldIndex p ⥤ ThreeDivisibleUnitDrinfeldLevel ℚ :=
  (show Monotone (@AwayRationalDrinfeldIndex.toRational p) from fun _ _ h => h).functor

/-- Entirely numerical prime-to-p index; no integral model occurs in this definition. -/
def awayIndependentRationalRingDiagram (p : ℕ) : AwayRationalDrinfeldIndex p ⥤ CommRingCat :=
  awayRationalNumericalIndexFunctor p ⋙ originalPrescribedDrinfeldRingDiagram ℚ

def awayIndependentRationalLimitScheme (p : ℕ) : Scheme :=
  Spec (colimit (awayIndependentRationalRingDiagram p))

/-- The integral index corresponding to a permitted numerical level. -/
def AwayRationalDrinfeldIndex.toOriginal {p : ℕ} (hp : p.Prime)
    (i : AwayRationalDrinfeldIndex p) :
    ThreeDivisibleUnitDrinfeldLevel (ModularCurveLiteralSemantics.basePrime p hp).localRing :=
  ⟨⟨i.val, i.two_le, modularCoordinate_natCast_isUnit_of_coprime p hp i.val i.coprime⟩,
    i.three_dvd⟩

/-- The independent rational diagram may be indexed by the existing original
prime-to-p indices, but its objects are the separately constructed ℚ moduli rings. -/
def originalIndexToRational (R : Type) [CommRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R) : ThreeDivisibleUnitDrinfeldLevel ℚ :=
  ⟨⟨i.val.val, i.val.two_le, by
      have hn : (i.val.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.val.two_le; omega)
      simpa only [map_natCast] using! (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℚ (CoordinateRing ℚ))⟩,
    i.property⟩

def originalIndexToRationalFunctor (R : Type) [CommRing R] :
    ThreeDivisibleUnitDrinfeldLevel R ⥤ ThreeDivisibleUnitDrinfeldLevel ℚ :=
  (show Monotone (originalIndexToRational R) from fun _ _ h => h).functor

/-- Rational moduli construction, not base change of original integral rings. -/
def awayRationalPrescribedRingDiagram (p : ℕ) (hp : p.Prime) :
    ThreeDivisibleUnitDrinfeldLevel (ModularCurveLiteralSemantics.basePrime p hp).localRing ⥤
      CommRingCat :=
  originalIndexToRationalFunctor (ModularCurveLiteralSemantics.basePrime p hp).localRing ⋙
    originalPrescribedDrinfeldRingDiagram ℚ

def awayRationalPrescribedLimitRing (p : ℕ) (hp : p.Prime) : CommRingCat :=
  colimit (awayRationalPrescribedRingDiagram p hp)

def awayRationalPrescribedLimitScheme (p : ℕ) (hp : p.Prime) : Scheme :=
  Spec (awayRationalPrescribedLimitRing p hp)

theorem originalIndexToRational_coprime (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (i : ThreeDivisibleUnitDrinfeldLevel (ModularCurveLiteralSemantics.basePrime p hp).localRing) :
    Nat.Coprime (originalIndexToRational _ i).val.val p :=
  originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val

end VasiuICM
#print axioms VasiuICM.awayRationalPrescribedRingDiagram
#print axioms VasiuICM.awayRationalPrescribedLimitScheme

#print axioms VasiuICM.awayIndependentRationalRingDiagram
#print axioms VasiuICM.awayIndependentRationalLimitScheme
