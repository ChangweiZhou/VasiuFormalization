import RequestProject.Vasiu.ModularPrimeBaseResidueCharacteristic
import RequestProject.Vasiu.StandardModularUniversalDrinfeldTower
import RequestProject.Vasiu.StandardModularGL2PrincipalLevel

/-! Prime-to-p integers enter the ORIGINAL invertible-level index over the
actual modular reflex-prime local ring and its original coefficient algebra.
No reverse index identification or full-source conclusion is assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularIntegralComponentBase
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

theorem modularBase_natCast_isUnit_of_coprime (p : ℕ) (hp : p.Prime)
    (n : ℕ) (hnp : Nat.Coprime n p) :
    IsUnit (n : (basePrime p hp).localRing) := by
  have hm : (n : ℤ) ∈ intPrimeCompl p hp := by
    change ¬ (p : ℤ) ∣ (n : ℤ)
    intro hd
    exact (hp.coprime_iff_not_dvd.mp hnp.symm) (by exact_mod_cast hd)
  have hu := IsLocalization.map_units (IntLocalizedAt p hp) ⟨(n : ℤ),hm⟩
  have h := hu.map (modularBasePrimeRingEquiv p hp).symm.toMonoidHom
  simpa using! h

theorem integralCoordinate_natCast_isUnit (R : Type) [CommRing R]
    (n : ℕ) (hn : IsUnit (n : R)) : IsUnit (n : CoordinateRing R) := by
  let f : R →+* CoordinateRing R :=
    (algebraMap (AffineRing R) (CoordinateRing R)).comp
      ((Ideal.Quotient.mk (levelIdeal R)).comp MvPolynomial.C)
  have h := hn.map f.toMonoidHom
  change IsUnit (f (n : R)) at h
  rw [map_natCast] at h
  exact h

theorem modularCoordinate_natCast_isUnit_of_coprime (p : ℕ) (hp : p.Prime)
    (n : ℕ) (hnp : Nat.Coprime n p) :
    IsUnit (n : CoordinateRing ((basePrime p hp).localRing)) :=
  integralCoordinate_natCast_isUnit (basePrime p hp).localRing n
    (modularBase_natCast_isUnit_of_coprime p hp n hnp)

def arithmeticPrincipalDrinfeldLevel (p : ℕ) (hp : p.Prime)
    (c : ModularPrincipalLevelIndex p) : UnitDrinfeldLevel ((basePrime p hp).localRing) where
  val := c.val
  two_le := le_trans (by decide : 2 ≤ 3) c.property.1
  isUnit := modularCoordinate_natCast_isUnit_of_coprime p hp c.val c.property.2

@[simp] theorem arithmeticPrincipalDrinfeldLevel_val (p : ℕ) (hp : p.Prime)
    (c : ModularPrincipalLevelIndex p) :
    (arithmeticPrincipalDrinfeldLevel p hp c).val = c.val := rfl

theorem arithmeticPrincipalDrinfeldLevel_le_iff (p : ℕ) (hp : p.Prime)
    (c d : ModularPrincipalLevelIndex p) :
    arithmeticPrincipalDrinfeldLevel p hp c ≤ arithmeticPrincipalDrinfeldLevel p hp d ↔
      c.val ∣ d.val := Iff.rfl

end VasiuICM
#print axioms VasiuICM.modularBase_natCast_isUnit_of_coprime
#print axioms VasiuICM.modularCoordinate_natCast_isUnit_of_coprime
#print axioms VasiuICM.arithmeticPrincipalDrinfeldLevel

#print axioms VasiuICM.integralCoordinate_natCast_isUnit
