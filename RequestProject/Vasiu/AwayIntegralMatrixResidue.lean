import RequestProject.Vasiu.RationalAwayIntegralResidueReduction
import RequestProject.Vasiu.StandardModularGL2AwayFromPCompactness

/-! Literal integral-matrix residue maps, with actual inverse-pair lifting and
compatible scalar reductions. No surjectivity of these group maps is asserted. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness
variable (p : ℕ) (hp : p.Prime)

def awayIntegralMatrixLift
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp)) :
    Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPIntegralProduct p) :=
  let z := (inversePairMatrixUnit_surjective (hell := hp) g.val g.property).choose
  { val := z.val.1
    inv := z.val.2
    val_inv := z.property.1
    inv_val := z.property.2 }

theorem awayIntegralMatrixLift_spec
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp)) :
    Matrix.GeneralLinearGroup.map (integralRingHom (hell := hp))
      (awayIntegralMatrixLift p hp g) = g.val :=
  (inversePairMatrixUnit_surjective (hell := hp) g.val g.property).choose_spec

theorem awayIntegralMatrixMap_injective :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2)
      (integralRingHom (hell := hp))) := by
  intro a b h
  apply Units.ext
  apply Matrix.map_injective (integralRingHom_injective (hell := hp))
  exact congrArg Units.val h

def awayIntegralMatrixLiftHom :
    generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp) →*
      Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPIntegralProduct p) where
  toFun := awayIntegralMatrixLift p hp
  map_one' := by
    apply awayIntegralMatrixMap_injective p hp
    rw [awayIntegralMatrixLift_spec,map_one]
    rfl
  map_mul' g h := by
    apply awayIntegralMatrixMap_injective p hp
    rw [awayIntegralMatrixLift_spec,map_mul,awayIntegralMatrixLift_spec,
      awayIntegralMatrixLift_spec]
    rfl

def awayIntegralMatrixResidue (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p) :
    generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp) →*
      Matrix.GeneralLinearGroup (Fin 2) (ZMod N) :=
  (Matrix.GeneralLinearGroup.map (rationalAwayIntegralResidue p hp N hN hNp)).comp
    (awayIntegralMatrixLiftHom p hp)

theorem awayIntegralMatrixResidue_reduce (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    (hnp : Nat.Coprime n p) (hmp : Nat.Coprime m p) (hnm : n ∣ m)
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp)) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom hnm (ZMod n))
      (awayIntegralMatrixResidue p hp m hm hmp g) =
      awayIntegralMatrixResidue p hp n hn hnp g := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact rationalAwayIntegralResidue_reduce p hp n m hn hm hnp hmp hnm _

end VasiuICM
#print axioms VasiuICM.awayIntegralMatrixLift_spec
#print axioms VasiuICM.awayIntegralMatrixLiftHom
#print axioms VasiuICM.awayIntegralMatrixResidue_reduce
