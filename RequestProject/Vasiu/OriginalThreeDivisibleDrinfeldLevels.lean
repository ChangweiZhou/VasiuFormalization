import RequestProject.Vasiu.StandardModularUniversalDrinfeldTower
import RequestProject.Vasiu.StandardModularUniversalCoordinateMarking

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The three-divisible part of the ORIGINAL invertible-level index. It is
nonempty, directed, and order-cofinal by multiplication by three. These are
integer divisibility levels, not an identification with compact-open adelic
levels or an assertion that a 3-power sequence is cofinal among all levels. -/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def ThreeDivisibleUnitDrinfeldLevel := {i : UnitDrinfeldLevel R // 3 ∣ i.val}

instance : Preorder (ThreeDivisibleUnitDrinfeldLevel R) :=
  inferInstanceAs (Preorder {i : UnitDrinfeldLevel R // 3 ∣ i.val})

def originalUnitDrinfeldLevelThree : ThreeDivisibleUnitDrinfeldLevel R :=
  ⟨⟨3,by decide,by simpa only [Nat.cast_ofNat] using! coordinateThree_isUnit R⟩,dvd_refl 3⟩

instance : Nonempty (ThreeDivisibleUnitDrinfeldLevel R) :=
  ⟨originalUnitDrinfeldLevelThree R⟩

def originalUnitDrinfeldLevelTimesThree (i : UnitDrinfeldLevel R) :
    ThreeDivisibleUnitDrinfeldLevel R :=
  ⟨⟨i.val * 3,le_trans i.two_le (Nat.le_mul_of_pos_right _ (by decide)),
    by simpa only [Nat.cast_mul,Nat.cast_ofNat] using! i.isUnit.mul (coordinateThree_isUnit R)⟩,
    dvd_mul_left 3 i.val⟩

theorem originalUnitDrinfeldLevel_le_timesThree (i : UnitDrinfeldLevel R) :
    i ≤ (originalUnitDrinfeldLevelTimesThree R i).val :=
  dvd_mul_right i.val 3

instance : IsDirected (ThreeDivisibleUnitDrinfeldLevel R) (· ≤ ·) where
  directed i j := by
    let k : ThreeDivisibleUnitDrinfeldLevel R :=
      ⟨⟨i.val.val * j.val.val,le_trans i.val.two_le
          (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 2) j.val.two_le)),
        by simpa only [Nat.cast_mul] using! i.val.isUnit.mul j.val.isUnit⟩,
        dvd_mul_of_dvd_left i.property j.val.val⟩
    exact ⟨k,dvd_mul_right _ _,dvd_mul_left _ _⟩

theorem threeDivisibleUnitDrinfeldLevel_inclusion_monotone :
    Monotone (fun i : ThreeDivisibleUnitDrinfeldLevel R => i.val) :=
  fun _ _ h => h

/-- Explicit order-cofinality witness, in the original divisibility preorder. -/
theorem threeDivisibleUnitDrinfeldLevel_order_cofinal (i : UnitDrinfeldLevel R) :
    ∃ j : ThreeDivisibleUnitDrinfeldLevel R, i ≤ j.val :=
  ⟨originalUnitDrinfeldLevelTimesThree R i,originalUnitDrinfeldLevel_le_timesThree R i⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalUnitDrinfeldLevel_le_timesThree
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.threeDivisibleUnitDrinfeldLevel_order_cofinal
