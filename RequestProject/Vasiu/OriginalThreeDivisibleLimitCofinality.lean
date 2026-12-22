import RequestProject.Vasiu.OriginalThreeDivisibleDrinfeldLevels

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-!
The SAME unrestricted universal Drinfeld limit is determined by its actual
three-divisible levels. The proof constructs the extension of a compatible
family by multiplication by three and proves uniqueness on every level.

Three-divisible levels are not three-power levels. This does not identify
unrestricted level schemes with prescribed level-three fibres, construct a
full adelic action, identify a Shimura generic fibre, or prove healthy EP.
-/
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory

variable (R : Type) [CommRing R]

theorem originalUnitDrinfeldLevelTimesThree_monotone :
    Monotone (originalUnitDrinfeldLevelTimesThree R) := by
  intro i j hij
  change i.val * 3 ∣ j.val * 3
  exact mul_dvd_mul hij (dvd_refl 3)

/-- Extend a family from actual three-divisible levels to every invertible
level, using the original section-scaling transition from `3*i` to `i`. -/
def threeDivisibleDrinfeldConeFamily {Z : Scheme}
    (g : ∀ i : ThreeDivisibleUnitDrinfeldLevel R,
      Z ⟶ (universalDrinfeldTower R).obj i.val)
    (i : UnitDrinfeldLevel R) : Z ⟶ (universalDrinfeldTower R).obj i :=
  g (originalUnitDrinfeldLevelTimesThree R i) ≫
    (universalDrinfeldTower R).transition (originalUnitDrinfeldLevel_le_timesThree R i)

theorem threeDivisibleDrinfeldConeFamily_compat {Z : Scheme}
    (g : ∀ i : ThreeDivisibleUnitDrinfeldLevel R,
      Z ⟶ (universalDrinfeldTower R).obj i.val)
    (hg : ∀ {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j),
      g j ≫ (universalDrinfeldTower R).transition h = g i)
    {i j : UnitDrinfeldLevel R} (h : i ≤ j) :
    threeDivisibleDrinfeldConeFamily R g j ≫
      (universalDrinfeldTower R).transition h =
        threeDivisibleDrinfeldConeFamily R g i := by
  have ht := originalUnitDrinfeldLevelTimesThree_monotone R h
  unfold threeDivisibleDrinfeldConeFamily
  rw [Category.assoc, LevelModuli.PrincipalLevelTower.transition_comp]
  rw [← hg ht, Category.assoc, LevelModuli.PrincipalLevelTower.transition_comp]

theorem threeDivisibleDrinfeldConeFamily_at_threeDivisible {Z : Scheme}
    (g : ∀ i : ThreeDivisibleUnitDrinfeldLevel R,
      Z ⟶ (universalDrinfeldTower R).obj i.val)
    (hg : ∀ {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j),
      g j ≫ (universalDrinfeldTower R).transition h = g i)
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    threeDivisibleDrinfeldConeFamily R g i.val = g i := by
  exact hg (show i ≤ originalUnitDrinfeldLevelTimesThree R i.val from
    originalUnitDrinfeldLevel_le_timesThree R i.val)

/-- Cofinality on the actual carriers and projections, not merely on the
integer indices: three-divisible legs determine a unique map to the SAME
universal inverse limit. -/
theorem universalDrinfeldLimit_existsUnique_lift_threeDivisible {Z : Scheme}
    (g : ∀ i : ThreeDivisibleUnitDrinfeldLevel R,
      Z ⟶ (universalDrinfeldTower R).obj i.val)
    (hg : ∀ {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j),
      g j ≫ (universalDrinfeldTower R).transition h = g i) :
    ∃! v : Z ⟶ universalDrinfeldLimit R,
      ∀ i : ThreeDivisibleUnitDrinfeldLevel R,
        v ≫ (universalDrinfeldTower R).proj i.val = g i := by
  obtain ⟨v, hv, huniq⟩ := universalDrinfeldLimit_existsUnique_lift R
    (threeDivisibleDrinfeldConeFamily R g)
    (fun h => threeDivisibleDrinfeldConeFamily_compat R g hg h)
  refine ⟨v, fun i => ?_, fun w hw => ?_⟩
  · rw [hv, threeDivisibleDrinfeldConeFamily_at_threeDivisible R g hg]
  · apply huniq w
    intro i
    rw [← (universalDrinfeldTower R).proj_transition
      (originalUnitDrinfeldLevel_le_timesThree R i), ← Category.assoc,
      hw (originalUnitDrinfeldLevelTimesThree R i)]
    rfl

/-- Equality into the full original universal limit can be tested only at
the cofinal three-divisible projections. -/
theorem universalDrinfeldLimit_hom_ext_threeDivisible {Z : Scheme}
    {f g : Z ⟶ universalDrinfeldLimit R}
    (h : ∀ i : ThreeDivisibleUnitDrinfeldLevel R,
      f ≫ (universalDrinfeldTower R).proj i.val =
        g ≫ (universalDrinfeldTower R).proj i.val) : f = g := by
  have hc : ∀ {i j : ThreeDivisibleUnitDrinfeldLevel R} (hij : i ≤ j),
      (g ≫ (universalDrinfeldTower R).proj j.val) ≫
        (universalDrinfeldTower R).transition hij =
          g ≫ (universalDrinfeldTower R).proj i.val := by
    intro i j hij
    rw [Category.assoc, LevelModuli.PrincipalLevelTower.proj_transition]
  obtain ⟨v, hv, hu⟩ := universalDrinfeldLimit_existsUnique_lift_threeDivisible R
    (fun i => g ≫ (universalDrinfeldTower R).proj i.val) hc
  exact (hu f h).trans (hu g (fun _ => rfl)).symm

end VasiuICM.StandardModularUniversalProjectiveCurve

#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.universalDrinfeldLimit_existsUnique_lift_threeDivisible
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.universalDrinfeldLimit_hom_ext_threeDivisible
