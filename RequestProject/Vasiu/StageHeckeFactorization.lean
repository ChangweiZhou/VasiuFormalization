import RequestProject.Vasiu.StageRationalModelProperties
import RequestProject.Vasiu.AwayIndependentRationalLimitReceiver
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Maps from the rational limit to a finite stage factor through a finite stage

The rational moduli limit is `Spec` of a filtered colimit of the stage rings, and each stage
ring is of finite presentation over `ℚ`. So every ring map from a stage ring to the colimit
factors through some stage, and two such factorizations agree at some later stage.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularPeriodUniformization
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree

variable (p : ℕ)

instance awayRationalDrinfeldIndex_isDirectedOrder :
    IsDirectedOrder (AwayRationalDrinfeldIndex p) where
  directed i j := by
    refine ⟨⟨Nat.lcm i.val j.val, ?_, ?_, ?_⟩, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
    · have hpos : 0 < Nat.lcm i.val j.val :=
        Nat.lcm_pos (by have := i.two_le; omega) (by have := j.two_le; omega)
      exact le_trans i.two_le (Nat.le_of_dvd hpos (Nat.dvd_lcm_left _ _))
    · exact dvd_trans i.three_dvd (Nat.dvd_lcm_left _ _)
    · exact Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _) (Nat.coprime_mul_iff_left.mpr ⟨i.coprime, j.coprime⟩)

/-- The level `3` index, which exists when `p ≠ 3`. -/
def awayRationalIndexThree (h3p : Nat.Coprime 3 p) : AwayRationalDrinfeldIndex p :=
  ⟨3, by norm_num, dvd_refl 3, h3p⟩

/-- The structure map of a stage ring over `ℚ`. -/
def stageRatHom (i : AwayRationalDrinfeldIndex p) :
    CommRingCat.of ℚ ⟶ (awayIndependentRationalRingDiagram p).obj i :=
  CommRingCat.ofHom ((algebraMap (StandardModularIntegralLevelThree.CoordinateRing ℚ)
      (awayIndependentRationalStage p i).carrier).comp
      (algebraMap ℚ (StandardModularIntegralLevelThree.CoordinateRing ℚ)))

theorem stageRatHom_finitePresentation (i : AwayRationalDrinfeldIndex p) :
    (stageRatHom p i).hom.FinitePresentation := by
  have hs := stageRationalScheme_smooth p i
  have hl : LocallyOfFinitePresentation (stageRationalScheme p i).hom := inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp hl

/-- The constant cocone of structure maps from `ℚ`. -/
def stageRatTrans : (Functor.const _).obj (CommRingCat.of ℚ) ⟶ awayIndependentRationalRingDiagram p where
  app i := stageRatHom p i
  naturality _ _ _ := by
    ext x
    exact RingHom.congr_fun (RingHom.ext_rat _ _) x

/-- **Factorization through a finite stage.** -/
theorem exists_stage_factor (h3p : Nat.Coprime 3 p) (i : AwayRationalDrinfeldIndex p)
    (g : (awayIndependentRationalRingDiagram p).obj i ⟶ colimit (awayIndependentRationalRingDiagram p)) :
    ∃ (j : AwayRationalDrinfeldIndex p) (g' : (awayIndependentRationalRingDiagram p).obj i ⟶
        (awayIndependentRationalRingDiagram p).obj j),
      g = g' ≫ colimit.ι (awayIndependentRationalRingDiagram p) j := by
  have : Nonempty (AwayRationalDrinfeldIndex p) := ⟨awayRationalIndexThree p h3p⟩
  obtain ⟨j, g', _, hg⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
    (CommRingCat.of ℚ) (awayIndependentRationalRingDiagram p) (stageRatTrans p) (stageRatHom p i)
    (colimit.cocone _) (colimit.isColimit _) (stageRatHom_finitePresentation p i) g
    (fun k => by ext x; exact RingHom.congr_fun (RingHom.ext_rat _ _) x)
  exact ⟨j, g', hg⟩

/-- **Two factorizations agree at a later stage.** -/
theorem exists_stage_eq (h3p : Nat.Coprime 3 p) (i : AwayRationalDrinfeldIndex p)
    {j k : AwayRationalDrinfeldIndex p}
    (a : (awayIndependentRationalRingDiagram p).obj i ⟶ (awayIndependentRationalRingDiagram p).obj j)
    (b : (awayIndependentRationalRingDiagram p).obj i ⟶ (awayIndependentRationalRingDiagram p).obj k)
    (hab : a ≫ colimit.ι (awayIndependentRationalRingDiagram p) j =
      b ≫ colimit.ι (awayIndependentRationalRingDiagram p) k) :
    ∃ (l : AwayRationalDrinfeldIndex p) (hjl : j ⟶ l) (hkl : k ⟶ l),
      a ≫ (awayIndependentRationalRingDiagram p).map hjl =
        b ≫ (awayIndependentRationalRingDiagram p).map hkl := by
  have : Nonempty (AwayRationalDrinfeldIndex p) := ⟨awayRationalIndexThree p h3p⟩
  exact RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit
    (CommRingCat.of ℚ) (awayIndependentRationalRingDiagram p) (stageRatTrans p) (stageRatHom p i)
    (colimit.cocone _) (colimit.isColimit _)
    (RingHom.FiniteType.essFiniteType (RingHom.FiniteType.of_finitePresentation (stageRatHom_finitePresentation p i))) a
    (by ext x; exact RingHom.congr_fun (RingHom.ext_rat _ _) x) b
    (by ext x; exact RingHom.congr_fun (RingHom.ext_rat _ _) x) hab

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_stage_factor
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_stage_eq
