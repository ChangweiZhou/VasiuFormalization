import RequestProject.Vasiu.WeierstrassCubicInputCover
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Four actual input charts cover the relative square

Take relative products of the two proved standard input charts. These four
open immersions cover the original cubic's relative square, without any
ellipticity assumption or presumed addition operation.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def inputSquareChart (a b : Bool) : Scheme :=
  pullback ((inputProjectiveOpenCover W).f a ≫ structureMorphism W)
    ((inputProjectiveOpenCover W).f b ≫ structureMorphism W)

def inputSquareChartInclusion (a b : Bool) : inputSquareChart W a b ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ ((inputProjectiveOpenCover W).f a)
    ((inputProjectiveOpenCover W).f b) (𝟙 (Spec (CommRingCat.of A)))
    (by rw [Category.comp_id]) (by rw [Category.comp_id])

instance inputSquareChartInclusion_isOpenImmersion (a b : Bool) :
    IsOpenImmersion (inputSquareChartInclusion W a b) := by
  dsimp only [inputSquareChartInclusion]
  infer_instance

/-- The chart image is the intersection of the two actual coordinate preimages. -/
theorem inputSquareChartInclusion_range (a b : Bool) :
    Set.range (inputSquareChartInclusion W a b) =
      pullback.fst (structureMorphism W) (structureMorphism W) ⁻¹'
        Set.range ((inputProjectiveOpenCover W).f a) ∩
      pullback.snd (structureMorphism W) (structureMorphism W) ⁻¹'
        Set.range ((inputProjectiveOpenCover W).f b) :=
  Scheme.Pullback.range_map
    ((inputProjectiveOpenCover W).f a ≫ structureMorphism W)
    ((inputProjectiveOpenCover W).f b ≫ structureMorphism W)
    (structureMorphism W) (structureMorphism W)
    ((inputProjectiveOpenCover W).f a) ((inputProjectiveOpenCover W).f b)
    (𝟙 (Spec (CommRingCat.of A)))
    (by rw [Category.comp_id]) (by rw [Category.comp_id])

@[reassoc (attr := simp)]
theorem inputSquareChartInclusion_fst (a b : Bool) :
    inputSquareChartInclusion W a b ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      pullback.fst ((inputProjectiveOpenCover W).f a ≫ structureMorphism W)
        ((inputProjectiveOpenCover W).f b ≫ structureMorphism W) ≫
        (inputProjectiveOpenCover W).f a := by
  dsimp only [inputSquareChartInclusion]
  simp only [pullback.map, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem inputSquareChartInclusion_snd (a b : Bool) :
    inputSquareChartInclusion W a b ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      pullback.snd ((inputProjectiveOpenCover W).f a ≫ structureMorphism W)
        ((inputProjectiveOpenCover W).f b ≫ structureMorphism W) ≫
        (inputProjectiveOpenCover W).f b := by
  dsimp only [inputSquareChartInclusion]
  simp only [pullback.map, pullback.lift_snd]

/-- The four products of the proved input charts cover the whole relative square. -/
def inputSquareOpenCover :
    (pullback (structureMorphism W) (structureMorphism W)).OpenCover where
  I₀ := Bool × Bool
  X i := inputSquareChart W i.1 i.2
  f i := inputSquareChartInclusion W i.1 i.2
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro p
      have hl : pullback.fst (structureMorphism W) (structureMorphism W) p ∈
          ⨆ i, ((inputProjectiveOpenCover W).f i).opensRange := by
        rw [(inputProjectiveOpenCover W).iSup_opensRange]
        trivial
      have hr : pullback.snd (structureMorphism W) (structureMorphism W) p ∈
          ⨆ i, ((inputProjectiveOpenCover W).f i).opensRange := by
        rw [(inputProjectiveOpenCover W).iSup_opensRange]
        trivial
      obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hl
      obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hr
      have hp : p ∈ Set.range (inputSquareChartInclusion W a b) := by
        rw [inputSquareChartInclusion_range]
        exact ⟨ha, hb⟩
      obtain ⟨q, hq⟩ := hp
      exact ⟨(a,b), q, hq⟩
    · intro i
      infer_instance

theorem inputSquareOpenCover_iSup_range :
    (⨆ i : Bool × Bool, (inputSquareChartInclusion W i.1 i.2).opensRange) = ⊤ :=
  (inputSquareOpenCover W).iSup_opensRange

end VasiuICM.WeierstrassCubic
