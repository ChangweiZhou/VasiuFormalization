import RequestProject.Bridge.StacksReducedLift
import RequestProject.Foundations.NoetherianClosedStabilization
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Noetherian stabilisation of the identifications (step (2) of [De1, 1.15]; Va3 3.2.14, L6d)

Let `X` be an `S`-scheme with `X ×_S X` a Noetherian space and `f_i : X → Y_i` a family of
`S`-morphisms to separated `S`-schemes, indexed by a codirected preorder, with `f_j` factoring
through `f_i` for `i ≤ j` (finer levels identify fewer points). For each `i` the pairs identified
by `f_i` form the closed subset `C_i` of `X ×_S X` (range of the equalizer of the two projections
composed with `f_i`, a closed immersion as `Y_i` is separated). The `C_i` decrease, so they
stabilise at some `i₀`. Then any two `Ω`-points (`Ω` a field) identified by `f_{i₀}` are
identified by every `f_i`: the pair `Spec Ω → X ×_S X` lands in `C_{i₀} ⊆ C_i` and, `Spec Ω`
being reduced, factors through the equalizer at level `i` (Stacks 0356, via the Stacks bridge).

With "pairs identified at every level are equal" (the group-theoretic step,
`DoubleCoset.exists_relating_of_forall`, transported by the complex uniformization) this gives one
level `i₀` at which `f_{i₀}` is injective on `Ω`-points, as in Deligne's outline.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

variable {S X : Scheme.{u}} (sX : X ⟶ S) {ι : Type*} [Preorder ι] [Nonempty ι]
  (Y : ι → Scheme.{u}) (sY : ∀ i, Y i ⟶ S) [hsep : ∀ i, IsSeparated (sY i)]
  (f : ∀ i, X ⟶ Y i) (hf : ∀ i, f i ≫ sY i = sX)

/-- `X ×_S X` over `S`. -/
abbrev pairOver : Over S := Over.mk (pullback.fst sX sX ≫ sX)

/-- The two composites `X ×_S X → Y_i` over `S`. -/
def leftAt (i : ι) : pairOver sX ⟶ Over.mk (sY i) :=
  Over.homMk (pullback.fst sX sX ≫ f i) (by simp [hf])

def rightAt (i : ι) : pairOver sX ⟶ Over.mk (sY i) :=
  Over.homMk (pullback.snd sX sX ≫ f i) (by simp [hf, pullback.condition])

/-- The closed subset of pairs identified by `f_i`. -/
def identifiedAt (i : ι) : Closeds ↥(pullback sX sX) :=
  haveI : IsSeparated (Over.mk (sY i)).hom := hsep i
  ⟨Set.range (equalizer.ι (leftAt sX Y sY f hf i) (rightAt sX Y sY f hf i)).left,
    (Scheme.Hom.isClosedEmbedding _).isClosed_range⟩

theorem mem_identifiedAt_of_factor {i : ι} {T : Scheme.{u}} (π : T ⟶ pullback sX sX)
    (h : π ≫ pullback.fst sX sX ≫ f i = π ≫ pullback.snd sX sX ≫ f i) (t : T) :
    π t ∈ (identifiedAt sX Y sY f hf i : Set ↥(pullback sX sX)) := by
  haveI : IsSeparated (Over.mk (sY i)).hom := hsep i
  let π' : Over.mk (π ≫ pullback.fst sX sX ≫ sX) ⟶ pairOver sX := Over.homMk π
  have hπ' : π' ≫ leftAt sX Y sY f hf i = π' ≫ rightAt sX Y sY f hf i := by
    ext1; simpa [π', leftAt, rightAt] using h
  refine ⟨(equalizer.lift π' hπ').left t, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, equalizer.lift_ι]
  rfl

theorem factor_of_mem_identifiedAt {i : ι} {T : Scheme.{u}} [IsReduced T] (π : T ⟶ pullback sX sX)
    (hπ : Set.range π ⊆ (identifiedAt sX Y sY f hf i : Set ↥(pullback sX sX))) :
    π ≫ pullback.fst sX sX ≫ f i = π ≫ pullback.snd sX sX ≫ f i := by
  haveI : IsSeparated (Over.mk (sY i)).hom := hsep i
  obtain ⟨g, hg⟩ := StacksBridge.exists_lift_of_range_subset
    (equalizer.ι (leftAt sX Y sY f hf i) (rightAt sX Y sY f hf i)).left π hπ
  have hc := congrArg CommaMorphism.left
    (equalizer.condition (leftAt sX Y sY f hf i) (rightAt sX Y sY f hf i))
  simp only [Over.comp_left] at hc
  rw [← hg, Category.assoc, Category.assoc]
  have := congrArg (g ≫ ·) hc
  simpa [leftAt, rightAt] using this

theorem identifiedAt_mono (t : ∀ {i j : ι}, i ≤ j → (Y i ⟶ Y j))
    (ht : ∀ {i j : ι} (h : i ≤ j), f i ≫ t h = f j) :
    Monotone (identifiedAt sX Y sY f hf) := by
  intro i j hij p hp
  obtain ⟨e, rfl⟩ := hp
  haveI : IsSeparated (Over.mk (sY i)).hom := hsep i
  have hc := congrArg CommaMorphism.left
    (equalizer.condition (leftAt sX Y sY f hf i) (rightAt sX Y sY f hf i))
  simp only [Over.comp_left] at hc
  refine mem_identifiedAt_of_factor sX Y sY f hf
    (equalizer.ι (leftAt sX Y sY f hf i) (rightAt sX Y sY f hf i)).left ?_ e
  rw [← ht hij]
  have := congrArg (· ≫ t hij) hc
  simpa [leftAt, rightAt] using this

include sY hsep hf in
/-- **Stabilisation** ([De1, 1.15], outline step (2)). -/
theorem exists_level_identified_forall [NoetherianSpace ↥(pullback sX sX)]
    (hdir : ∀ i j : ι, ∃ k, k ≤ i ∧ k ≤ j) (t : ∀ {i j : ι}, i ≤ j → (Y i ⟶ Y j))
    (ht : ∀ {i j : ι} (h : i ≤ j), f i ≫ t h = f j) :
    ∃ i₀ : ι, ∀ (Ω : Type u) [Field Ω] (a b : Spec (CommRingCat.of Ω) ⟶ X),
      a ≫ f i₀ = b ≫ f i₀ → ∀ i, a ≫ f i = b ≫ f i := by
  obtain ⟨i₀, hi₀⟩ := NoetherianSpace.exists_le_of_monotone_closeds hdir
    (identifiedAt sX Y sY f hf) (identifiedAt_mono sX Y sY f hf t ht)
  refine ⟨i₀, fun Ω _ a b hab i => ?_⟩
  have hs : a ≫ sX = b ≫ sX := by rw [← hf i₀, reassoc_of% hab]
  set π := pullback.lift a b hs
  have h₀ : π ≫ pullback.fst sX sX ≫ f i₀ = π ≫ pullback.snd sX sX ≫ f i₀ := by
    simpa [π] using hab
  have hrange : Set.range π ⊆ (identifiedAt sX Y sY f hf i : Set ↥(pullback sX sX)) := by
    rintro _ ⟨x, rfl⟩
    exact hi₀ i (mem_identifiedAt_of_factor sX Y sY f hf π h₀ x)
  have := factor_of_mem_identifiedAt sX Y sY f hf π hrange
  simpa [π] using this

end VasiuICM.Va3
