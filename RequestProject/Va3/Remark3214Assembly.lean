import RequestProject.Va3.KernelPairStabilization
import RequestProject.Foundations.ClosedImmersionFiniteUnramifiedInjective

/-!
# [De1, 1.15] assembled for a tower of comparison maps (Va3 3.2.14)

For a source `X` over `S` (`X ×_S X` Noetherian) and comparison maps `f_i : X → Y_i` to separated
`S`-schemes, indexed by a codirected family of target levels, with `f_j` factoring through `f_i`
for `i ≤ j`: if every `f_i` is finite and unramified (Deligne's outline, step (1)), and two
`Ω`-points identified at every level are equal (the infinite-level injectivity, steps (2)–(3)),
then some `f_{i₀}` is a closed immersion.

For Shimura varieties `X = Sh_{K₁}(G₁)`, `Y_i = Sh_{K₂}(G₂)_{E₁}` with `K₂` running over the levels
pulling back to `K₁` (`CompactOpenSubgroup.PullbackLevels`). The infinite-level injectivity on
`ℂ`-points is `DoubleCoset.exists_relating_of_forall` transported by the complex uniformization;
the repository's boundary does not yet carry the level-change maps of the generic Shimura
varieties or the compatibility of the uniformization with `finiteMapFunctoriality`, so this
theorem is stated for an abstract tower.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

theorem exists_isClosedImmersion_of_tower {S X : Scheme.{u}} (sX : X ⟶ S) {ι : Type*}
    [Preorder ι] [Nonempty ι] (Y : ι → Scheme.{u}) (sY : ∀ i, Y i ⟶ S)
    [∀ i, IsSeparated (sY i)] (f : ∀ i, X ⟶ Y i) (hf : ∀ i, f i ≫ sY i = sX)
    [NoetherianSpace ↥(pullback sX sX)]
    (hdir : ∀ i j : ι, ∃ k, k ≤ i ∧ k ≤ j) (t : ∀ {i j : ι}, i ≤ j → (Y i ⟶ Y j))
    (ht : ∀ {i j : ι} (h : i ≤ j), f i ≫ t h = f j)
    [∀ i, IsFinite (f i)] [∀ i, FormallyUnramified (f i)]
    (hlim : ∀ (Ω : Type u) [Field Ω] (a b : Spec (CommRingCat.of Ω) ⟶ X),
      (∀ i, a ≫ f i = b ≫ f i) → a = b) :
    ∃ i₀ : ι, IsClosedImmersion (f i₀) := by
  obtain ⟨i₀, hi₀⟩ := exists_level_identified_forall sX Y sY f hf hdir t ht
  refine ⟨i₀, ?_⟩
  have hinj : ∀ (K : Type u) [Field K], Function.Injective
      (fun g : Spec (CommRingCat.of K) ⟶ X ↦ g ≫ f i₀) :=
    fun K _ a b hab => hlim K a b (hi₀ K a b hab)
  have : UniversallyInjective (f i₀) :=
    ((tfae_universallyInjective (f i₀)).out 1 2).mpr hinj
  exact isClosedImmersion_of_isFinite_of_formallyUnramified_of_universallyInjective _

end VasiuICM.Va3
