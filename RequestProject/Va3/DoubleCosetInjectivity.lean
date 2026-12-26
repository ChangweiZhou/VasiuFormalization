import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Order.Directed
import Mathlib.Tactic.Group

/-!
# The group-theoretic step of [De1, 1.15] (Va3 3.2.14, step L6d), centre-free form

Let `A` be a group (`G₂(𝔸_f)`), `Q ≤ A` (the image of `G₂(ℚ)`) acting on a set `X` (the
domain `X₂`), and `A₁ ≤ A` (`G₁(𝔸_f)`). Two pairs `(x, g)`, `(y, h)` are `K`-equivalent when
`y = q • x` and `h = q g k` for some `q ∈ Q`, `k ∈ K`. Let `𝒦` be a directed family of subgroups
`K₂` whose intersection is `K₁ ≤ A₁`. If `(x, g)` and `(y, h)` (with `g, h ∈ A₁`) are
`K₂`-equivalent for every `K₂ ∈ 𝒦`, and for one `K₂⁰ ∈ 𝒦` only finitely many `q ∈ Q` satisfy
`q • x = y`, `q ∈ h K₂⁰ g⁻¹` (finiteness: proper discontinuity of arithmetic groups, an input),
then they are `K₁`-equivalent by an element of `Q ∩ A₁` (which is `G₁(ℚ)` by
`Hom.IsClosedImmersion.exists_pointsMap_eq_of_mapAlg`).

This is the centre-free form: when the centre has infinite arithmetic subgroups the finiteness
fails and [De1, 1.15.2] (Chevalley) is needed; that refinement is not done here.
-/

namespace VasiuICM.Va3.DoubleCoset

variable {A : Type*} [Group A] {X : Type*} [MulAction A X]

/-- The set of `q ∈ Q` relating `(x, g)` to `(y, h)` at level `K`. -/
def relating (Q : Subgroup A) (K : Subgroup A) (x y : X) (g h : A) : Set A :=
  {q | q ∈ Q ∧ q • x = y ∧ ∃ k ∈ K, h = q * g * k}

theorem relating_mono (Q : Subgroup A) {K K' : Subgroup A} (hle : K ≤ K') (x y : X) (g h : A) :
    relating Q K x y g h ⊆ relating Q K' x y g h := by
  rintro q ⟨hq, hqx, k, hk, rfl⟩
  exact ⟨hq, hqx, k, hle hk, rfl⟩

/-- **[De1, 1.15], group-theoretic step (centre-free).** -/
theorem exists_relating_of_forall {ι : Type*} [Nonempty ι] (𝒦 : ι → Subgroup A)
    (hdir : Directed (· ≥ ·) 𝒦) (Q A₁ K₁ : Subgroup A) (hK₁ : (⨅ i, 𝒦 i) = K₁)
    {x y : X} {g h : A}
    (hall : ∀ i, (relating Q (𝒦 i) x y g h).Nonempty)
    (i₀ : ι) (hfin : (relating Q (𝒦 i₀) x y g h).Finite)
    (hK₁A : K₁ ≤ A₁) (hg : g ∈ A₁) (hh : h ∈ A₁) :
    ∃ q ∈ Q, q ∈ A₁ ∧ q • x = y ∧ ∃ k ∈ K₁, h = q * g * k := by
  classical
  -- the family `i ↦ relating (𝒦 i) ∩ relating (𝒦 i₀)` of nonempty subsets of a finite set
  set F := hfin.toFinset
  -- a minimal member among the `relating (𝒦 i)` with `𝒦 i ≤ 𝒦 i₀`
  have key : ∃ q, ∀ i, q ∈ relating Q (𝒦 i) x y g h := by
    by_contra hno
    push_neg at hno
    -- for each `q ∈ F` choose an index where `q` is excluded
    have : ∀ q ∈ F, ∃ i, q ∉ relating Q (𝒦 i) x y g h := fun q _ => hno q
    choose! j hj using this
    -- a common lower bound of `i₀` and all `j q`
    obtain ⟨m, hm⟩ : ∃ m, 𝒦 m ≤ 𝒦 i₀ ∧ ∀ q ∈ F, 𝒦 m ≤ 𝒦 (j q) := by
      induction F using Finset.induction_on with
      | empty => exact ⟨i₀, le_rfl, by simp⟩
      | insert a s ha ih =>
        obtain ⟨m, hm₀, hms⟩ := ih
        obtain ⟨m', hm'1, hm'2⟩ := hdir m (j a)
        refine ⟨m', hm'1.trans hm₀, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hm'2
        · exact hm'1.trans (hms q hq)
    obtain ⟨q, hq⟩ := hall m
    have hqF : q ∈ F := by
      rw [Set.Finite.mem_toFinset]; exact relating_mono Q hm.1 x y g h hq
    exact hj q hqF (relating_mono Q (hm.2 q hqF) x y g h hq)
  obtain ⟨q, hq⟩ := key
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨hqQ, hqx, -⟩ := hq i
  have hk₁ : (q * g)⁻¹ * h ∈ K₁ := by
    rw [← hK₁, Subgroup.mem_iInf]
    intro i
    obtain ⟨-, -, k, hk, hkh⟩ := hq i
    rw [hkh]; simpa [mul_assoc] using hk
  have hqA : q ∈ A₁ := by
    have : q = h * ((q * g)⁻¹ * h)⁻¹ * g⁻¹ := by group
    rw [this]
    exact A₁.mul_mem (A₁.mul_mem hh (A₁.inv_mem (hK₁A hk₁))) (A₁.inv_mem hg)
  exact ⟨q, hqQ, hqA, hqx, (q * g)⁻¹ * h, hk₁, by group⟩

end VasiuICM.Va3.DoubleCoset
