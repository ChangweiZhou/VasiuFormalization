import RequestProject.Concrete.ReductiveGroupScheme
import RequestProject.Concrete.GeometricReductiveFibres
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# A strong (SGA 3-oriented) split reductive predicate

`AffineGroupHopf.IsReductive` / `IsSplitReductive` (see
`RequestProject/Concrete/ReductiveGroupScheme.lean`) only assert a **weighted
root-generation datum**: flatness, a closed split torus, a finite symmetric set
of nonzero characters, closed `𝔾ₐ`-root embeddings with the right torus
weights, and generation.  That predicate does **not** exclude unipotent
radicals: e.g. `𝔾ₘ ⋉ 𝔾ₐ²` with weights `±1` and commuting root groups
satisfies it although it is solvable.  It also does not imply smoothness,
connected fibres, or that the roots form a root system.

This file supplies a genuinely stronger predicate,
`AffineGroupHopf.IsSplitReductiveSGA3`, defined by a structure
`AffineGroupHopf.SplitReductiveSGA3Datum` that extends the weak datum with:

* `smooth` — the actual `Algebra.Smooth k O(G)` (SGA 3 XIX 2.7: smooth);
* `reductiveGeometricFibres` — the intrinsic
  `AffineGroupHopf.HasReductiveGeometricFibres` of
  `RequestProject/Concrete/GeometricReductiveFibres.lean`: every fibre over an
  algebraically closed field is smooth and connected, and has no nontrivial
  smooth connected functorially normal linearly-unipotent closed subgroup.
  This is what excludes unipotent radicals (e.g. the solvable example above);
* `rootDatum` — a Mathlib `RootDatum` indexed by the roots of the weak datum,
  for the canonical perfect pairing `X*(T) × X_*(T) → ℤ`
  (`Module.Dual.eval ℤ (Fin rank → ℤ)`), whose roots are exactly the weak
  datum's roots: so every root `α` has a coroot `α^∨` with `⟨α, α^∨⟩ = 2`,
  and roots and coroots are stable under the reflections;
* `rootDatum_reduced` — the root datum is reduced.

## What is still missing relative to SGA 3, Exp. XXII (split reductive group)

* **Maximality of the torus** in the geometric fibres, and the statement that
  the given roots are *all* the roots of `(G, T)` (the weight decomposition
  `Lie G = Lie T ⊕ ⊕_α Lie U_α`) — the datum only asserts the listed roots
  occur.
* **Compatibility of the coroots with the group**: `α^∨` is only an abstract
  cocharacter with `⟨α, α^∨⟩ = 2`; it is not required to be the cocharacter
  `𝔾ₘ → ⟨U_α, U_{-α}⟩ ⊆ G` of SGA 3 XX.
* **The open big cell**: generation replaces openness / schematic density of
  `U⁻ × T × U⁺ → G`.
* **Non-split forms**: only the split case is covered (fppf-locally split is
  `RequestProject/Open/FppfLocallySplitReductive.lean`).
* The fibre condition in `HasReductiveGeometricFibres` tests algebraically
  closed fields in the base universe and uses a representation-theoretic
  notion of unipotence (`ClosedSubgroup.IsLinearlyUnipotent`), which is the
  repository's intrinsic replacement for the geometric unipotent radical.

## Witnesses

* `VasiuICM.trivial_isSplitReductiveSGA3` — the trivial group.
* `VasiuICM.GL2TimesGmSGA3.isSplitReductiveSGA3` (in
  `RequestProject/Vasiu/GL2TimesGmSplitReductiveSGA3.lean`) — the exact
  `GL₂ × 𝔾ₘ` integral model over `ℤ_(p)`.
-/

namespace VasiuICM

namespace AffineGroupHopf

universe u v

variable {k : Type u} [CommRing k]

/-! ## Root data on subsets of the character lattice -/

/-- The root datum with no roots on the character lattice `ℤ^r`, for the
canonical pairing with its dual. -/
noncomputable def emptyRootDatum (ι : Type*) [IsEmpty ι] (r : ℕ) :
    RootDatum ι (Fin r → ℤ) (Module.Dual ℤ (Fin r → ℤ)) where
  toLinearMap := Module.Dual.eval ℤ (Fin r → ℤ)
  root := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  coroot := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  root_coroot_two := fun i => isEmptyElim i
  reflectionPerm := fun i => isEmptyElim i
  reflectionPerm_root := fun i => isEmptyElim i
  reflectionPerm_coroot := fun i => isEmptyElim i

theorem emptyRootDatum_isReduced (ι : Type*) [IsEmpty ι] (r : ℕ) :
    (emptyRootDatum ι r).IsReduced :=
  ⟨fun i => isEmptyElim i⟩

section RankOne

variable {r : ℕ} (S : Finset (Fin r → ℤ)) (α : Fin r → ℤ)
  (a : Module.Dual ℤ (Fin r → ℤ))

/-- Negation on a root set of the form `{α, -α}`. -/
def rankOneNeg (hS : ∀ x, x ∈ S ↔ x = α ∨ x = -α) : ↥S ≃ ↥S where
  toFun i := ⟨-i.1, by
    rcases (hS _).1 i.2 with h | h <;> rw [h, hS] <;> simp⟩
  invFun i := ⟨-i.1, by
    rcases (hS _).1 i.2 with h | h <;> rw [h, hS] <;> simp⟩
  left_inv i := by ext1; simp
  right_inv i := by ext1; simp

/-- The coroot attached to an element of `{α, -α}`: `a` on `α`, `-a` on `-α`. -/
noncomputable def rankOneCoroot (i : ↥S) : Module.Dual ℤ (Fin r → ℤ) := by
  classical
  exact if i.1 = α then a else -a

variable {S α a}

theorem alpha_ne_neg_of_two (h : a α = 2) : α ≠ -α := by
  intro he
  have h2 : a (-α) = 2 := by rw [← he]; exact h
  rw [map_neg, h] at h2
  omega

theorem rankOneCoroot_of_eq (i : ↥S) (hi : i.1 = α) : rankOneCoroot S α a i = a := by
  classical
  simp [rankOneCoroot, hi]

theorem rankOneCoroot_of_eq_neg (h : a α = 2) (i : ↥S) (hi : i.1 = -α) :
    rankOneCoroot S α a i = -a := by
  classical
  have : i.1 ≠ α := by rw [hi]; exact (alpha_ne_neg_of_two h).symm
  simp [rankOneCoroot, this]

/-- **The root datum of type `A₁`** on a root set `{α, -α} ⊆ ℤ^r`, given a
cocharacter `a` with `⟨α, a⟩ = 2`; the reflection of each root is negation. -/
noncomputable def rankOneRootDatum (hS : ∀ x, x ∈ S ↔ x = α ∨ x = -α)
    (h : a α = 2) : RootDatum ↥S (Fin r → ℤ) (Module.Dual ℤ (Fin r → ℤ)) where
  toLinearMap := Module.Dual.eval ℤ (Fin r → ℤ)
  root := ⟨Subtype.val, Subtype.val_injective⟩
  coroot := ⟨rankOneCoroot S α a, by
    intro i j hij
    have hne := alpha_ne_neg_of_two h
    ext1
    rcases (hS _).1 i.2 with hi | hi <;> rcases (hS _).1 j.2 with hj | hj
    · rw [hi, hj]
    · exfalso
      rw [rankOneCoroot_of_eq i hi, rankOneCoroot_of_eq_neg h j hj] at hij
      have := LinearMap.congr_fun hij α
      simp only [LinearMap.neg_apply, h] at this
      omega
    · exfalso
      rw [rankOneCoroot_of_eq_neg h i hi, rankOneCoroot_of_eq j hj] at hij
      have := LinearMap.congr_fun hij α
      simp only [LinearMap.neg_apply, h] at this
      omega
    · rw [hi, hj]⟩
  root_coroot_two i := by
    show rankOneCoroot S α a i i.1 = 2
    rcases (hS _).1 i.2 with hi | hi
    · rw [rankOneCoroot_of_eq i hi, hi, h]
    · rw [rankOneCoroot_of_eq_neg h i hi, hi]
      simp [h]
  reflectionPerm _ := rankOneNeg S α hS
  reflectionPerm_root i j := by
    show j.1 - (rankOneCoroot S α a i j.1) • i.1 = -j.1
    rcases (hS _).1 i.2 with hi | hi <;> rcases (hS _).1 j.2 with hj | hj
    · rw [rankOneCoroot_of_eq i hi, hi, hj, h]; module
    · rw [rankOneCoroot_of_eq i hi, hi, hj, map_neg, h]; module
    · rw [rankOneCoroot_of_eq_neg h i hi, hi, hj, LinearMap.neg_apply, h]; module
    · rw [rankOneCoroot_of_eq_neg h i hi, hi, hj, LinearMap.neg_apply, map_neg, h]; module
  reflectionPerm_coroot i j := by
    show rankOneCoroot S α a j - (rankOneCoroot S α a j i.1) • rankOneCoroot S α a i
      = rankOneCoroot S α a (rankOneNeg S α hS j)
    have hne := alpha_ne_neg_of_two h
    have hnj : ∀ (hj : j.1 = α), (rankOneNeg S α hS j).1 = -α := fun hj => by
      show -j.1 = -α
      rw [hj]
    have hnj' : ∀ (hj : j.1 = -α), (rankOneNeg S α hS j).1 = α := fun hj => by
      show -j.1 = α
      rw [hj, neg_neg]
    rcases (hS _).1 i.2 with hi | hi <;> rcases (hS _).1 j.2 with hj | hj
    · rw [rankOneCoroot_of_eq_neg h _ (hnj hj), rankOneCoroot_of_eq j hj,
        rankOneCoroot_of_eq i hi, hi, h]
      module
    · rw [rankOneCoroot_of_eq _ (hnj' hj), rankOneCoroot_of_eq_neg h j hj,
        rankOneCoroot_of_eq i hi, hi, LinearMap.neg_apply, h]
      module
    · rw [rankOneCoroot_of_eq_neg h _ (hnj hj), rankOneCoroot_of_eq j hj,
        rankOneCoroot_of_eq_neg h i hi, hi, map_neg, h]
      module
    · rw [rankOneCoroot_of_eq _ (hnj' hj), rankOneCoroot_of_eq_neg h j hj,
        rankOneCoroot_of_eq_neg h i hi, hi, LinearMap.neg_apply, map_neg, h]
      module

theorem rankOneRootDatum_isReduced (hS : ∀ x, x ∈ S ↔ x = α ∨ x = -α)
    (h : a α = 2) : (rankOneRootDatum hS h).IsReduced := by
  refine ⟨fun i j _ => ?_⟩
  show i.1 = j.1 ∨ i.1 = -j.1
  rcases (hS _).1 i.2 with hi | hi <;> rcases (hS _).1 j.2 with hj | hj <;>
    simp [hi, hj]

end RankOne

/-! ## The strong datum -/

/-- **A strong split reductive datum** (SGA 3-oriented) for a represented
affine group `G` over `k`.

It extends the weak weighted root-generation datum `SplitReductiveDatum G`
with smoothness, smooth connected geometric fibres without nontrivial smooth
connected normal unipotent subgroups, and a reduced root datum (with coroots)
whose roots are exactly the datum's roots.  See the module docstring for what
is still missing relative to SGA 3, Exp. XXII. -/
structure SplitReductiveSGA3Datum (G : AffineGroupHopf.{u, max u v} k)
    extends SplitReductiveDatum G where
  /-- `O(G)` is a smooth `k`-algebra. -/
  smooth : G.IsSmooth
  /-- Geometric fibres are smooth, connected, and have trivial smooth
  connected normal linearly-unipotent subgroups (no unipotent radical). -/
  reductiveGeometricFibres : HasReductiveGeometricFibres.{u, v} G
  /-- A root datum on the roots, for the canonical pairing `X*(T) × X_*(T) → ℤ`. -/
  rootDatum : RootDatum (↥roots) (Fin rank → ℤ) (Module.Dual ℤ (Fin rank → ℤ))
  /-- The pairing is the canonical evaluation pairing. -/
  rootDatum_pairing : rootDatum.toLinearMap = Module.Dual.eval ℤ (Fin rank → ℤ)
  /-- The roots of the root datum are the roots of the weak datum. -/
  rootDatum_root : ∀ α : ↥roots, rootDatum.root α = α.1
  /-- The root datum is reduced. -/
  rootDatum_reduced : rootDatum.IsReduced

/-- **`G` is split reductive in the strong (SGA 3-oriented) sense.** -/
def IsSplitReductiveSGA3 (G : AffineGroupHopf.{u, max u v} k) : Prop :=
  Nonempty (SplitReductiveSGA3Datum.{u, v} G)

namespace IsSplitReductiveSGA3

variable {G : AffineGroupHopf.{u, max u v} k}

/-- The strong predicate implies the weak (root-generation) one. -/
theorem isReductive (h : IsSplitReductiveSGA3.{u, v} G) : IsReductive G :=
  h.elim fun D => ⟨D.toSplitReductiveDatum⟩

theorem isSmooth (h : IsSplitReductiveSGA3.{u, v} G) : G.IsSmooth :=
  h.elim fun D => D.smooth

theorem hasReductiveGeometricFibres (h : IsSplitReductiveSGA3.{u, v} G) :
    HasReductiveGeometricFibres.{u, v} G :=
  h.elim fun D => D.reductiveGeometricFibres

/-- Every root has a coroot pairing to `2` with it. -/
theorem exists_coroot (h : IsSplitReductiveSGA3.{u, v} G) :
    ∃ D : SplitReductiveSGA3Datum.{u, v} G, ∀ α, α ∈ D.roots →
      ∃ c : Module.Dual ℤ (Fin D.rank → ℤ), c α = 2 := by
  obtain ⟨D⟩ := h
  refine ⟨D, fun α hα => ⟨D.rootDatum.coroot ⟨α, hα⟩, ?_⟩⟩
  have h2 := D.rootDatum.root_coroot_two ⟨α, hα⟩
  rw [D.rootDatum_pairing, D.rootDatum_root] at h2
  simpa using! h2

end IsSplitReductiveSGA3

end AffineGroupHopf

/-! ## Witness: the trivial group -/

instance (k : Type u) [CommRing k] (r : ℕ) :
    IsEmpty ↥(AffineGroupHopf.SplitReductiveDatum.roots (splitTorusDatum k r)) := by
  change IsEmpty ↥(∅ : Finset (Fin r → ℤ))
  infer_instance

/-- **The trivial group is split reductive in the strong sense.** -/
noncomputable def trivialSGA3Datum (k : Type u) [CommRing k] :
    AffineGroupHopf.SplitReductiveSGA3Datum.{u, u} (AffineGroupHopf.trivial k) where
  toSplitReductiveDatum := splitTorusDatum k 0
  smooth := by
    change Algebra.Smooth k k
    infer_instance
  reductiveGeometricFibres := AffineGroupHopf.trivial_hasReductiveGeometricFibres k
  rootDatum := AffineGroupHopf.emptyRootDatum _ 0
  rootDatum_pairing := rfl
  rootDatum_root := fun i => isEmptyElim i
  rootDatum_reduced := AffineGroupHopf.emptyRootDatum_isReduced _ 0

theorem trivial_isSplitReductiveSGA3 (k : Type u) [CommRing k] :
    AffineGroupHopf.IsSplitReductiveSGA3.{u, u} (AffineGroupHopf.trivial k) :=
  ⟨trivialSGA3Datum k⟩

end VasiuICM
