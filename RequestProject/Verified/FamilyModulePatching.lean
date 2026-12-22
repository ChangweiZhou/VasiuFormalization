import Mathlib
import RequestProject.Verified.FlatSMulIntersection
import RequestProject.Concrete.FamilyIdealQuotientEqualizer

/-!
# `n`-chart Milnor patching for modules

`RequestProject/Verified/TwoIdealModulePatching.lean` glues module data along a
two-chart closed cover `Spec R = V(I) ∪ V(J)`.  This file treats an arbitrary
family of charts, in the "descent" direction: given a module `M` and a family
of submodules `N i ≤ M` — in the intended application `N i = I i • ⊤`, so that
`M ⧸ N i` is the chart base change `(R / I i) ⊗[R] M` — when is `M` the
equalizer of the chartwise quotients?

The answer is the exact module analogue of the base-ring statement proved in
`RequestProject/Concrete/FamilyIdealQuotientEqualizer.lean`:

* `Compatible N` — the submodule of `∀ i, M ⧸ N i` of families agreeing on
  every pairwise overlap `M ⧸ (N i ⊔ N j)`;
* `fromBase N : M →ₗ[R] Compatible N`, with `ker_fromBase : ker = ⨅ i, N i`,
  so injectivity is exactly the exhaustiveness condition `⨅ i, N i = ⊥`;
* `exists_representative_of_compatible` — every compatible family is
  represented on every finite set of charts, under the distributivity law
  `(⨅ i ∈ s, N i) ⊔ N a = ⨅ i ∈ s, (N i ⊔ N a)`;
* `fromBase_surjective_of_distributive`, `baseEquivCompatible` — for a finite
  index type this exhibits `M` as the equalizer of the chart quotients.

The last section specialises this to a family of ideals acting on a **flat**
module.  The point is that both hypotheses are then inherited from the base
ring: by `Module.Flat.iInf_smul_top_eq_bot` an exhaustive closed cover of
`Spec R` gives `⨅ i, I i • ⊤ = ⊥`, and by
`Module.Flat.smul_top_distributive` the distributivity law for the ideals gives
the distributivity law for the submodules `I i • ⊤`.  So

* `flatBaseEquivCompatibleSMul` — a flat module over a finite exhaustive closed
  cover whose ideals satisfy the distributivity law is the equalizer of its
  chart base changes.

The distributivity hypothesis is not removable even for `M = R`; see
`RequestProject/Concrete/FamilyPatchingObstruction.lean`.
-/

namespace VasiuICM

namespace FamilyModulePatching

universe u v w

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable {ι : Type w} (N : ι → Submodule R M)

/-- The canonical map from the `i`-th chart quotient to the `(i, j)` overlap. -/
def toOverlapLeft (i j : ι) : (M ⧸ N i) →ₗ[R] (M ⧸ (N i ⊔ N j)) :=
  Submodule.mapQ _ _ LinearMap.id (by simpa using! le_sup_left)

/-- The canonical map from the `j`-th chart quotient to the `(i, j)` overlap. -/
def toOverlapRight (i j : ι) : (M ⧸ N j) →ₗ[R] (M ⧸ (N i ⊔ N j)) :=
  Submodule.mapQ _ _ LinearMap.id (by simpa using! le_sup_right)

@[simp]
theorem toOverlapLeft_mk (i j : ι) (x : M) :
    toOverlapLeft N i j (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk x : M ⧸ (N i ⊔ N j)) := rfl

@[simp]
theorem toOverlapRight_mk (i j : ι) (x : M) :
    toOverlapRight N i j (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk x : M ⧸ (N i ⊔ N j)) := rfl

/-- Families of chartwise classes agreeing on every pairwise overlap. -/
def Compatible : Submodule R (∀ i, M ⧸ N i) where
  carrier := {x | ∀ i j, toOverlapLeft N i j (x i) = toOverlapRight N i j (x j)}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro a b ha hb i j
    simpa only [Pi.add_apply, map_add] using! congrArg₂ (· + ·) (ha i j) (hb i j)
  smul_mem' := by
    intro c a ha i j
    simpa only [Pi.smul_apply, map_smul] using! congrArg (c • ·) (ha i j)

/-- The canonical compatible family attached to an element of `M`. -/
def fromBase : M →ₗ[R] Compatible N where
  toFun x := ⟨fun i => Submodule.Quotient.mk x, by intro i j; rfl⟩
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

@[simp]
theorem fromBase_apply (x : M) (i : ι) :
    (fromBase N x).1 i = Submodule.Quotient.mk x := rfl

/-- The kernel of the compatible-family map is the intersection of the chart
submodules. -/
theorem ker_fromBase : LinearMap.ker (fromBase N) = ⨅ i, N i := by
  ext x
  constructor
  · intro hx
    have hval : ∀ i, (Submodule.Quotient.mk x : M ⧸ N i) = 0 := by
      intro i
      have h : (fromBase N x).1 = (0 : Compatible N).1 := congrArg Subtype.val hx
      exact congrFun h i
    exact (Submodule.mem_iInf _).mpr fun i => (Submodule.Quotient.mk_eq_zero _).mp (hval i)
  · intro hx
    apply Subtype.ext
    funext i
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.mem_iInf _).mp hx i)

/-- Under the exhaustiveness condition the compatible-family map is
injective. -/
theorem fromBase_injective (hbot : ⨅ i, N i = ⊥) : Function.Injective (fromBase N) := by
  rw [← LinearMap.ker_eq_bot, ker_fromBase, hbot]

/-- **`n`-fold patching of modules.**  Under the distributivity law
`(⨅ i ∈ s, N i) ⊔ N a = ⨅ i ∈ s, (N i ⊔ N a)`, every family of chartwise
classes that agrees on the pairwise overlaps is represented by a single element
of `M` on every finite set of charts. -/
theorem exists_representative_of_compatible
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, N i) ⊔ N a = ⨅ i ∈ s, (N i ⊔ N a))
    (x : ∀ i, M ⧸ N i)
    (hx : ∀ i j, toOverlapLeft N i j (x i) = toOverlapRight N i j (x j))
    (s : Finset ι) :
    ∃ y : M, ∀ i ∈ s, (Submodule.Quotient.mk y : M ⧸ N i) = x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      obtain ⟨r, hr⟩ := ih
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective (N a) (x a)
      have hpair : ∀ i ∈ s, r - y ∈ N i ⊔ N a := by
        intro i hi
        have h1 : (Submodule.Quotient.mk r : M ⧸ (N i ⊔ N a)) = Submodule.Quotient.mk y := by
          calc (Submodule.Quotient.mk r : M ⧸ (N i ⊔ N a))
              = toOverlapLeft N i a (Submodule.Quotient.mk r) := rfl
            _ = toOverlapLeft N i a (x i) := by rw [hr i hi]
            _ = toOverlapRight N i a (x a) := hx i a
            _ = toOverlapRight N i a (Submodule.Quotient.mk y) := by rw [hy]
            _ = Submodule.Quotient.mk y := rfl
        exact (Submodule.Quotient.eq _).mp h1
      have hmem : r - y ∈ (⨅ i ∈ s, N i) ⊔ N a := by
        rw [hdist a s]
        exact (Submodule.mem_iInf _).mpr fun i =>
          (Submodule.mem_iInf _).mpr fun hi => hpair i hi
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
      refine ⟨r - u, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · have hru : r - u = y + v := by
          have hsum : r - y = u + v := huv.symm
          linear_combination (norm := abel) hsum
        rw [hru, ← hy, Submodule.Quotient.eq]
        simpa using! (N i).neg_mem hv
      · have hui : u ∈ N i :=
          (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hu i) hi
        rw [← hr i hi, Submodule.Quotient.eq]
        simpa using! (N i).neg_mem hui

/-- For a finite family of charts satisfying the distributivity law, every
compatible family of chartwise classes comes from the module. -/
theorem fromBase_surjective_of_distributive [Fintype ι]
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, N i) ⊔ N a = ⨅ i ∈ s, (N i ⊔ N a)) :
    Function.Surjective (fromBase N) := by
  classical
  intro x
  obtain ⟨y, hy⟩ := exists_representative_of_compatible N hdist x.1 x.2 Finset.univ
  exact ⟨y, Subtype.ext (funext fun i => hy i (Finset.mem_univ i))⟩

/-- **The module is the equalizer of its chart quotients.**  For a finite
exhaustive family of chart submodules satisfying the distributivity law, `M` is
exactly the module of families of chartwise classes agreeing on the pairwise
overlaps. -/
noncomputable def baseEquivCompatible [Fintype ι] (hbot : ⨅ i, N i = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, N i) ⊔ N a = ⨅ i ∈ s, (N i ⊔ N a)) :
    M ≃ₗ[R] Compatible N :=
  LinearEquiv.ofBijective (fromBase N)
    ⟨fromBase_injective N hbot, fromBase_surjective_of_distributive N hdist⟩

@[simp]
theorem baseEquivCompatible_apply [Fintype ι] (hbot : ⨅ i, N i = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, N i) ⊔ N a = ⨅ i ∈ s, (N i ⊔ N a))
    (x : M) : baseEquivCompatible N hbot hdist x = fromBase N x := rfl

/-! ## Flat modules over a closed cover of the base -/

section Flat

variable {ι : Type w} [Fintype ι] (I : ι → Ideal R)

/-- **`n`-chart Milnor patching for a flat module.**  Let `Spec R = ⋃ V(I i)`
be a finite exhaustive closed cover whose ideals satisfy the distributivity law
of `n`-fold patching, and let `M` be flat.  Then `M` is the equalizer of its
chart base changes `M ⧸ (I i • ⊤) ≃ (R / I i) ⊗[R] M`: a family of chartwise
elements agreeing on all pairwise overlaps comes from a unique element of `M`.

Both hypotheses are conditions on the base ring only; flatness transports them
to the module. -/
noncomputable def flatBaseEquivCompatibleSMul [Module.Flat R M]
    (hbot : ⨅ i, I i = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    M ≃ₗ[R] Compatible (fun i => I i • (⊤ : Submodule R M)) :=
  baseEquivCompatible _ (Module.Flat.iInf_smul_top_eq_bot I hbot)
    (Module.Flat.smul_top_distributive I hdist)

/-- The chartwise-class map of a flat module over an exhaustive closed cover is
injective: an element of `M` vanishing in every chart vanishes. -/
theorem flat_fromBase_smul_injective [Module.Flat R M] (hbot : ⨅ i, I i = ⊥) :
    Function.Injective (fromBase (fun i => I i • (⊤ : Submodule R M))) :=
  fromBase_injective _ (Module.Flat.iInf_smul_top_eq_bot I hbot)

/-- Two elements of a flat module that agree in every chart of an exhaustive
closed cover are equal. -/
theorem flat_eq_of_forall_sub_mem [Module.Flat R M] (hbot : ⨅ i, I i = ⊥) {x y : M}
    (h : ∀ i, x - y ∈ I i • (⊤ : Submodule R M)) : x = y := by
  have hx : x - y ∈ ⨅ i, (I i • (⊤ : Submodule R M)) := (Submodule.mem_iInf _).mpr h
  rw [Module.Flat.iInf_smul_top_eq_bot I hbot] at hx
  exact sub_eq_zero.mp hx

/-- **Two charts always patch, for any flat module.**  For an exhaustive
two-element closed cover the distributivity law is automatic
(`FamilyIdealQuotientEqualizer.distributive_of_exhaustive`), so a flat module
is unconditionally the equalizer of its two chart base changes. -/
noncomputable def flatBaseEquivCompatibleSMulOfTwoCharts [Module.Flat R M]
    (left right : ι) (exhaustive : ∀ i : ι, i = left ∨ i = right) (hbot : ⨅ i, I i = ⊥) :
    M ≃ₗ[R] Compatible (fun i => I i • (⊤ : Submodule R M)) :=
  flatBaseEquivCompatibleSMul I hbot
    (FamilyIdealQuotientEqualizer.distributive_of_exhaustive I left right exhaustive)

end Flat

end FamilyModulePatching

end VasiuICM
