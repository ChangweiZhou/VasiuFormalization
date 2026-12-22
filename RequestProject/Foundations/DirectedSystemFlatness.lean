import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Data.Finset.Order

/-!
# Flatness and faithful flatness pass to directed unions

Informal source reference: `Va3_src/Va3_2003.tex`, 3.2.2 1) and 3.2.3 2) — a pro-étale
cover is the inverse limit of étale covers, and it is faithfully flat; `GST_src/ST.tex`,
§8.2.3.  This is the algebraic half of that statement for affine towers: the coordinate
ring of the limit is a filtered colimit of the coordinate rings of the levels.

The statements are phrased without any categorical colimit.  A module `M` is presented by
a directed system of modules `N i` with compatible maps `g i : N i → M` such that

* every element of `M` comes from some stage (`hrep`), and
* an element of a stage that vanishes in `M` already vanishes at a later stage (`hker`).

This is what a filtered colimit in a concrete category whose forgetful functor preserves
filtered colimits provides.

## Contents

* `DirectedSystemFlatness.exists_stage_of_finite`, `exists_stage_of_finset` — finitely
  many elements come from one stage.
* `Module.Flat.of_directedSystem` — a directed union of flat modules is flat (equational
  criterion, [Stacks 00HK]).
* `Module.FaithfullyFlat.of_directedSystem` — a directed union of faithfully flat
  algebras is faithfully flat.
* `DirectedSystemFlatness.comap_surjective` — hence its prime spectrum maps onto that of
  the base.
-/

namespace VasiuICM
namespace DirectedSystemFlatness

universe uR uM uN uι

variable {R : Type uR} [CommRing R]
variable {ι : Type uι} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]

section Module

variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (N : ι → Type uN) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable (g : ∀ i, N i →ₗ[R] M) (t : ∀ i j, i ≤ j → N i →ₗ[R] N j)

/-- A finite family of elements of a directed union comes from one common stage. -/
theorem exists_stage_of_finite
    (hgt : ∀ i j (h : i ≤ j) (n : N i), g j (t i j h n) = g i n)
    (hrep : ∀ m : M, ∃ i, ∃ n : N i, g i n = m)
    {l : ℕ} (x : Fin l → M) :
    ∃ i, ∃ n : Fin l → N i, ∀ k, g i (n k) = x k := by
  classical
  choose s y hy using fun k => hrep (x k)
  obtain ⟨i, hi⟩ := Finset.exists_le (Finset.univ.image s)
  have hsi : ∀ k, s k ≤ i := fun k => hi _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  exact ⟨i, fun k => t (s k) i (hsi k) (y k), fun k => by rw [hgt, hy]⟩

/-- A finite set of elements of a directed union comes from one common stage. -/
theorem exists_stage_of_finset
    (hgt : ∀ i j (h : i ≤ j) (n : N i), g j (t i j h n) = g i n)
    (hrep : ∀ m : M, ∃ i, ∃ n : N i, g i n = m)
    (s : Finset M) :
    ∃ i, ∃ n : M → N i, ∀ m ∈ s, g i (n m) = m := by
  classical
  choose σ y hy using hrep
  obtain ⟨i, hi⟩ := Finset.exists_le (s.image σ)
  refine ⟨i, fun m => if hm : m ∈ s then
    t (σ m) i (hi _ (Finset.mem_image_of_mem _ hm)) (y m) else 0, fun m hm => ?_⟩
  simp only [dif_pos hm, hgt, hy]

/-- **A directed union of flat modules is flat**, by the equational criterion: a relation
in `M` comes from a relation at a stage, which is trivial there because that stage is
flat, and trivial relations map to trivial relations. -/
theorem _root_.Module.Flat.of_directedSystem [∀ i, Module.Flat R (N i)]
    (hgt : ∀ i j (h : i ≤ j) (n : N i), g j (t i j h n) = g i n)
    (hrep : ∀ m : M, ∃ i, ∃ n : N i, g i n = m)
    (hker : ∀ i (n : N i), g i n = 0 → ∃ j, ∃ h : i ≤ j, t i j h n = 0) :
    Module.Flat R M := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {f} {x} hfx => ?_
  obtain ⟨i, n, hn⟩ := exists_stage_of_finite N g t hgt hrep x
  have hzero : g i (∑ k, f k • n k) = 0 := by
    simp only [map_sum, map_smul, hn, hfx]
  obtain ⟨j, hij, hj⟩ := hker i _ hzero
  have hrel : ∑ k, f k • t i j hij (n k) = 0 := by
    simpa only [map_sum, map_smul] using! hj
  obtain ⟨k, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  refine ⟨k, a, fun c => g j (y c), fun c => ?_, ha⟩
  have hyc : t i j hij (n c) = ∑ d, a c d • y d := hy c
  rw [← hn c, ← hgt i j hij, hyc]
  simp only [map_sum, map_smul]

end Module

section Algebra

variable {B : Type uM} [CommRing B] [Algebra R B]
variable (A : ι → Type uN) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
variable (g : ∀ i, A i →ₐ[R] B) (t : ∀ i j, i ≤ j → A i →ₐ[R] A j)

/-- **A directed union of faithfully flat algebras is faithfully flat.**

Flatness is `Module.Flat.of_directedSystem`.  For properness: if `I • B = B` for a proper
ideal `I`, then `1 = ∑ cₓ x` with each `x` the image of an element of `I`; this finite
equation already holds at some stage, where it contradicts faithful flatness of that
stage. -/
theorem _root_.Module.FaithfullyFlat.of_directedSystem [∀ i, Module.FaithfullyFlat R (A i)]
    (hgt : ∀ i j (h : i ≤ j) (a : A i), g j (t i j h a) = g i a)
    (hrep : ∀ b : B, ∃ i, ∃ a : A i, g i a = b)
    (hker : ∀ i (a : A i), g i a = 0 → ∃ j, ∃ h : i ≤ j, t i j h a = 0) :
    Module.FaithfullyFlat R B := by
  classical
  have hflat : Module.Flat R B :=
    Module.Flat.of_directedSystem A (fun i => (g i).toLinearMap)
      (fun i j h => (t i j h).toLinearMap) hgt hrep hker
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R B).2 ⟨hflat, fun I hI hIB => ?_⟩
  have h1 : (1 : B) ∈ Ideal.span (algebraMap R B '' I) := by
    have : (1 : B) ∈ I • (⊤ : Submodule R B) := by rw [hIB]; exact Submodule.mem_top
    rw [Ideal.smul_top_eq_map] at this
    exact this
  obtain ⟨T, hT, h1T⟩ := Submodule.mem_span_finite_of_mem_span h1
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 h1T
  choose! r hrI hrx using fun x (hx : x ∈ T) => (hT hx : x ∈ algebraMap R B '' I)
  obtain ⟨i, a, ha⟩ := exists_stage_of_finset A (fun i => (g i).toLinearMap)
    (fun i j h => (t i j h).toLinearMap) hgt hrep (T.image c)
  have ha' : ∀ x ∈ T, g i (a (c x)) = c x := fun x hx =>
    ha _ (Finset.mem_image_of_mem _ hx)
  let e : A i := ∑ x ∈ T, a (c x) * algebraMap R (A i) (r x)
  have hge : g i e = 1 := by
    rw [← hc]
    simp only [e, map_sum, map_mul, AlgHom.commutes]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [ha' x hx, hrx x hx, smul_eq_mul]
  obtain ⟨j, hij, hj⟩ := hker i (e - 1) (by rw [map_sub, hge, map_one, sub_self])
  have hte : t i j hij e = 1 := by
    rw [map_sub, map_one, sub_eq_zero] at hj
    exact hj
  have hmem : (1 : A j) ∈ I.map (algebraMap R (A j)) := by
    rw [← hte]
    simp only [e, map_sum, map_mul, AlgHom.commutes]
    exact Submodule.sum_mem _ fun x hx =>
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hrI x hx))
  have htop : I • (⊤ : Submodule R (A j)) = ⊤ := by
    rw [Ideal.smul_top_eq_map, (Ideal.eq_top_iff_one _).2 hmem]
    exact Submodule.restrictScalars_top R (A j) (A j)
  exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R (A j)).1 inferInstance).2 I hI htop

/-- **A directed union of faithfully flat algebras is surjective on prime spectra.** -/
theorem comap_surjective [∀ i, Module.FaithfullyFlat R (A i)]
    (hgt : ∀ i j (h : i ≤ j) (a : A i), g j (t i j h a) = g i a)
    (hrep : ∀ b : B, ∃ i, ∃ a : A i, g i a = b)
    (hker : ∀ i (a : A i), g i a = 0 → ∃ j, ∃ h : i ≤ j, t i j h a = 0) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R B)) := by
  haveI := Module.FaithfullyFlat.of_directedSystem A g t hgt hrep hker
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat

end Algebra

end DirectedSystemFlatness
end VasiuICM
