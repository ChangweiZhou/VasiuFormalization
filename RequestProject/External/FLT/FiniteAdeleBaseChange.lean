import RequestProject.External.FLT.AdicCompletionEmbedding
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

-- Mathlib v4.31: instance search on adic completions and adeles is slower.
set_option synthInstance.maxHeartbeats 400000

/-!
# Functoriality of the finite adèle ring along an integral extension

`RequestProject/External/FLT/AdicCompletionEmbedding.lean` constructs, for a
prime `w` of `B` contracting to a prime `v` of `A`, the continuous embedding
`F_v ↪ L_w` of the adic completions and proves that it preserves *and reflects*
integrality.  This module assembles those local embeddings into a single ring
homomorphism

`A_{F,f} ⟶ A_{L,f}`

of finite adèle rings.  The only new arithmetic input is that a prime of `B`
contracts to a prime of `A` of height one (integrality), and that only finitely
many primes of `B` lie over a fixed prime of `A`, so that the "integral at
almost every place" condition is preserved.

This is the functoriality step recorded in `CURRENT_FRONTIER.md` as the
prerequisite for identifying the tensor source `K ⊗_ℚ A_{ℚ,f}` of the CM reflex
norm with the actual finite ideles of the CM field `K`.

Main definitions and results.

* `VasiuICM.FiniteAdeleBaseChange.below` — the contraction `w ↦ w ∩ A` as a map
  of height-one spectra;
* `finite_fiber_below` — each fibre of `below` is finite (finiteness of the set
  of primes over a fixed prime);
* `mapAdeles` — the induced ring homomorphism `A_{F,f} →+* A_{L,f}`;
* `mapAdeles_apply_coe` — its value at a place `w` is the local embedding
  applied to the coordinate at `w ∩ A`;
* `mapAdeles_diagonal` — it is compatible with the two diagonal embeddings, i.e.
  the square with `F → L` commutes;
* `mapAdeles_apply_of_comap` — its coordinate at a place `w` lying over a
  prescribed place `v`;
* `evalPlace`, `evalPlaceAlg`, `evalPlace_surjective` — evaluation of a finite
  adèle at a single place, as a surjective algebra homomorphism;
* `mapAdeles_continuous` — the base-change map is continuous for the
  restricted-product topologies.
-/

noncomputable section

open IsDedekindDomain

namespace VasiuICM.FiniteAdeleBaseChange

section Eval

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (F : Type*) [Field F] [Algebra R F]
  [IsFractionRing R F]

/-- **Evaluation of a finite adèle at a single place**, as a ring
homomorphism `A_{F,f} →+* F_v`. -/
def evalPlace (v : HeightOneSpectrum R) : FiniteAdeleRing R F →+* v.adicCompletion F where
  toFun x := x v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem evalPlace_apply (v : HeightOneSpectrum R) (x : FiniteAdeleRing R F) :
    evalPlace R F v x = x v := rfl

/-- Evaluation at a place is a homomorphism of `F`-algebras. -/
def evalPlaceAlg (v : HeightOneSpectrum R) : FiniteAdeleRing R F →ₐ[F] v.adicCompletion F where
  __ := evalPlace R F v
  commutes' _ := rfl

@[simp]
theorem evalPlaceAlg_apply (v : HeightOneSpectrum R) (x : FiniteAdeleRing R F) :
    evalPlaceAlg R F v x = x v := rfl

/-- **Evaluation at a place is surjective**: an element of `F_v` is the `v`-th
coordinate of the finite adèle which is that element at `v` and zero elsewhere,
which is integral outside the single place `v`. -/
theorem evalPlace_surjective (v : HeightOneSpectrum R) :
    Function.Surjective (evalPlace R F v) := by
  classical
  intro c
  refine ⟨⟨Function.update (0 : (u : HeightOneSpectrum R) → u.adicCompletion F) v c, ?_⟩, ?_⟩
  · rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton v).subset ?_
    intro u hu
    simp only [Set.mem_setOf_eq] at hu
    by_contra hne
    exact hu (by
      simp only [Function.update_of_ne (by simpa using! hne), Pi.zero_apply]
      exact zero_mem _)
  · show Function.update (0 : (u : HeightOneSpectrum R) → u.adicCompletion F) v c v = c
    simp

end Eval

variable {A B : Type*} [CommRing A] [CommRing B] [IsDedekindDomain A] [IsDedekindDomain B]
  [Algebra A B] [Algebra.IsIntegral A B] [FaithfulSMul A B]

/-- The contraction of a height-one prime of `B` to a height-one prime of `A`.

Its ideal is the honest contraction `w ∩ A`; it is prime because contractions of
primes are prime, and nonzero because `B` is integral over `A` (a prime whose
contraction vanishes is itself zero). -/
def below (w : HeightOneSpectrum B) : HeightOneSpectrum A where
  asIdeal := w.asIdeal.comap (algebraMap A B)
  isPrime := by
    haveI := w.isPrime
    exact Ideal.comap_isPrime _ _
  ne_bot := fun h => w.ne_bot (Ideal.eq_bot_of_comap_eq_bot h)

omit [FaithfulSMul A B] in
@[simp]
theorem below_asIdeal (w : HeightOneSpectrum B) :
    (below (A := A) w).asIdeal = w.asIdeal.comap (algebraMap A B) := rfl

/-- Only finitely many primes of `B` contract to a given prime of `A`: they are
among the finitely many primes over it. -/
theorem finite_fiber_below (v : HeightOneSpectrum A) :
    {w : HeightOneSpectrum B | below (A := A) w = v}.Finite := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  have hfin : (Ideal.primesOver v.asIdeal B).Finite := primesOver_finite v.asIdeal B
  apply Set.Finite.of_finite_image (f := HeightOneSpectrum.asIdeal)
  · refine hfin.subset ?_
    rintro I ⟨w, hw, rfl⟩
    exact ⟨w.isPrime, ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩⟩
  · intro x _ y _ h
    exact HeightOneSpectrum.ext h

/-- The preimage under `below` of a finite set of primes of `A` is finite. -/
theorem finite_preimage_below {S : Set (HeightOneSpectrum A)} (hS : S.Finite) :
    (below (A := A) (B := B) ⁻¹' S).Finite := by
  have : (below (A := A) (B := B) ⁻¹' S) = ⋃ v ∈ S, {w | below (A := A) w = v} := by
    ext w; simp [Set.mem_preimage]
  rw [this]
  exact hS.biUnion fun v _ => finite_fiber_below v

variable (F L : Type*) [Field F] [Field L] [Algebra A F] [IsFractionRing A F]
  [Algebra B L] [IsFractionRing B L] [Algebra F L] [Algebra A L]
  [IsScalarTower A F L] [IsScalarTower A B L]

/-- The local embedding `F_{w ∩ A} ↪ L_w` of adic completions attached to a
prime `w` of `B`. -/
def localEmbedding (w : HeightOneSpectrum B) :
    (below (A := A) w).adicCompletion F →+* w.adicCompletion L :=
  CMValuationBaseChange.completionEmbedding (A := A) (B := B) (below (A := A) w) w rfl
    (FaithfulSMul.algebraMap_injective A B) F L

theorem localEmbedding_integral_iff (w : HeightOneSpectrum B)
    (x : (below (A := A) w).adicCompletion F) :
    localEmbedding F L w x ∈ w.adicCompletionIntegers L ↔
      x ∈ (below (A := A) w).adicCompletionIntegers F :=
  CMValuationBaseChange.completionEmbedding_integral_iff (A := A) (B := B)
    (below (A := A) w) w rfl (FaithfulSMul.algebraMap_injective A B) F L x

/-- On the image of `F` the local embedding is the field embedding `F ↪ L`. -/
theorem localEmbedding_coe (w : HeightOneSpectrum B) (t : F) :
    localEmbedding F L w (t : (below (A := A) w).adicCompletion F) =
      ((algebraMap F L t : L) : w.adicCompletion L) := by
  rw [localEmbedding, CMValuationBaseChange.completionEmbedding_coe]
  rfl

/-- **Functoriality of the finite adèle ring along an integral extension of
Dedekind domains.**  The place-by-place local embeddings assemble into a ring
homomorphism `A_{F,f} →+* A_{L,f}`: the family stays integral at all but finitely
many places because integrality is reflected by the local embeddings and every
prime of `A` has only finitely many primes of `B` above it. -/
def mapAdeles : FiniteAdeleRing A F →+* FiniteAdeleRing B L where
  toFun x := ⟨fun w => localEmbedding F L w (x (below (A := A) w)), by
    have hx := x.2
    rw [Filter.eventually_cofinite] at hx ⊢
    refine (finite_preimage_below (B := B) hx).subset ?_
    intro w hw
    simp only [Set.mem_setOf_eq] at hw
    simpa [Set.mem_preimage, localEmbedding_integral_iff] using! hw⟩
  map_one' := by
    ext w : 1
    exact map_one (localEmbedding (A := A) F L w)
  map_mul' x y := by
    ext w : 1
    exact map_mul (localEmbedding (A := A) F L w) _ _
  map_zero' := by
    ext w : 1
    exact map_zero (localEmbedding (A := A) F L w)
  map_add' x y := by
    ext w : 1
    exact map_add (localEmbedding (A := A) F L w) _ _

@[simp]
theorem mapAdeles_apply (x : FiniteAdeleRing A F) (w : HeightOneSpectrum B) :
    mapAdeles F L x w = localEmbedding F L w (x (below (A := A) w)) := rfl

/-- The coordinate of the base-change map at a place `w` of `B` lying over a
prescribed place `v` of `A`, expressed through the completion embedding attached
to `v` itself rather than to the contraction `w ∩ A`. -/
theorem mapAdeles_apply_of_comap (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
    (hvw : w.asIdeal.comap (algebraMap A B) = v.asIdeal) (x : FiniteAdeleRing A F) :
    mapAdeles F L x w =
      CMValuationBaseChange.completionEmbedding v w hvw
        (FaithfulSMul.algebraMap_injective A B) F L (x v) := by
  have h : below (A := A) w = v := HeightOneSpectrum.ext hvw
  subst h
  rfl

/-- **The base-change map of finite adèle rings is compatible with the two
diagonal embeddings**: the square formed by `F → L`, `F → A_{F,f}`,
`L → A_{L,f}` and `mapAdeles` commutes. -/
theorem mapAdeles_diagonal (t : F) :
    mapAdeles F L (algebraMap F (FiniteAdeleRing A F) t) =
      algebraMap L (FiniteAdeleRing B L) (algebraMap F L t) := by
  ext w : 1
  exact localEmbedding_coe (A := A) F L w t

/-- Each local embedding is continuous (`AdicCompletionEmbedding`). -/
theorem localEmbedding_continuous (w : HeightOneSpectrum B) :
    Continuous (localEmbedding (A := A) F L w) :=
  CMValuationBaseChange.completionEmbedding_continuous (A := A) (B := B) (below (A := A) w) w rfl
    (FaithfulSMul.algebraMap_injective A B) F L

open Filter in
open scoped RestrictedProduct in
/-- **The base-change map of finite adèle rings is continuous.**

By the universal property of the restricted-product topology it suffices to check
continuity on each piece `Πʳ_[𝓟 S]`; on such a piece the map factors through the
piece of the target indexed by the preimage `below ⁻¹' S`, whose complement is
finite, and there it is continuous coordinatewise because each local embedding
and each evaluation is continuous. -/
theorem mapAdeles_continuous : Continuous (mapAdeles (A := A) (B := B) F L) := by
  show Continuous (fun x : Πʳ v : HeightOneSpectrum A,
      [v.adicCompletion F, v.adicCompletionIntegers F] => mapAdeles F L x)
  rw [RestrictedProduct.continuous_dom]
  intro S hS
  have hScompl : (Sᶜ : Set (HeightOneSpectrum A)).Finite := by
    rw [le_principal_iff, mem_cofinite] at hS
    exact hS
  have hT : (Filter.cofinite : Filter (HeightOneSpectrum B)) ≤
      Filter.principal (below (A := A) ⁻¹' S) := by
    rw [le_principal_iff, mem_cofinite]
    exact finite_preimage_below hScompl
  set g : (Πʳ v : HeightOneSpectrum A,
      [v.adicCompletion F, v.adicCompletionIntegers F]_[Filter.principal S]) →
      (Πʳ w : HeightOneSpectrum B,
      [w.adicCompletion L, w.adicCompletionIntegers L]_[Filter.principal
        (below (A := A) ⁻¹' S)]) :=
    fun x => ⟨fun w => localEmbedding F L w (x (below (A := A) w)), by
      intro w hw
      exact (localEmbedding_integral_iff F L w _).2 (x.2 hw)⟩ with hg
  have hgc : Continuous g := by
    rw [RestrictedProduct.continuous_rng_of_principal]
    refine continuous_pi fun w => ?_
    exact (localEmbedding_continuous F L w).comp (RestrictedProduct.continuous_eval _)
  have hcomp : (fun x : Πʳ v : HeightOneSpectrum A,
      [v.adicCompletion F, v.adicCompletionIntegers F] => mapAdeles F L x) ∘
        RestrictedProduct.inclusion _ _ hS =
      (RestrictedProduct.inclusion _ _ hT) ∘ g := by
    funext x
    ext w
    rfl
  rw [hcomp]
  exact (RestrictedProduct.continuous_inclusion hT).comp hgc

end VasiuICM.FiniteAdeleBaseChange
