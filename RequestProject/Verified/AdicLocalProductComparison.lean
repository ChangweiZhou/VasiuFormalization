import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Int.WithZero
import Mathlib.RingTheory.TensorProduct.Basic
import RequestProject.External.FLT.AdicCompletionEmbedding

-- Mathlib v4.31: instance search on products of adic completions is slower.
set_option synthInstance.maxHeartbeats 400000

/-!
# The local product comparison map and its surjectivity

This file proves the **surjectivity half of the local decomposition**
`L ⊗_ℚ ℚ_v ↠ ∏_{w ∣ v} L_w`, the step recorded as the next open edge of the
CM/idelic comparison used by Vasiu's section 2.7 reciprocity construction
(`CURRENT_FRONTIER.md`: *"assemble the local maps on that exact index and prove
surjectivity by finite-dimensional closedness of the image, which contains the
now-proved dense diagonal"*).  Informally the statement is the classical
algebraic-number-theory fact that for a number field `L` and a rational prime
`v`, the base change `L ⊗_ℚ ℚ_v` maps onto the product of the completions of `L`
at the primes above `v`; the diagonal image of `L` is dense in that product
(proved in `RequestProject/External/FLT/AdicWeakApproximation.lean`) and spans a
finite-dimensional, hence closed, `ℚ_v`-subspace.

The objects are the actual ones: `IsDedekindDomain.HeightOneSpectrum.adicCompletion`
completions, the completion embeddings of
`RequestProject/External/FLT/AdicCompletionEmbedding.lean`, and Mathlib's tensor
product.  Nothing is assumed beyond the density of the diagonal, which is itself
proved elsewhere in the project for the index of primes above `v`.

Injectivity of the same map (equivalently, the local degree identity
`∑_{w ∣ v} [L_w : ℚ_v] = [L : ℚ]`) is *not* proved here and remains open.
-/

noncomputable section

open IsDedekindDomain
open scoped WithZero NNReal TensorProduct Valued

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace VasiuICM.AdicLocalProductComparison

/-- The `v`-adic completion of a fraction field carries a rank-one valuation:
this is what makes it a nontrivially normed, complete field, so that Mathlib's
finite-dimensional-subspace-is-closed theorem applies to it.  (Auxiliary
structure for the local decomposition; no informal counterpart of its own.) -/
def adicCompletionRankOne {A : Type*} [CommRing A] [IsDedekindDomain A]
    (v : HeightOneSpectrum A) (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F] :
    Valuation.RankOne (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰) where
  -- Mathlib v4.31: `RankOne` now records a map out of the value group.
  hom' := (WithZeroMulInt.toNNReal (e := 2) two_ne_zero).comp MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := (WithZeroMulInt.toNNReal_strictMono one_lt_two).comp
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    rcases Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot with ⟨x, hx1, hx2⟩
    refine ⟨((algebraMap A F x : F) : v.adicCompletion F), ?_⟩
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap]
    exact ⟨v.intValuation_ne_zero _ hx2, ((v.intValuation_lt_one_iff_mem _).2 hx1).ne⟩

variable {A B : Type*} [CommRing A] [CommRing B] [IsDedekindDomain A] [IsDedekindDomain B]
  [Algebra A B] {ι : Type*}
  {L : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Algebra A ℚ] [IsFractionRing A ℚ] [Algebra ℚ L] [Algebra A L]
  [IsScalarTower A ℚ L] [IsScalarTower A B L]

/-- The product `∏_{w ∣ v} L_w` of the completions of `L` at a family of primes
of `B`; the target of the local decomposition of `L ⊗_ℚ ℚ_v`. -/
abbrev LocalProduct (primes : ι → HeightOneSpectrum B) (L : Type*) [Field L] [Algebra B L]
    [IsFractionRing B L] := (i : ι) → (primes i).adicCompletion L

/-- The assembled local embedding `ℚ_v → ∏_{w ∣ v} L_w`, as a ring homomorphism:
componentwise it is the completion embedding attached to the fact that `w`
contracts to `v`. -/
def productEmbeddingRingHom (v : HeightOneSpectrum A) (primes : ι → HeightOneSpectrum B)
    (hcomap : ∀ i, Ideal.comap (algebraMap A B) (primes i).asIdeal = v.asIdeal)
    (hAB : Function.Injective (algebraMap A B)) :
    v.adicCompletion ℚ →+* LocalProduct primes L :=
  RingHom.pi fun i =>
    VasiuICM.CMValuationBaseChange.completionEmbedding v (primes i) (hcomap i) hAB ℚ L

/-- The assembled local embedding of `ℚ_v` into `∏_{w ∣ v} L_w` is a
`ℚ`-algebra map. -/
def productEmbedding (v : HeightOneSpectrum A) (primes : ι → HeightOneSpectrum B)
    (hcomap : ∀ i, Ideal.comap (algebraMap A B) (primes i).asIdeal = v.asIdeal)
    (hAB : Function.Injective (algebraMap A B)) :
    v.adicCompletion ℚ →ₐ[ℚ] LocalProduct primes L where
  __ := productEmbeddingRingHom (L := L) v primes hcomap hAB
  commutes' q := by
    funext i
    show VasiuICM.CMValuationBaseChange.completionEmbedding v (primes i) (hcomap i) hAB ℚ L
      (algebraMap ℚ (v.adicCompletion ℚ) q) = algebraMap ℚ ((primes i).adicCompletion L) q
    -- Mathlib Dec 2026: the embedding goes through `adicCompletion.equiv`, so unfold it too.
    simp only [VasiuICM.CMValuationBaseChange.completionEmbedding,
      HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      HeightOneSpectrum.adicCompletion.equiv_apply,
      HeightOneSpectrum.adicCompletion.toCompletion_ofCompletion,
      UniformSpace.Completion.mapRingHom_coe,
      IsScalarTower.algebraMap_apply ℚ L ((primes i).adicCompletion L)]
    rfl

theorem productEmbedding_apply_eq (v : HeightOneSpectrum A) (primes : ι → HeightOneSpectrum B)
    (hcomap : ∀ i, Ideal.comap (algebraMap A B) (primes i).asIdeal = v.asIdeal)
    (hAB : Function.Injective (algebraMap A B)) :
    ⇑(productEmbedding (L := L) v primes hcomap hAB) =
      ⇑(productEmbeddingRingHom (L := L) v primes hcomap hAB) := rfl

/-- The local decomposition map `L ⊗_ℚ ℚ_v → ∏_{w ∣ v} L_w`: on pure tensors it
is `x ⊗ c ↦ (image of x) · (image of c)`.  This is the map whose bijectivity is
the classical local decomposition of a number field at a rational prime. -/
def localDecompositionMap (v : HeightOneSpectrum A) (primes : ι → HeightOneSpectrum B)
    (hcomap : ∀ i, Ideal.comap (algebraMap A B) (primes i).asIdeal = v.asIdeal)
    (hAB : Function.Injective (algebraMap A B)) :
    L ⊗[ℚ] v.adicCompletion ℚ →ₐ[L] LocalProduct primes L :=
  Algebra.TensorProduct.lift (Algebra.ofId L _) (productEmbedding (L := L) v primes hcomap hAB)
    (fun _ _ => by unfold Commute SemiconjBy; funext i; exact mul_comm _ _)

/-- Value of the local decomposition map on a pure tensor. -/
theorem localDecompositionMap_tmul (v : HeightOneSpectrum A) (primes : ι → HeightOneSpectrum B)
    (hcomap : ∀ i, Ideal.comap (algebraMap A B) (primes i).asIdeal = v.asIdeal)
    (hAB : Function.Injective (algebraMap A B)) (x : L) (c : v.adicCompletion ℚ) :
    localDecompositionMap (L := L) v primes hcomap hAB (x ⊗ₜ[ℚ] c) =
      algebraMap L (LocalProduct primes L) x * productEmbedding (L := L) v primes hcomap hAB c :=
  rfl

/-- **Surjectivity of the local decomposition.**  If the diagonal image of `L` is
dense in `∏_{w ∣ v} L_w` (weak approximation at the primes above `v`, proved in
`RequestProject/External/FLT/AdicWeakApproximation.lean`) and `L` is finite over
`ℚ`, then every element of the product of completions is in the image of
`L ⊗_ℚ ℚ_v`.

The proof is the argument recorded in the road map: the image is the `ℚ_v`-span
of the diagonal image of a `ℚ`-basis of `L`, hence a finite-dimensional
`ℚ_v`-subspace of the product; a finite-dimensional subspace over the complete
nontrivially normed field `ℚ_v` is closed, and a closed set containing a dense
set is everything. -/
theorem localDecompositionMap_surjective [FiniteDimensional ℚ L]
    (v : HeightOneSpectrum A) (primes : ι → HeightOneSpectrum B)
    (hcomap : ∀ i, Ideal.comap (algebraMap A B) (primes i).asIdeal = v.asIdeal)
    (hAB : Function.Injective (algebraMap A B))
    (hdense : DenseRange (algebraMap L (LocalProduct primes L))) :
    Function.Surjective (localDecompositionMap (L := L) v primes hcomap hAB) := by
  classical
  letI := adicCompletionRankOne v ℚ
  set kk := v.adicCompletion ℚ with hkkdef
  set T := LocalProduct primes L with hTdef
  set pe := productEmbeddingRingHom (L := L) v primes hcomap hAB with hpedef
  letI : @Module kk T _ (@AddCommGroup.toAddCommMonoid T inferInstance) :=
    Module.compHom (R := T) (S := kk) T pe
  have hsmul : ∀ (c : kk) (t : T), c • t = pe c * t := fun _ _ => rfl
  have hcont : Continuous ⇑pe :=
    continuous_pi fun i =>
      VasiuICM.CMValuationBaseChange.completionEmbedding_continuous v (primes i) (hcomap i) hAB ℚ L
  -- Mathlib Dec 2026: rewriting the action inside `Continuous` times out, so transfer continuity
  -- pointwise along `hsmul` instead.
  haveI : ContinuousSMul kk T :=
    ⟨(continuous_mul.comp ((hcont.comp continuous_fst).prodMk continuous_snd)).congr
      (fun p => (hsmul p.1 p.2).symm)⟩
  -- the diagonal image of a `ℚ`-basis of `L` spans the image over `ℚ_v`
  set b := Module.finBasis ℚ L with hbdef
  set G : Set T := Set.range (fun j => algebraMap L T (b j)) with hGdef
  haveI : FiniteDimensional kk (Submodule.span kk G) :=
    FiniteDimensional.span_of_finite kk (Set.finite_range _)
  have hrange : Set.range (algebraMap L T) ⊆ (Submodule.span kk G : Set T) := by
    rintro _ ⟨x, rfl⟩
    have hx : algebraMap L T x = ∑ j, (algebraMap ℚ kk (b.repr x j)) • (algebraMap L T (b j)) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def (b.repr x j) (b j), map_mul, hsmul]
      congr 1
      rw [← IsScalarTower.algebraMap_apply ℚ L T]
      exact ((productEmbedding (L := L) v primes hcomap hAB).commutes (b.repr x j)).symm
    rw [hx]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hclosed : IsClosed ((Submodule.span kk G : Submodule kk T) : Set T) :=
    Submodule.closed_of_finiteDimensional _
  have hdense2 : Dense ((Submodule.span kk G : Submodule kk T) : Set T) := hdense.mono hrange
  have htop : ((Submodule.span kk G : Submodule kk T) : Set T) = Set.univ := by
    rw [← hclosed.closure_eq, hdense2.closure_eq]
  intro t
  have ht : t ∈ Submodule.span kk G := by
    have hmem : t ∈ ((Submodule.span kk G : Submodule kk T) : Set T) := by rw [htop]; trivial
    exact hmem
  induction ht using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨algebraMap L (L ⊗[ℚ] kk) (b j),
        (localDecompositionMap v primes hcomap hAB).commutes (b j)⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨a, rfl⟩ := ihx
      obtain ⟨c, rfl⟩ := ihy
      exact ⟨a + c, map_add _ _ _⟩
  | smul c x _ ihx =>
      obtain ⟨a, rfl⟩ := ihx
      refine ⟨(1 : L) ⊗ₜ[ℚ] c * a, ?_⟩
      rw [map_mul, localDecompositionMap_tmul, map_one (algebraMap L T), one_mul, hsmul]
      rfl

end VasiuICM.AdicLocalProductComparison
