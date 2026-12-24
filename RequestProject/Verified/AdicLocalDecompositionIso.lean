import RequestProject.Verified.AdicLocalProductComparison
import RequestProject.Verified.AdicLocalDegreeBound
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The local decomposition `L ⊗_ℚ ℚ_v ≃ ∏_{w ∣ v} L_w`

This file completes the local decomposition recorded in `CURRENT_FRONTIER.md`
(*"prove the local decomposition `K ⊗_ℚ ℚ_p` into the product of the completions
at the Gaussian primes above `p`"*, then *"prove surjectivity … then prove
injectivity by the local dimension sum"*).

Surjectivity is `AdicLocalProductComparison.localDecompositionMap_surjective`
(density of the diagonal plus closedness of finite-dimensional subspaces).
Injectivity is the dimension count: by
`AdicLocalDegree.coefficients_eq_zero_of_sum_eq_zero` the product of completions
contains `∑_{w ∣ v} e(w|v) · f(w|v)` elements linearly independent over `ℚ_v`,
and by the fundamental identity `Ideal.sum_ramification_inertia` this number is
`[L : ℚ]`, which is also the number of spanning elements produced by
surjectivity.  Hence the diagonal image of a `ℚ`-basis of `L` is a `ℚ_v`-basis
of the product, and the comparison map has no kernel.
-/

noncomputable section

-- Mathlib Dec 2026: `ramificationIdx'`/`inertiaDeg'` keep this file's (v4.28) meaning.
set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

open IsDedekindDomain
open scoped WithZero TensorProduct

namespace VasiuICM.AdicLocalDecomposition

open VasiuICM.AdicLocalProductComparison VasiuICM.AdicLocalDegree

variable {A B : Type*} [CommRing A] [CommRing B] [IsDedekindDomain A] [IsDedekindDomain B]
  [Algebra A B] {ι : Type*} [Fintype ι]
  {L : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Algebra A ℚ] [IsFractionRing A ℚ] [Algebra ℚ L] [Algebra A L]
  [IsScalarTower A ℚ L] [IsScalarTower A B L]

/-- Every element of `L ⊗_ℚ ℚ_v` is a `ℚ_v`-combination of a `ℚ`-basis of `L`. -/
theorem exists_tensor_repr {n : ℕ} (bq : Module.Basis (Fin n) ℚ L)
    (kk : Type*) [CommRing kk] [Algebra ℚ kk] (z : L ⊗[ℚ] kk) :
    ∃ c : Fin n → kk, z = ∑ j, bq j ⊗ₜ[ℚ] c j := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul x d =>
      refine ⟨fun j => algebraMap ℚ kk (bq.repr x j) * d, ?_⟩
      conv_lhs => rw [← bq.sum_repr x]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.smul_tmul, Algebra.smul_def]
  | add z1 z2 h1 h2 =>
      obtain ⟨c1, rfl⟩ := h1
      obtain ⟨c2, rfl⟩ := h2
      refine ⟨c1 + c2, ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, TensorProduct.tmul_add]

/-- The fundamental identity, transported to an arbitrary indexing of the primes
above `v`: if `primes` enumerates, injectively, exactly the primes of `B` above
`v`, then `∑ i, e i * f i = [L : ℚ]`. -/
theorem sum_ramificationIdx_mul_inertiaDeg [Module.Finite A B]
    (v : HeightOneSpectrum A) (primes : ι → HeightOneSpectrum B)
    (hinj : Function.Injective primes)
    (hcomap : ∀ i, Ideal.comap (algebraMap A B) (primes i).asIdeal = v.asIdeal)
    (hall : ∀ w : HeightOneSpectrum B,
      Ideal.comap (algebraMap A B) w.asIdeal = v.asIdeal → ∃ i, primes i = w)
    (hAB : Function.Injective (algebraMap A B)) :
    ∑ i : ι, Ideal.ramificationIdx' v.asIdeal (primes i).asIdeal *
        Ideal.inertiaDeg' v.asIdeal (primes i).asIdeal = Module.finrank ℚ L := by
  classical
  haveI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  haveI : Module.IsTorsionFree A B := Module.IsTorsionFree.of_smul_eq_zero fun r b hrb => by
    rw [Algebra.smul_def] at hrb
    rcases mul_eq_zero.1 hrb with h | h
    · exact Or.inl (hAB (h.trans (map_zero _).symm))
    · exact Or.inr h
  rw [← Ideal.sum_ramification_inertia (R := A) (S := B) (K := ℚ) (L := L) v.ne_bot]
  refine Finset.sum_nbij (fun i => (primes i).asIdeal) ?_ ?_ ?_ ?_
  · intro i _
    exact (mem_primesOverFinset_iff v.ne_bot B).2 ⟨(primes i).isPrime, ⟨(hcomap i).symm⟩⟩
  · intro i _ i' _ h
    exact hinj (HeightOneSpectrum.ext h)
  · intro P hP
    have hmem := (mem_primesOverFinset_iff v.ne_bot B).1 hP
    have hPbot : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver v.ne_bot hmem
    obtain ⟨i, hi⟩ := hall ⟨P, hmem.1, hPbot⟩ (hmem.2.over).symm
    exact ⟨i, Finset.mem_univ i, show (primes i).asIdeal = P by rw [hi]⟩
  · intro i _
    rfl

/-- **The local decomposition is bijective.**  For a number field `L` and a
prime `v` of the base, the comparison `L ⊗_ℚ ℚ_v → ∏_{w ∣ v} L_w` is a
bijection, provided the family `primes` enumerates the primes above `v`
injectively and the diagonal image of `L` is dense in the product (weak
approximation).

Surjectivity is `localDecompositionMap_surjective`; injectivity is the local
dimension count: the `∑_i e_i f_i` elements `π_i^k · b_{i,j}` supported at a
single prime are `ℚ_v`-independent in the product, so `[∏_w L_w : ℚ_v] ≥
∑_i e_i f_i = [L : ℚ]` by the fundamental identity, while surjectivity exhibits
`[L : ℚ]` spanning elements.  Hence the diagonal image of a `ℚ`-basis of `L` is
a `ℚ_v`-basis of the product and the comparison map has no kernel. -/
theorem localDecompositionMap_bijective [FiniteDimensional ℚ L] [Module.Finite A B]
    (v : HeightOneSpectrum A) (primes : ι → HeightOneSpectrum B)
    (hinj : Function.Injective primes)
    (hcomap : ∀ i, Ideal.comap (algebraMap A B) (primes i).asIdeal = v.asIdeal)
    (hall : ∀ w : HeightOneSpectrum B,
      Ideal.comap (algebraMap A B) w.asIdeal = v.asIdeal → ∃ i, primes i = w)
    (hAB : Function.Injective (algebraMap A B))
    (hdense : DenseRange (algebraMap L (LocalProduct primes L))) :
    Function.Bijective (localDecompositionMap (L := L) v primes hcomap hAB) := by
  classical
  refine ⟨?_, localDecompositionMap_surjective v primes hcomap hAB hdense⟩
  set kk := v.adicCompletion ℚ with hkkdef
  set T := LocalProduct primes L with hTdef
  set pe := productEmbeddingRingHom (L := L) v primes hcomap hAB with hpedef
  letI : @Module kk T _ (@AddCommGroup.toAddCommMonoid T inferInstance) :=
    Module.compHom (R := T) (S := kk) T pe
  have hsmul : ∀ (c : kk) (t : T), c • t = pe c * t := fun _ _ => rfl
  have hcompapp : ∀ (c0 : kk) (t : T) (i : ι), (c0 • t) i =
      VasiuICM.CMValuationBaseChange.completionEmbedding v (primes i) (hcomap i) hAB ℚ L c0 * t i :=
    fun _ _ _ => rfl
  set n := Module.finrank ℚ L with hn
  set bq := Module.finBasis ℚ L with hbq
  set diag : Fin n → T := fun j => algebraMap L T (bq j) with hdiag
  -- the comparison map sends `bq j ⊗ c` to `c • diag j`
  have hmapt : ∀ (j : Fin n) (c : kk),
      localDecompositionMap (L := L) v primes hcomap hAB (bq j ⊗ₜ[ℚ] c) = c • diag j := by
    intro j c
    rw [localDecompositionMap_tmul, hsmul, hdiag]
    funext i
    exact mul_comm _ _
  -- the diagonal image of the basis spans the product, by surjectivity
  have hspan : Submodule.span kk (Set.range diag) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun t => ?_
    obtain ⟨z, rfl⟩ := localDecompositionMap_surjective v primes hcomap hAB hdense t
    obtain ⟨c, rfl⟩ := exists_tensor_repr bq kk z
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [hmapt]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- the `e · f` independent elements at each prime above `v`
  set ee : ι → ℕ := fun i =>
    Ideal.ramificationIdx' v.asIdeal (primes i).asIdeal with hee
  set ff : ι → ℕ := fun i => Ideal.inertiaDeg' v.asIdeal (primes i).asIdeal with hff
  choose bb hbb using fun i =>
    exists_residue_lift v (primes i) (hcomap i) (ff i) rfl
  choose pp hpp using fun i => (primes i).intValuation_exists_uniformizer
  set fam : (Σ i : ι, Fin (ff i) × Fin (ee i)) → T := fun s =>
    Pi.single s.1 (algebraMap B ((primes s.1).adicCompletion L) (bb s.1 s.2.1) *
      algebraMap B ((primes s.1).adicCompletion L) (pp s.1) ^ (s.2.2 : ℕ)) with hfam
  have hindep : LinearIndependent kk fam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have hcomp : (∑ t, c t • fam t) s.1 = 0 := by rw [hc]; rfl
    rw [Finset.sum_apply, Fintype.sum_sigma] at hcomp
    rw [Finset.sum_eq_single s.1 ?_ ?_] at hcomp
    · have hterm : ∀ x : Fin (ff s.1) × Fin (ee s.1),
          (c ⟨s.1, x⟩ • fam ⟨s.1, x⟩) s.1 =
            VasiuICM.CMValuationBaseChange.completionEmbedding v (primes s.1) (hcomap s.1) hAB ℚ L
              (c ⟨s.1, x⟩) *
              (algebraMap B ((primes s.1).adicCompletion L) (bb s.1 x.1) *
                algebraMap B ((primes s.1).adicCompletion L) (pp s.1) ^ (x.2 : ℕ)) := by
        intro x
        rw [hcompapp, hfam]
        simp only [Pi.single_eq_same]
      simp only [hterm] at hcomp
      have := coefficients_eq_zero_of_sum_eq_zero v (primes s.1) (hcomap s.1) hAB ℚ L
        (n := ff s.1) (e := ee s.1) rfl (bb s.1) (hbb s.1) (pp s.1) (hpp s.1)
        (fun x => c ⟨s.1, x⟩) hcomp s.2
      simpa using! this
    · intro i _ hne
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hcompapp]
      simp only [hfam, Pi.single_eq_of_ne hne.symm, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ s.1) h
  have hcard : Fintype.card (Σ i : ι, Fin (ff i) × Fin (ee i)) = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [hn, ← sum_ramificationIdx_mul_inertiaDeg (L := L) v primes hinj hcomap hall hAB]
    exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
  haveI hfinT : FiniteDimensional kk T := by
    refine Module.finite_def.2 ⟨Finset.univ.image diag, ?_⟩
    rw [← hspan]
    congr 1
    simp [Set.image_univ]
  have hle : n ≤ Module.finrank kk T := by
    rw [← hcard]
    exact hindep.fintype_card_le_finrank
  have hge : Module.finrank kk T ≤ n := by
    have h1 : Module.finrank kk T =
        Module.finrank kk (Submodule.span kk ((Finset.univ.image diag : Finset T) : Set T)) := by
      have htop : (Submodule.span kk ((Finset.univ.image diag : Finset T) : Set T)) = ⊤ := by
        rw [← hspan]
        congr 1
        simp [Set.image_univ]
      rw [htop]
      exact (Submodule.topEquiv.finrank_eq).symm
    rw [h1]
    exact le_trans (finrank_span_finset_le_card _)
      (le_trans (Finset.card_image_le) (by simp))
  have hfr : Module.finrank kk T = n := le_antisymm hge hle
  have hlidiag : LinearIndependent kk diag :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (b := diag)
      (by rw [hspan]) (by rw [Fintype.card_fin, hfr])
  -- injectivity
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨c, rfl⟩ := exists_tensor_repr bq kk z
  have hzero : ∑ j, c j • diag j = 0 := by
    rw [← hz, map_sum]
    exact Finset.sum_congr rfl fun j _ => (hmapt j (c j)).symm
  have hcz : ∀ j, c j = 0 :=
    Fintype.linearIndependent_iff.mp hlidiag c hzero
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hcz j, TensorProduct.tmul_zero]

/-- **The local decomposition isomorphism** `L ⊗_ℚ ℚ_v ≃ ∏_{w ∣ v} L_w`, the
`L`-algebra isomorphism packaged from `localDecompositionMap_bijective`.  This
is the classical local decomposition of a number field at a prime of the base,
in the form required by the CM/idelic comparison of `CURRENT_FRONTIER.md`. -/
def localDecompositionAlgEquiv [FiniteDimensional ℚ L] [Module.Finite A B]
    (v : HeightOneSpectrum A) (primes : ι → HeightOneSpectrum B)
    (hinj : Function.Injective primes)
    (hcomap : ∀ i, Ideal.comap (algebraMap A B) (primes i).asIdeal = v.asIdeal)
    (hall : ∀ w : HeightOneSpectrum B,
      Ideal.comap (algebraMap A B) w.asIdeal = v.asIdeal → ∃ i, primes i = w)
    (hAB : Function.Injective (algebraMap A B))
    (hdense : DenseRange (algebraMap L (LocalProduct primes L))) :
    L ⊗[ℚ] v.adicCompletion ℚ ≃ₐ[L] LocalProduct primes L :=
  AlgEquiv.ofBijective (localDecompositionMap (L := L) v primes hcomap hAB)
    (localDecompositionMap_bijective v primes hinj hcomap hall hAB hdense)

/-- The local decomposition isomorphism is the local decomposition map. -/
@[simp] theorem localDecompositionAlgEquiv_apply [FiniteDimensional ℚ L] [Module.Finite A B]
    (v : HeightOneSpectrum A) (primes : ι → HeightOneSpectrum B)
    (hinj : Function.Injective primes)
    (hcomap : ∀ i, Ideal.comap (algebraMap A B) (primes i).asIdeal = v.asIdeal)
    (hall : ∀ w : HeightOneSpectrum B,
      Ideal.comap (algebraMap A B) w.asIdeal = v.asIdeal → ∃ i, primes i = w)
    (hAB : Function.Injective (algebraMap A B))
    (hdense : DenseRange (algebraMap L (LocalProduct primes L)))
    (z : L ⊗[ℚ] v.adicCompletion ℚ) :
    localDecompositionAlgEquiv v primes hinj hcomap hall hAB hdense z =
      localDecompositionMap (L := L) v primes hcomap hAB z := rfl

end VasiuICM.AdicLocalDecomposition
