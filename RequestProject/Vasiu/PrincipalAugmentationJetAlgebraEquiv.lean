import RequestProject.Vasiu.PrincipalAugmentationJetCoefficients
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The actual regular split-augmentation jet is the truncated polynomial algebra.
The ring map is literal evaluation at the SAME parameter. Surjectivity uses the
accepted finite coefficient sum; injectivity uses the native monic quotient
power basis and the produced coefficient equivalence. No completion is used. -/
noncomputable section
universe u v
open scoped BigOperators
open Polynomial
namespace VasiuICM

theorem exists_principalAugmentationJetAlgebraEquiv
    (K : Type u) [Field K] (C : Type v) [CommRing C] [Algebra K C]
    (σ : C →ₐ[K] K) (t : C) (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (N : ℕ) :
    ∃ E : (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ N}) ≃ₐ[K]
        (C ⧸ (RingHom.ker σ.toRingHom) ^ N),
      ∀ p : Polynomial K,
        E (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ N}) p) =
          Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ N) (Polynomial.aeval t p) := by
  let J := RingHom.ker σ.toRingHom
  have htJ : t ∈ J := by
    rw [show J = Ideal.span {t} from hI]
    exact Ideal.mem_span_singleton_self t
  have hmap : Ideal.span {(Polynomial.X : Polynomial K) ^ N} ≤
      (J ^ N).comap (Polynomial.aeval t).toRingHom := by
    apply Ideal.span_le.mpr
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    change Polynomial.aeval t ((Polynomial.X : Polynomial K) ^ N) ∈ J ^ N
    simpa only [map_pow,Polynomial.aeval_X] using! Ideal.pow_mem_pow htJ N
  let F : (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ N}) →ₐ[K]
      (C ⧸ J ^ N) := Ideal.quotientMapₐ (J ^ N) (Polynomial.aeval t) hmap
  let e := principalAugmentationJetCoefficientsEquiv σ ht hI N
  have hsurj : Function.Surjective F := by
    intro z
    obtain ⟨a,rfl⟩ := e.symm.surjective z
    let p : Polynomial K := ∑ i : Fin N, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)
    refine ⟨Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ N}) p,?_⟩
    change Ideal.Quotient.mk (J ^ N) (Polynomial.aeval t p) = e.symm a
    rw [principalAugmentationJetCoefficientsEquiv_symm_apply]
    congr 1
    simp only [p,map_sum,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
  letI : Module.Finite K
      (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ N}) :=
    (Polynomial.monic_X.pow N).finite_adjoinRoot
  letI : Module.Finite K (C ⧸ J ^ N) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hdim : Module.finrank K
      (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ N}) =
      Module.finrank K (C ⧸ J ^ N) := by
    rw [finrank_quotient_span_eq_natDegree,Polynomial.natDegree_X_pow]
    have he := e.finrank_eq
    simpa using! he.symm
  have hinj : Function.Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := F.toLinearMap)).mpr hsurj
  refine ⟨AlgEquiv.ofBijective F ⟨hinj,hsurj⟩,?_⟩
  intro p
  rfl
end VasiuICM
#print axioms VasiuICM.exists_principalAugmentationJetAlgebraEquiv
