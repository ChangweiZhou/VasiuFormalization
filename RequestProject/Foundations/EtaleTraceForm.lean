import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Artinian.Instances

/-!
# Étale algebras over a field and the trace form (Stacks 0BIL, SGA 1 I.4.10)

A finite-dimensional commutative algebra `A` over a field `K` is étale if and only if
its trace form `(x, y) ↦ Tr_{A/K}(x y)` is nondegenerate.

Adapted from AxiomMath/Stacks (Apache-2.0, commit f56a316dd),
`StacksFrontier/AlgebraicGeometry/Discriminant/DiscriminantIdeal.lean`
(`finiteDimensional_etale_iff_traceForm_nondegenerate`, tag 0BIL / SGA 1 I 4.10),
backported by hand to Lean 4.28 / Mathlib v4.28.

## Main results

* `VasiuICM.Foundations.etale_iff_traceForm_nondegenerate`.
-/

universe u v w

namespace VasiuICM.Foundations

open Module

/-- An algebra over a field with nondegenerate trace form is reduced. -/
theorem isReduced_of_traceForm_nondegenerate
    (K : Type u) (A : Type v) [Field K] [CommRing A] [Algebra K A]
    (h : (Algebra.traceForm K A).Nondegenerate) :
    IsReduced A := by
  refine ⟨fun a ha => ?_⟩
  apply h.1 a
  intro b
  rw [Algebra.traceForm_apply]
  have hab : IsNilpotent (a * b) := (Commute.all a b).isNilpotent_mul_right ha
  exact IsNilpotent.eq_zero (Algebra.isNilpotent_trace_of_isNilpotent hab)

/-- The trace of a finite product of finite free algebras is the sum of the traces. -/
theorem algebraTrace_pi_eq_sum
    (K : Type u) (I : Type v) (A : I → Type w)
    [Field K] [Fintype I]
    [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    [∀ i, Module.Finite K (A i)] [∀ i, Module.Free K (A i)]
    (x : ∀ i, A i) :
    Algebra.trace K (∀ i, A i) x = ∑ i, Algebra.trace K (A i) (x i) := by
  classical
  let b := fun i => Module.Free.chooseBasis K (A i)
  let B := Pi.basis b
  rw [Algebra.trace_eq_matrix_trace B x]
  simp only [Matrix.trace, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [Fintype.sum_sigma]
  congr 1
  ext i
  rw [Algebra.trace_eq_matrix_trace (b i) (x i)]
  simp [B, Matrix.trace, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Pi.basis_apply, Pi.basis_repr]

theorem traceForm_pi_apply_single_right
    (K : Type u) (I : Type v) (A : I → Type w)
    [Field K] [Finite I] [DecidableEq I]
    [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    [∀ i, Module.Finite K (A i)] [∀ i, Module.Free K (A i)]
    (x : ∀ i, A i) (i : I) (y : A i) :
    Algebra.traceForm K (∀ i, A i) x (Pi.single i y) =
      Algebra.traceForm K (A i) (x i) y := by
  let : Fintype I := Fintype.ofFinite I
  rw [Algebra.traceForm_apply, algebraTrace_pi_eq_sum K I A,
    Algebra.traceForm_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem traceForm_pi_apply_single_left
    (K : Type u) (I : Type v) (A : I → Type w)
    [Field K] [Finite I] [DecidableEq I]
    [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    [∀ i, Module.Finite K (A i)] [∀ i, Module.Free K (A i)]
    (i : I) (x : A i) (y : ∀ i, A i) :
    Algebra.traceForm K (∀ i, A i) (Pi.single i x) y =
      Algebra.traceForm K (A i) x (y i) := by
  rw [(Algebra.traceForm_isSymm K).eq, traceForm_pi_apply_single_right,
    (Algebra.traceForm_isSymm K).eq]

/-- The trace form of a finite product of finite field extensions is nondegenerate exactly
when every factor is separable. -/
theorem traceForm_pi_nondegenerate_iff
    (K : Type u) (I : Type v) (A : I → Type w)
    [Field K] [Finite I] [∀ i, Field (A i)] [∀ i, Algebra K (A i)]
    [∀ i, Module.Finite K (A i)] :
    (Algebra.traceForm K (∀ i, A i)).Nondegenerate ↔
      ∀ i, Algebra.IsSeparable K (A i) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  constructor
  · intro h i
    have hi : (Algebra.traceForm K (A i)).Nondegenerate := by
      apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
      intro x hx
      by_contra hx0
      let x' : ∀ j, A j := Pi.single i x
      have hx' : x' ≠ 0 := fun hz ↦ hx0 (by simpa [x'] using! congrFun hz i)
      exact hx' (h.1 x' fun y ↦ (traceForm_pi_apply_single_left K I A i x y).trans (hx (y i)))
    exact ((traceForm_nondegenerate_tfae K (A i)).out 4 2).mp hi
  · intro h
    apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    by_contra hx0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    obtain ⟨y, hy⟩ : ∃ y : A i, Algebra.traceForm K (A i) (x i) y ≠ 0 :=
      not_forall.mp fun hz ↦ hi ((traceForm_nondegenerate K (A i)).1 (x i) hz)
    exact hy ((traceForm_pi_apply_single_right K I A x i y).symm.trans (hx (Pi.single i y)))

theorem traceForm_nondegenerate_of_algEquiv
    (K : Type u) (A : Type v) (B : Type w) [Field K]
    [CommRing A] [Algebra K A] [Module.Finite K A]
    [CommRing B] [Algebra K B] [Module.Finite K B]
    (e : A ≃ₐ[K] B) (h : (Algebra.traceForm K A).Nondegenerate) :
    (Algebra.traceForm K B).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  apply e.symm.injective
  rw [map_zero]
  refine h.1 _ fun y ↦ ?_
  have hy := hx (e y)
  rw [Algebra.traceForm_apply] at hy ⊢
  rwa [← Algebra.trace_eq_of_algEquiv e, map_mul, e.apply_symm_apply]

theorem traceForm_nondegenerate_algEquiv_iff
    (K : Type u) (A : Type v) (B : Type w) [Field K]
    [CommRing A] [Algebra K A] [Module.Finite K A]
    [CommRing B] [Algebra K B] [Module.Finite K B]
    (e : A ≃ₐ[K] B) :
    (Algebra.traceForm K A).Nondegenerate ↔ (Algebra.traceForm K B).Nondegenerate :=
  ⟨traceForm_nondegenerate_of_algEquiv K A B e, traceForm_nondegenerate_of_algEquiv K B A e.symm⟩

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal in
/-- **Stacks 0BIL / SGA 1 I.4.10.** A finite-dimensional commutative algebra over a field is
étale exactly when its trace pairing is nondegenerate. -/
theorem etale_iff_traceForm_nondegenerate
    (K : Type u) (A : Type v) [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] :
    Algebra.Etale K A ↔ (Algebra.traceForm K A).Nondegenerate := by
  classical
  constructor
  · intro hA
    have : Algebra.FormallyEtale K A := inferInstance
    have : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field K A
    have : IsArtinianRing A := isArtinian_of_tower K inferInstance
    let e : A ≃ₐ[K] ∀ I : MaximalSpectrum A, A ⧸ I.asIdeal :=
      (IsArtinianRing.equivPi A).restrictScalars K
    have : ∀ I : MaximalSpectrum A, Algebra.FormallyEtale K (A ⧸ I.asIdeal) := by
      have h := (Algebra.FormallyEtale.iff_of_equiv e).mp inferInstance
      exact (Algebra.FormallyEtale.pi_iff _).mp h
    exact (traceForm_nondegenerate_algEquiv_iff K A _ e).mpr
      ((traceForm_pi_nondegenerate_iff K _ _).2 fun _ ↦
        (Algebra.FormallyEtale.iff_isSeparable _ _).mp inferInstance)
  · intro hA
    have : IsArtinianRing A := isArtinian_of_tower K inferInstance
    have : IsReduced A := isReduced_of_traceForm_nondegenerate K A hA
    let e : A ≃ₐ[K] ∀ I : MaximalSpectrum A, A ⧸ I.asIdeal :=
      (IsArtinianRing.equivPi A).restrictScalars K
    have hsep := (traceForm_pi_nondegenerate_iff K _ _).mp
      ((traceForm_nondegenerate_algEquiv_iff K A _ e).mp hA)
    have hFEpi : Algebra.FormallyEtale K (∀ I : MaximalSpectrum A, A ⧸ I.asIdeal) := by
      rw [Algebra.FormallyEtale.pi_iff]
      exact fun I ↦ (Algebra.FormallyEtale.iff_isSeparable _ _).mpr (hsep I)
    have hFE : Algebra.FormallyEtale K A := (Algebra.FormallyEtale.iff_of_equiv e).mpr hFEpi
    have hFP : Algebra.FinitePresentation K A :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact ⟨hFE, hFP⟩

end VasiuICM.Foundations
