import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Constants in a reduced integral algebra with preconnected spectrum

An integral element of a reduced algebra over a field belongs to a finite
reduced subalgebra. Its spectrum is discrete, and the dense image of the
ambient spectrum makes it preconnected. It is therefore a field. An
evaluation into the ground field identifies the element with its value.

The ambient algebra need not be finite dimensional or a domain.
-/

noncomputable section

universe u v

namespace VasiuICM

/-- An integral element of a reduced algebra with preconnected spectrum is
equal to the scalar obtained by any evaluation into the ground field. -/
theorem algebraMap_eval_eq_of_integral_reduced_preconnected
    (K : Type u) (C : Type v) [Field K] [CommRing C] [Algebra K C]
    [IsReduced C] [PreconnectedSpace (PrimeSpectrum C)]
    (eval : C →ₐ[K] K) {c : C} (hc : IsIntegral K c) :
    algebraMap K C (eval c) = c := by
  let B : Subalgebra K C := Algebra.adjoin K ({c} : Set C)
  let evalB : B →ₐ[K] K := eval.comp B.val
  letI : Nontrivial B := evalB.toRingHom.domain_nontrivial
  letI : Module.Finite K B := Algebra.finite_adjoin_simple_of_isIntegral hc
  letI : IsArtinianRing B := IsArtinianRing.of_finite K B
  letI : IsReduced B := isReduced_of_injective B.val Subtype.val_injective
  have hker : RingHom.ker B.val.toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective
  have hdense : DenseRange (PrimeSpectrum.comap B.val.toRingHom) := by
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    rw [hker]
    exact bot_le
  letI : PreconnectedSpace (PrimeSpectrum B) :=
    hdense.preconnectedSpace (PrimeSpectrum.continuous_comap _)
  letI : Subsingleton (PrimeSpectrum B) :=
    ⟨fun x y => isPreconnected_univ.subsingleton (Set.mem_univ x) (Set.mem_univ y)⟩
  have hfield : IsField B :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp inferInstance
  letI : Field B := hfield.toField
  have hB : algebraMap K B (eval c) =
      ⟨c, Algebra.subset_adjoin (Set.mem_singleton c)⟩ := by
    apply RingHom.injective evalB.toRingHom
    change evalB (algebraMap K B (eval c)) = eval c
    exact evalB.commutes (eval c)
  exact congrArg (fun b : B => (b : C)) hB

/-- A reduced integral algebra over a field, with preconnected prime
spectrum and an evaluation into that field, consists entirely of scalars. -/
theorem algebraMap_surjective_of_integral_reduced_preconnected
    (K : Type u) (C : Type v) [Field K] [CommRing C] [Algebra K C]
    [IsReduced C] [PreconnectedSpace (PrimeSpectrum C)]
    (hIntegral : ∀ c : C, IsIntegral K c) (eval : C →ₐ[K] K) :
    Function.Surjective (algebraMap K C) := by
  intro c
  exact ⟨eval c,
    algebraMap_eval_eq_of_integral_reduced_preconnected K C eval (hIntegral c)⟩

end VasiuICM

#print axioms VasiuICM.algebraMap_eval_eq_of_integral_reduced_preconnected
#print axioms VasiuICM.algebraMap_surjective_of_integral_reduced_preconnected
