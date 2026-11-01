import RequestProject.Reuse.PinnedCompletionFGKernel

/-! OWN pinned-only completion compatibility, downstream of the explicit
shifted-Cauchy kernel proof. No imported newer implementation. -/
noncomputable section
open Submodule
namespace VasiuICM.PinnedCompletion
variable {R : Type*} [CommRing R] (I : Ideal R)

/-- Modulo the actual nth power, equal completion elements have equal nth
coordinates; the converse is precisely the new FG kernel theorem. -/
theorem smodEq_iff_eval_eq (hI : I.FG) (n : ℕ) (x y : AdicCompletion I R) :
    x ≡ y [SMOD (I ^ n • (⊤ : Submodule R (AdicCompletion I R)))] ↔
      AdicCompletion.eval I R n x = AdicCompletion.eval I R n y := by
  rw [SModEq.sub_mem, ← ker_eval_eq_power_smul I hI n]
  change AdicCompletion.eval I R n (x-y) = 0 ↔ _
  rw [map_sub, sub_eq_zero]

/-- Diagonal evaluation of a Cauchy sequence in the completion gives its
actual inverse-limit limit. -/
theorem precomplete_of_fg (hI : I.FG) : IsPrecomplete I (AdicCompletion I R) where
  prec' f hf := by
    have heq {m n : ℕ} (hmn : m ≤ n) :
        AdicCompletion.eval I R m (f m) = AdicCompletion.eval I R m (f n) :=
      (smodEq_iff_eval_eq I hI m (f m) (f n)).mp (hf hmn)
    let L : AdicCompletion I R := ⟨fun n => (f n).val n, by
      intro m n hmn
      exact ((f n).property hmn).trans (heq hmn).symm⟩
    refine ⟨L, fun n => ?_⟩
    apply (smodEq_iff_eval_eq I hI n (f n) L).mpr
    rfl

theorem complete_of_fg (hI : I.FG) : IsAdicComplete I (AdicCompletion I R) where
  toIsHausdorff := inferInstance
  toIsPrecomplete := precomplete_of_fg I hI

/-- Scalar extension changes neither actual congruence relation. -/
theorem mapped_power_smodEq_iff (n : ℕ) (x y : AdicCompletion I R) :
    x ≡ y [SMOD ((I.map (algebraMap R (AdicCompletion I R))) ^ n •
      (⊤ : Submodule (AdicCompletion I R) (AdicCompletion I R)))] ↔
    x ≡ y [SMOD (I ^ n • (⊤ : Submodule R (AdicCompletion I R)))] := by
  rw [SModEq.sub_mem, SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top,
    Ideal.smul_top_eq_map, Ideal.map_pow]
  rfl

/-- Ring-adic self-completeness for the actual extended ideal, with FG(I). -/
theorem selfComplete_of_fg (hI : I.FG) :
    IsAdicComplete (I.map (algebraMap R (AdicCompletion I R))) (AdicCompletion I R) where
  toIsHausdorff := IsHausdorff.map_algebraMap_iff.mpr inferInstance
  toIsPrecomplete := {
    prec' := fun f hf => by
      obtain ⟨L, hL⟩ := (precomplete_of_fg I hI).prec (fun {m n} hmn =>
        (mapped_power_smodEq_iff I m (f m) (f n)).mp (hf hmn))
      exact ⟨L, fun n => (mapped_power_smodEq_iff I n (f n) L).mpr (hL n)⟩ }

/-- Reconcile the pinned evaluation definitions without modifying their maps. -/
theorem evalOne_zero_iff (x : AdicCompletion I R) :
    AdicCompletion.evalOneₐ I x = 0 ↔ AdicCompletion.eval I R 1 x = 0 := by
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
  have hread : AdicCompletion.evalOneₐ I (AdicCompletion.mk I R a) =
      Ideal.Quotient.mk I (a 1) := by
    rw [AdicCompletion.evalOneₐ, AlgHom.comp_apply, AdicCompletion.evalₐ_mk]
    rfl
  rw [hread]
  change Ideal.Quotient.mk I (a 1) = 0 ↔
    Submodule.Quotient.mk (p := (I ^ 1 • ⊤ : Submodule R R)) (a 1) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.Quotient.mk_eq_zero]
  simp

/-- The actual evalOne ring-hom kernel is the actual extended ideal. -/
theorem ker_evalOne_eq_map (hI : I.FG) :
    RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom =
      I.map (algebraMap R (AdicCompletion I R)) := by
  ext x
  change AdicCompletion.evalOneₐ I x = 0 ↔ _
  rw [evalOne_zero_iff]
  change x ∈ LinearMap.ker (AdicCompletion.eval I R 1) ↔ _
  rw [ker_eval_eq_power_smul I hI 1, pow_one, Ideal.smul_top_eq_map]
  rfl

#print axioms precomplete_of_fg
#print axioms selfComplete_of_fg
#print axioms ker_evalOne_eq_map
end VasiuICM.PinnedCompletion
