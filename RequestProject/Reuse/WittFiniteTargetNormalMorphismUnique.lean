import RequestProject.Reuse.IdealNormalLocallyNilpotentMorphismUnique
import RequestProject.Reuse.WittFiniteTargetKernelScalarReadback
import RequestProject.Reuse.WittFiniteTargetRelativeRelation
import RequestProject.Reuse.WittFiniteTargetRelativeReadbacks

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetNormal_morphism_unique"

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l t l2 t2 : Type*) [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn
local notation "P" => ((l → A) × (t → A))
local notation "P2" => ((l2 → A) × (t2 → A))

/-- Genuine actual normal morphisms with equal finite-step reductions coincide.
All scalar kernel and pointwise nilpotence hypotheses are discharged internally. -/
theorem wittFiniteTargetNormal_morphism_unique :
    let r := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker r
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let D := wittFiniteTargetEnlargedDivided p k n hn hp
    let Q := LinearMap.range (idealNormalInclusion A I l t)
    let Q2 := LinearMap.range (idealNormalInclusion A I l2 t2)
    ∀ (U : P ≃ₗ[A] P) (U2 : P2 ≃ₗ[A] P2)
      (f1 f2 : P →ₗ[A] P2) (fq1 fq2 : Q →ₗ[A] Q2),
      (∀ q : Q, (fq1 q : P2) = f1 (q:P)) →
      (∀ q : Q, (fq2 q : P2) = f2 (q:P)) →
      f1.comp (idealNormalSubmoduleDivided A I σ D l t U) =
        (idealNormalSubmoduleDivided A I σ D l2 t2 U2).comp fq1 →
      f2.comp (idealNormalSubmoduleDivided A I σ D l t U) =
        (idealNormalSubmoduleDivided A I σ D l2 t2 U2).comp fq2 →
      f1.comp (idealNormalFrobenius A σ (p:A) l t U) =
        (idealNormalFrobenius A σ (p:A) l2 t2 U2).comp f1 →
      f2.comp (idealNormalFrobenius A σ (p:A) l t U) =
        (idealNormalFrobenius A σ (p:A) l2 t2 U2).comp f2 →
      (∀ v : P, finiteCoordinateReduction A B r l2 t2 (f1 v) =
        finiteCoordinateReduction A B r l2 t2 (f2 v)) →
      f1 = f2 ∧ fq1 = fq2 := by
  intro r I σ D Q Q2 U U2 f1 f2 fq1 fq2 hc1 hc2 hD1 hD2 hF1 hF2 hred
  have hKI : RingHom.ker r ≤ I := le_sup_right
  have h := idealNormalLocallyNilpotent_morphism_unique A B r p I hKI σ D
    (wittFiniteTargetRelativeDivided p k n hn) l t l2 t2
    (wittFiniteTargetRelativeDivided_frobenius_relation p k n hn)
    (wittFiniteTargetEnlargedDivided_kernel_inclusion p k n hn hp)
    (wittFiniteTargetRelativeDivided_locally_nilpotent p k n hn)
    U U2 f1 f2 fq1 fq2 hc1 hc2 hD1 hD2 hF1 hF2 hred
  exact h
end VasiuICM
