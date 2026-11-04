import RequestProject.Reuse.WittFiniteTargetNormalRepresentationLift
import RequestProject.Reuse.IdealNormalRepresentationMorphismLaws
import RequestProject.Reuse.WittFiniteTargetEnlargedGenerator
import RequestProject.Reuse.WittFiniteTargetEnlargedRelation

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetNormal_exists_morphism_lift"

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l t l2 t2 : Type*) [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn
local notation "P" => ((l → A) × (t → A))
local notation "P2" => ((l2 → A) × (t2 → A))
local notation "PB" => ((l → B) × (t → B))
local notation "P2B" => ((l2 → B) × (t2 → B))

/-- Lift a genuine downstairs normal morphism over the actual enlarged finite-target step.
The source and target normal operators and all scalar witnesses are produced by existing donors. -/
theorem wittFiniteTargetNormal_exists_morphism_lift :
    let r := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker r
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let τ := wittFiniteTargetFrobenius p k n hn
    let D := wittFiniteTargetEnlargedDivided p k n hn hp
    let G := wittFiniteTargetDividedFrobenius p k n hn hp
    let Q := LinearMap.range (idealNormalInclusion A I l t)
    let Q2 := LinearMap.range (idealNormalInclusion A I l2 t2)
    let QB := LinearMap.range (idealNormalInclusion B J l t)
    let Q2B := LinearMap.range (idealNormalInclusion B J l2 t2)
    ∀ (U : P ≃ₗ[A] P) (U2 : P2 ≃ₗ[A] P2),
    let V := finiteCoordinateAutomorphismReduction A B r l t U
    let V2 := finiteCoordinateAutomorphismReduction A B r l2 t2 U2
    let DB := idealNormalSubmoduleDivided B J τ G l t V
    let FB := idealNormalFrobenius B τ (p:B) l t V
    let D2B := idealNormalSubmoduleDivided B J τ G l2 t2 V2
    let F2B := idealNormalFrobenius B τ (p:B) l2 t2 V2
    ∀ (g : PB →ₗ[B] P2B) (gq : QB →ₗ[B] Q2B),
      (∀ q : QB, (gq q : P2B) = g (q:PB)) →
      (∀ q : QB, g (DB q) = D2B (gq q)) →
      (∀ v : PB, g (FB v) = F2B (g v)) →
      ∃ (f : P →ₗ[A] P2) (fq : Q →ₗ[A] Q2),
        (∀ q : Q, (fq q : P2) = f (q:P)) ∧
        f.comp (idealNormalSubmoduleDivided A I σ D l t U) =
          (idealNormalSubmoduleDivided A I σ D l2 t2 U2).comp fq ∧
        f.comp (idealNormalFrobenius A σ (p:A) l t U) =
          (idealNormalFrobenius A σ (p:A) l2 t2 U2).comp f ∧
        ∀ v : P, finiteCoordinateReduction A B r l2 t2 (f v) =
          g (finiteCoordinateReduction A B r l t v) := by
  dsimp only
  intro U U2 g gq hg hgD hgF
  have hr := wittFiniteTargetNormal_exists_representation_lift p k n hn hp l t l2 t2
    U U2 g gq hg hgD hgF
  obtain ⟨f,fq,hcoe,hrep,hred⟩ := hr
  have hlaws := idealNormalRepresentation_morphism_laws A
    (RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker (wittFiniteTargetStepMap p k n hn))
    (wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
    (wittFiniteTargetEnlargedDivided p k n hn hp) (p:A) l t l2 t2
    (wittFiniteTargetEnlargedDivided_frobenius_relation p k n hn hp)
    (wittFiniteTargetEnlargedGenerator p k n hn hp)
    (wittFiniteTargetEnlargedGenerator_divided p k n hn hp)
    U U2 f fq hcoe hrep
  exact ⟨f,fq,hcoe,hlaws.1,hlaws.2,hred⟩
end VasiuICM
