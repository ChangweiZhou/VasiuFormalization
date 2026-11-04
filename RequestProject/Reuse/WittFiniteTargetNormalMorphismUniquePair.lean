import RequestProject.Reuse.WittFiniteTargetNormalMorphismLift
import RequestProject.Reuse.WittFiniteTargetNormalMorphismUnique
import RequestProject.Reuse.IdealNormalMorphismQReduction

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetNormal_existsUnique_morphism_pair"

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

/-- Unique literal pair lifting a downstairs normal morphism, with both reduction squares. -/
theorem wittFiniteTargetNormal_existsUnique_morphism_pair :
    let r := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker r
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let hIJ : Ideal.comap r J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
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
      ∃! fg : (P →ₗ[A] P2) × (Q →ₗ[A] Q2),
        (∀ q : Q, (fg.2 q : P2) = fg.1 (q:P)) ∧
        fg.1.comp (idealNormalSubmoduleDivided A I σ D l t U) =
          (idealNormalSubmoduleDivided A I σ D l2 t2 U2).comp fg.2 ∧
        fg.1.comp (idealNormalFrobenius A σ (p:A) l t U) =
          (idealNormalFrobenius A σ (p:A) l2 t2 U2).comp fg.1 ∧
        (∀ v : P, finiteCoordinateReduction A B r l2 t2 (fg.1 v) =
          g (finiteCoordinateReduction A B r l t v)) ∧
        ∀ q : Q, idealNormalSubmoduleReduction A B r I J l2 t2 hIJ (fg.2 q) =
          gq (idealNormalSubmoduleReduction A B r I J l t hIJ q) := by
  intro r I J hIJ σ τ D G Q Q2 QB Q2B U U2 V V2 DB FB D2B F2B g gq hg hgD hgF
  have he := wittFiniteTargetNormal_exists_morphism_lift p k n hn hp l t l2 t2
    U U2 g gq hg hgD hgF
  obtain ⟨f,fq,hcoe,hD,hF,hred⟩ := he
  have hq := idealNormalMorphism_q_reduction A B r I J l t l2 t2 hIJ
    f fq g gq hcoe hg hred
  refine ⟨(f,fq),⟨hcoe,hD,hF,hred,hq⟩,?_⟩
  intro fg hh
  rcases hh with ⟨hc',hD',hF',hr',hq'⟩
  have hu := wittFiniteTargetNormal_morphism_unique p k n hn hp l t l2 t2
    U U2 fg.1 f fg.2 fq hc' hcoe hD' hD hF' hF
    (fun v => (hr' v).trans (hred v).symm)
  exact Prod.ext hu.1 hu.2
end VasiuICM
