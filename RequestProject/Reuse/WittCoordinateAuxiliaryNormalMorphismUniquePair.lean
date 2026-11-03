import RequestProject.Reuse.WittCoordinateAuxiliaryNormalMorphismUniqueLift
import RequestProject.Reuse.WittCoordinateAuxiliaryMorphismReduction
import RequestProject.Reuse.WittCoordinateAuxiliarySubmoduleReduction
import RequestProject.Reuse.WittCoordinateAuxiliaryNormalKernel
import RequestProject.Reuse.FiniteCoordinateAutomorphismReduction

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ) (hn : 1 ≤ n) (l t : Type*) [Fintype l] [Fintype t]
local notation "A" => S ⧸ J^(n+1)
local notation "I" => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)
local notation "P" => ((l → A) × (t → A))
local notation "F1" => wittCoordinateAuxiliaryDivided p k n hn
local notation "σ" => wittCoordinateQuotientFrobenius p k (n+1)
local notation "θ" => σ (Ideal.Quotient.mk (J^(n+1)) E)

local notation "B" => S ⧸ J^n
local notation "IB" => Ideal.span {Ideal.Quotient.mk (J^n) E}
local notation "r" => wittCoordinateQuotientStep p k n
local notation "τ" => wittCoordinateQuotientFrobenius p k n
local notation "PB" => ((l → B) × (t → B))

variable (l2 t2 : Type*) [Fintype l2] [Fintype t2]
local notation "P2" => ((l2 → A) × (t2 → A))
local notation "P2B" => ((l2 → B) × (t2 → B))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
local notation "Q2" => LinearMap.range (idealNormalInclusion A I l2 t2)
local notation "QB" => LinearMap.range (idealNormalInclusion B IB l t)
local notation "Q2B" => LinearMap.range (idealNormalInclusion B IB l2 t2)

theorem wittCoordinateAuxiliaryNormal_morphism_existsUnique_pair
    (U : P ≃ₗ[A] P) (U2 : P2 ≃ₗ[A] P2)
    (g : PB →ₗ[B] P2B) (gq : QB →ₗ[B] Q2B)
    (hg : ∀ q : QB, (gq q : P2B) = g (q : PB))
    (hgD : ∀ q : QB, g ((idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l t (finiteCoordinateAutomorphismReduction A B r l t U)) q) = (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2)) (gq q))
    (hgF : ∀ v : PB, g ((idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l t (finiteCoordinateAutomorphismReduction A B r l t U)) v) = (idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2)) (g v)) :
    ∃! (fg : (P →ₗ[A] P2) × (Q →ₗ[A] Q2)),
      (∀ q : Q, (fg.2 q : P2) = fg.1 (q : P)) ∧
      fg.1.comp (idealNormalSubmoduleDivided A I σ F1 l t U) = (idealNormalSubmoduleDivided A I σ F1 l2 t2 U2).comp fg.2 ∧ fg.1.comp (idealNormalFrobenius A σ θ l t U) = (idealNormalFrobenius A σ θ l2 t2 U2).comp fg.1 ∧
      ∀ v : P, finiteCoordinateReduction A B r l2 t2 (fg.1 v) = g (finiteCoordinateReduction A B r l t v) := by
  have hex := wittCoordinateAuxiliaryNormal_morphism_existsUnique_lift p k n hn l t l2 t2 U U2 g gq hg hgD hgF
  rcases hex with ⟨f, ⟨fq, hf, hfD, hfF, hred⟩, huniq⟩
  refine ⟨(f, fq), ⟨hf, hfD, hfF, hred⟩, ?_⟩
  intro fg hfg
  have he : fg.1 = f := huniq fg.1 ⟨fg.2, hfg⟩
  apply Prod.ext he
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  exact (hfg.1 q).trans ((LinearMap.congr_fun he (q : P)).trans (hf q).symm)

end VasiuICM
