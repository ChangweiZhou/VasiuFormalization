import RequestProject.Reuse.WittCoordinateAuxiliaryNormalIsoUnique
import RequestProject.Reuse.NormalCoordinateMorphismSquares
import RequestProject.Reuse.NormalOriginalMorphismReduction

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

variable (M N : Type*) [AddCommGroup M] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) M] [AddCommGroup N] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) N]

theorem wittCoordinateAuxiliaryOriginal_iso_existsUnique_pair
    (U : P ≃ₗ[A] P) (U2 : P2 ≃ₗ[A] P2)
    (QM : Submodule B M) (QN : Submodule B N)
    (e : PB ≃ₗ[B] M) (e2 : P2B ≃ₗ[B] N)
    (hc : QM.comap e.toLinearMap = QB) (hc2 : QN.comap e2.toLinearMap = Q2B)
    (D : QM →ₛₗ[τ] M) (D2 : QN →ₛₗ[τ] N)
    (F : M →ₛₗ[τ] M) (F2 : N →ₛₗ[τ] N)
    (heD : ∀ q, e ((idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l t (finiteCoordinateAutomorphismReduction A B r l t U)) q) = D ((normalCoordinateSubmoduleEquiv B M IB l t QM e hc) q))
    (heD2 : ∀ q, e2 ((idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2)) q) = D2 ((normalCoordinateSubmoduleEquiv B N IB l2 t2 QN e2 hc2) q))
    (heF : ∀ v, e ((idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l t (finiteCoordinateAutomorphismReduction A B r l t U)) v) = F (e v))
    (heF2 : ∀ v, e2 ((idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2)) v) = F2 (e2 v))
    (g : M ≃ₗ[B] N) (gq : QM ≃ₗ[B] QN)
    (hg : ∀ q : QM, (gq q : N) = g q)
    (hgD : ∀ q, g (D q) = D2 (gq q))
    (hgF : ∀ v, g (F v) = F2 (g v)) :
    ∃! (fg : (P ≃ₗ[A] P2) × (Q ≃ₗ[A] Q2)),
      (∀ q : Q, (fg.2 q : P2) = fg.1 (q : P)) ∧
      (∀ q : Q, fg.1 ((idealNormalSubmoduleDivided A I σ F1 l t U) q) =
        (idealNormalSubmoduleDivided A I σ F1 l2 t2 U2) (fg.2 q)) ∧
      (∀ v : P, fg.1 ((idealNormalFrobenius A σ θ l t U) v) =
        (idealNormalFrobenius A σ θ l2 t2 U2) (fg.1 v)) ∧
      ∀ v : P, normalCoordinateOriginalReduction A B r l2 t2 N e2 (fg.1 v) = g (normalCoordinateOriginalReduction A B r l t M e v) := by
  have hg0 := normalCoordinateQMorphism_coe B M N IB l t l2 t2 QM QN e e2 hc hc2 g.toLinearMap gq.toLinearMap hg
  have hd0 := normalCoordinateMorphism_divided_square B M N IB l t l2 t2 QM QN e e2 hc hc2 τ
    (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l t (finiteCoordinateAutomorphismReduction A B r l t U)) (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2)) D D2 heD heD2 g.toLinearMap gq.toLinearMap hgD
  have hf0 := normalCoordinateMorphism_frobenius_square B M N l t l2 t2 e e2 τ
    (idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l t (finiteCoordinateAutomorphismReduction A B r l t U)) (idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2)) F F2 heF heF2 g.toLinearMap hgF
  let gc : PB ≃ₗ[B] P2B := e.trans (g.trans e2.symm)
  let gqc : QB ≃ₗ[B] Q2B := (normalCoordinateSubmoduleEquiv B M IB l t QM e hc).trans
    (gq.trans (normalCoordinateSubmoduleEquiv B N IB l2 t2 QN e2 hc2).symm)
  have hex := wittCoordinateAuxiliaryNormal_iso_existsUnique_pair p k n hn l t l2 t2 U U2 gc gqc hg0 hd0 hf0
  rcases hex with ⟨fg, ⟨hf, hfD, hfF, hr⟩, hu⟩
  refine ⟨fg, ⟨hf, hfD, hfF, ?_⟩, ?_⟩
  · exact (normalOriginalMorphismReduction_iff A B r l t l2 t2 M N e e2 fg.1.toLinearMap g.toLinearMap).mp hr
  · intro fg' hfg'
    rcases hfg' with ⟨hq', hd', hF', hr'⟩
    exact hu fg' ⟨hq', hd', hF',
      (normalOriginalMorphismReduction_iff A B r l t l2 t2 M N e e2 fg'.1.toLinearMap g.toLinearMap).mpr hr'⟩

end VasiuICM
