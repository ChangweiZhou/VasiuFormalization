import RequestProject.Reuse.WittCoordinateOriginalIsoLift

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

variable (M : Type*) [AddCommGroup M] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) M]

theorem wittCoordinateAuxiliaryOriginal_presentations_uniqueIso
    (U : P ≃ₗ[A] P) (U2 : P2 ≃ₗ[A] P2)
    (QM : Submodule B M)
    (e : PB ≃ₗ[B] M) (e2 : P2B ≃ₗ[B] M)
    (hc : QM.comap e.toLinearMap = QB) (hc2 : QM.comap e2.toLinearMap = Q2B)
    (D : QM →ₛₗ[τ] M)
    (F : M →ₛₗ[τ] M)
    (heD : ∀ q, e ((idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l t (finiteCoordinateAutomorphismReduction A B r l t U)) q) = D ((normalCoordinateSubmoduleEquiv B M IB l t QM e hc) q))
    (heD2 : ∀ q, e2 ((idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2)) q) = D ((normalCoordinateSubmoduleEquiv B M IB l2 t2 QM e2 hc2) q))
    (heF : ∀ v, e ((idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l t (finiteCoordinateAutomorphismReduction A B r l t U)) v) = F (e v))
    (heF2 : ∀ v, e2 ((idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2)) v) = F (e2 v))
 :
    ∃! (fg : (P ≃ₗ[A] P2) × (Q ≃ₗ[A] Q2)),
      (∀ q : Q, (fg.2 q : P2) = fg.1 (q : P)) ∧
      (∀ q : Q, fg.1 ((idealNormalSubmoduleDivided A I σ F1 l t U) q) =
        (idealNormalSubmoduleDivided A I σ F1 l2 t2 U2) (fg.2 q)) ∧
      (∀ v : P, fg.1 ((idealNormalFrobenius A σ θ l t U) v) =
        (idealNormalFrobenius A σ θ l2 t2 U2) (fg.1 v)) ∧
      ∀ v : P, normalCoordinateOriginalReduction A B r l2 t2 M e2 (fg.1 v) = normalCoordinateOriginalReduction A B r l t M e v := by
  exact wittCoordinateAuxiliaryOriginal_iso_existsUnique_pair p k n hn l t l2 t2 M M
    U U2 QM QM e e2 hc hc2 D D F F heD heD2 heF heF2
    (LinearEquiv.refl B M) (LinearEquiv.refl B QM) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end VasiuICM
