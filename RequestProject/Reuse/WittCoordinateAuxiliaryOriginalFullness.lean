import RequestProject.Reuse.WittCoordinateAuxiliaryOriginalFaithfulness
import RequestProject.Reuse.WittCoordinateAuxiliaryNormalMorphismLift
import RequestProject.Reuse.NormalOriginalMorphismSquares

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

variable (M N : Type*) [AddCommGroup M] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) M] [AddCommGroup N] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) N]

theorem wittCoordinateAuxiliaryOriginal_morphism_existsUnique_liftBack
    (U : P ≃ₗ[A] P) (U2 : P2 ≃ₗ[A] P2)
    (QM : Submodule A M) (QN : Submodule A N)
    (e : P ≃ₗ[A] M) (e2 : P2 ≃ₗ[A] N)
    (hc : QM.comap e.toLinearMap = Q) (hc2 : QN.comap e2.toLinearMap = Q2)
    (D : QM →ₛₗ[σ] M) (D2 : QN →ₛₗ[σ] N)
    (F : M →ₛₗ[σ] M) (F2 : N →ₛₗ[σ] N)
    (hD : Submodule.span A (Set.range D) = ⊤)
    (hact2 : ∀ (a : ↥I) (v : N) (q : QN), (q:N) = (a:A) • v → D2 q = F1 a • F2 v)
    (heD : ∀ q, e ((idealNormalSubmoduleDivided A I σ F1 l t U) q) = D (normalCoordinateSubmoduleEquiv A M I l t QM e hc q))
    (heD2 : ∀ q, e2 ((idealNormalSubmoduleDivided A I σ F1 l2 t2 U2) q) = D2 (normalCoordinateSubmoduleEquiv A N I l2 t2 QN e2 hc2 q))
    (heF : ∀ v, e ((idealNormalFrobenius A σ θ l t U) v) = F (e v))
    (heF2 : ∀ v, e2 ((idealNormalFrobenius A σ θ l2 t2 U2) v) = F2 (e2 v))
    (g : PB →ₗ[B] P2B) (gq : QB →ₗ[B] Q2B)
    (hg : ∀ q : QB, (gq q : P2B) = g (q : PB))
    (hgD : ∀ q : QB, g ((idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l t (finiteCoordinateAutomorphismReduction A B r l t U)) q) = (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2)) (gq q))
    (hgF : ∀ v : PB, g ((idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l t (finiteCoordinateAutomorphismReduction A B r l t U)) v) = (idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2)) (g v)) :
    ∃! f : M →ₗ[A] N, ∃ fq : QM →ₗ[A] QN,
      (∀ q : QM, (fq q : N) = f q) ∧
      (∀ q, f (D q) = D2 (fq q)) ∧ (∀ v, f (F v) = F2 (f v)) ∧
      ∀ v, normalOriginalSourceReduction A B r l2 t2 N e2 (f v) =
        g (normalOriginalSourceReduction A B r l t M e v) := by
  have hex := wittCoordinateAuxiliaryNormal_morphism_exists_lift p k n hn l t l2 t2 U U2 g gq hg hgD hgF
  rcases hex with ⟨fc,fqc,hfc,hfcD,hfcF,hred⟩
  let f := normalOriginalMorphism A M N l t l2 t2 e e2 fc
  let fq := normalOriginalQMorphism A M N I l t l2 t2 QM QN e e2 hc hc2 fqc
  have hf := normalOriginalQMorphism_coe A M N I l t l2 t2 QM QN e e2 hc hc2 fc fqc hfc
  have hfD := normalOriginalMorphism_divided_square A M N I l t l2 t2 QM QN e e2 hc hc2 σ
    (idealNormalSubmoduleDivided A I σ F1 l t U) (idealNormalSubmoduleDivided A I σ F1 l2 t2 U2) D D2 heD heD2 fc fqc (fun q => LinearMap.congr_fun hfcD q)
  have hfF := normalOriginalMorphism_frobenius_square A M N l t l2 t2 e e2 σ
    (idealNormalFrobenius A σ θ l t U) (idealNormalFrobenius A σ θ l2 t2 U2) F F2 heF heF2 fc (fun v => LinearMap.congr_fun hfcF v)
  have hr := normalOriginalMorphism_reduction_square A M N l t l2 t2 e e2 B r fc g hred
  refine ⟨f, ⟨fq,hf,hfD,hfF,hr⟩, ?_⟩
  intro f' hf'
  rcases hf' with ⟨fq',hco',hd',_,hr'⟩
  exact wittCoordinateAuxiliaryOriginal_morphism_unique_of_reduction p k n hn l t l2 t2 M N
    QM QN e e2 hc hc2 D D2 F2 hD hact2 f' f fq' fq hco' hf hd' hfD
    (fun v => (hr' v).trans (hr v).symm)

end VasiuICM
