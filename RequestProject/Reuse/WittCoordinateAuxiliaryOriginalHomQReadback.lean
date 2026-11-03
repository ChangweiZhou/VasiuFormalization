import RequestProject.Reuse.WittCoordinateAuxiliaryOriginalHomLift
import RequestProject.Reuse.NormalOriginalSourceQSquare

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ)
local notation "A" => S ⧸ J^(n+1)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "I" => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)
variable (P L T : Type*) [AddCommGroup P] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P]
  [AddCommGroup L] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) L] [AddCommGroup T] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) T]
  [Module.Finite (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P] [Module.Projective (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P]

variable (hn : 1 ≤ n)
local notation "σ" => wittCoordinateQuotientFrobenius p k (n+1)
local notation "F1" => wittCoordinateAuxiliaryDivided p k n hn
local notation "θ" => σ (Ideal.Quotient.mk (J^(n+1)) E)

local notation "B" => S ⧸ J^n
local notation "IB" => Ideal.span {Ideal.Quotient.mk (J^n) E}
local notation "ρ" => wittCoordinateQuotientStep p k n
local notation "τ" => wittCoordinateQuotientFrobenius p k n
local notation "θB" => τ (Ideal.Quotient.mk (J^n) E)

variable (P2 L2 T2 : Type*) [AddCommGroup P2] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P2]
  [AddCommGroup L2] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) L2] [AddCommGroup T2] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) T2]
  [Module.Finite (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P2] [Module.Projective (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P2]


theorem wittCoordinateAuxiliaryOriginalWindows_exists_fullFaithfulLift_Q
    (Q : Submodule A P) (d : (L × T) ≃ₗ[A] P)
    (hQ : Q = ((⊤ : Submodule A L).prod (I • (⊤ : Submodule A T))).map d.toLinearMap)
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : ↥I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = F1 a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤)
    (Q2 : Submodule A P2) (d2 : (L2 × T2) ≃ₗ[A] P2)
    (hQ2 : Q2 = ((⊤ : Submodule A L2).prod (I • (⊤ : Submodule A T2))).map d2.toLinearMap)
    (D2 : Q2 →ₛₗ[σ] P2) (F2 : P2 →ₛₗ[σ] P2)
    (hact2 : ∀ (a : ↥I) (v : P2) (q : Q2), (q:P2) = (a:A) • v → D2 q = F1 a • F2 v)
    (hD2 : Submodule.span A (Set.range D2) = ⊤) :
    ∃ r s r2 s2 : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P, ∃ e2 : ((Fin r2 → A) × (Fin s2 → A)) ≃ₗ[A] P2,
    ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
    ∃ hc2 : Q2.comap e2.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r2) (Fin s2)),
    ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)), ∃ U2 : ((Fin r2 → A) × (Fin s2 → A)) ≃ₗ[A] ((Fin r2 → A) × (Fin s2 → A)),
      (∀ q, e ((idealNormalSubmoduleDivided A I σ F1 (Fin r) (Fin s) U) q) = D (normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc q)) ∧
      (∀ v, e ((idealNormalFrobenius A σ θ (Fin r) (Fin s) U) v) = F (e v)) ∧
      (∀ q, e2 ((idealNormalSubmoduleDivided A I σ F1 (Fin r2) (Fin s2) U2) q) = D2 (normalCoordinateSubmoduleEquiv A P2 I (Fin r2) (Fin s2) Q2 e2 hc2 q)) ∧
      (∀ v, e2 ((idealNormalFrobenius A σ θ (Fin r2) (Fin s2) U2) v) = F2 (e2 v)) ∧
      ∀ (g : ((Fin r → B) × (Fin s → B)) →ₗ[B] ((Fin r2 → B) × (Fin s2 → B))) (gq : (LinearMap.range (idealNormalInclusion B IB (Fin r) (Fin s))) →ₗ[B] (LinearMap.range (idealNormalInclusion B IB (Fin r2) (Fin s2)))),
        (∀ q : LinearMap.range (idealNormalInclusion B IB (Fin r) (Fin s)), (gq q : ((Fin r2 → B) × (Fin s2 → B))) = g q) →
        (∀ q, g ((idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)) q) = (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r2) (Fin s2) (finiteCoordinateAutomorphismReduction A B ρ (Fin r2) (Fin s2) U2)) (gq q)) →
        (∀ v, g ((idealNormalFrobenius B τ θB (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)) v) = (idealNormalFrobenius B τ θB (Fin r2) (Fin s2) (finiteCoordinateAutomorphismReduction A B ρ (Fin r2) (Fin s2) U2)) (g v)) →
        ∃! f : P →ₗ[A] P2, ∃ fq : Q →ₗ[A] Q2,
          (∀ q : Q, (fq q : P2) = f q) ∧
          (∀ q, f (D q) = D2 (fq q)) ∧ (∀ v, f (F v) = F2 (f v)) ∧
          (∀ v, (normalOriginalSourceReduction A B ρ (Fin r2) (Fin s2) P2 e2) (f v) = g ((normalOriginalSourceReduction A B ρ (Fin r) (Fin s) P e) v)) ∧
          (∀ q, (normalOriginalSourceQReduction A B ρ I IB (Fin r2) (Fin s2) P2 Q2 e2 hc2 (wittCoordinateAuxiliaryIdeal_preimage p k n)) (fq q) = gq ((normalOriginalSourceQReduction A B ρ I IB (Fin r) (Fin s) P Q e hc (wittCoordinateAuxiliaryIdeal_preimage p k n)) q)) := by
  have hex := wittCoordinateAuxiliaryOriginalWindows_exists_fullFaithfulLift p k n P L T hn P2 L2 T2
    Q d hQ D F hact hD Q2 d2 hQ2 D2 F2 hact2 hD2
  rcases hex with ⟨r,s,r2,s2,e,e2,hc,hc2,U,U2,heD,heF,heD2,heF2,hm⟩
  refine ⟨r,s,r2,s2,e,e2,hc,hc2,U,U2,heD,heF,heD2,heF2,?_⟩
  intro g gq hg hgD hgF
  rcases hm g gq hg hgD hgF with ⟨f,⟨fq,hf,hfD,hfF,hr⟩,hu⟩
  refine ⟨f,⟨fq,hf,hfD,hfF,hr,?_⟩,?_⟩
  · exact normalOriginalSourceQSquare A B ρ I IB (wittCoordinateAuxiliaryIdeal_preimage p k n)
      (Fin r) (Fin s) (Fin r2) (Fin s2) P P2 Q Q2 e e2 hc hc2 f fq g gq hf hg hr
  · intro f' hf'
    rcases hf' with ⟨fq',hf',hd',hF',hr',_⟩
    exact hu f' ⟨fq',hf',hd',hF',hr'⟩

end VasiuICM
