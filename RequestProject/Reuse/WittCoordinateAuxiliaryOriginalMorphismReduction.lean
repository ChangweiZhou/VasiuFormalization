import RequestProject.Reuse.WittCoordinateAuxiliaryOriginalWindowReduction
import RequestProject.Reuse.NormalOriginalSourceMorphismSquares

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


theorem wittCoordinateAuxiliaryOriginalWindows_exists_morphismReduction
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
      (∀ q, (normalOriginalSourceReduction A B ρ (Fin r) (Fin s) P e) (D q) = (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)) ((normalOriginalSourceQReduction A B ρ I IB (Fin r) (Fin s) P Q e hc (wittCoordinateAuxiliaryIdeal_preimage p k n)) q)) ∧
      (∀ v, (normalOriginalSourceReduction A B ρ (Fin r) (Fin s) P e) (F v) = (idealNormalFrobenius B τ θB (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)) ((normalOriginalSourceReduction A B ρ (Fin r) (Fin s) P e) v)) ∧
      (∀ q, (normalOriginalSourceReduction A B ρ (Fin r2) (Fin s2) P2 e2) (D2 q) = (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r2) (Fin s2) (finiteCoordinateAutomorphismReduction A B ρ (Fin r2) (Fin s2) U2)) ((normalOriginalSourceQReduction A B ρ I IB (Fin r2) (Fin s2) P2 Q2 e2 hc2 (wittCoordinateAuxiliaryIdeal_preimage p k n)) q)) ∧
      (∀ v, (normalOriginalSourceReduction A B ρ (Fin r2) (Fin s2) P2 e2) (F2 v) = (idealNormalFrobenius B τ θB (Fin r2) (Fin s2) (finiteCoordinateAutomorphismReduction A B ρ (Fin r2) (Fin s2) U2)) ((normalOriginalSourceReduction A B ρ (Fin r2) (Fin s2) P2 e2) v)) ∧
      ∀ (g : P →ₗ[A] P2) (gq : Q →ₗ[A] Q2),
        (∀ q : Q, (gq q : P2) = g q) →
        (∀ q, g (D q) = D2 (gq q)) → (∀ v, g (F v) = F2 (g v)) →
        ∃! gB : ((Fin r → B) × (Fin s → B)) →ₗ[B] ((Fin r2 → B) × (Fin s2 → B)), ∃ gqB : (LinearMap.range (idealNormalInclusion B IB (Fin r) (Fin s))) →ₗ[B] (LinearMap.range (idealNormalInclusion B IB (Fin r2) (Fin s2))),
          (∀ q : LinearMap.range (idealNormalInclusion B IB (Fin r) (Fin s)), (gqB q : ((Fin r2 → B) × (Fin s2 → B))) = gB q) ∧
          (∀ q, gB ((idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)) q) = (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r2) (Fin s2) (finiteCoordinateAutomorphismReduction A B ρ (Fin r2) (Fin s2) U2)) (gqB q)) ∧
          (∀ v, gB ((idealNormalFrobenius B τ θB (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)) v) = (idealNormalFrobenius B τ θB (Fin r2) (Fin s2) (finiteCoordinateAutomorphismReduction A B ρ (Fin r2) (Fin s2) U2)) (gB v)) ∧
          (∀ v, gB ((normalOriginalSourceReduction A B ρ (Fin r) (Fin s) P e) v) = (normalOriginalSourceReduction A B ρ (Fin r2) (Fin s2) P2 e2) (g v)) ∧
          (∀ q, gqB ((normalOriginalSourceQReduction A B ρ I IB (Fin r) (Fin s) P Q e hc (wittCoordinateAuxiliaryIdeal_preimage p k n)) q) = (normalOriginalSourceQReduction A B ρ I IB (Fin r2) (Fin s2) P2 Q2 e2 hc2 (wittCoordinateAuxiliaryIdeal_preimage p k n)) (gq q)) := by
  have h1 := wittCoordinateAuxiliaryOriginalWindow_exists_reduction p k n P L T hn Q d hQ D F hact hD
  rcases h1 with ⟨r,s,e,hc,U,hd,hf,_,hs,_,_⟩
  have h2 := wittCoordinateAuxiliaryOriginalWindow_exists_reduction p k n P2 L2 T2 hn Q2 d2 hQ2 D2 F2 hact2 hD2
  rcases h2 with ⟨r2,s2,e2,hc2,U2,hd2,hf2,_,_,_,_⟩
  refine ⟨r,s,r2,s2,e,e2,hc,hc2,U,U2,hd,hf,hd2,hf2,?_⟩
  intro g gq hg hgD hgF
  have hgmem : ∀ q : Q, g q ∈ Q2 := fun q => (hg q) ▸ (gq q).property
  refine ⟨normalOriginalSourceMorphismReduction A B ρ (Fin r) (Fin s) (Fin r2) (Fin s2) P P2 e e2 g,
    ⟨normalOriginalSourceQMorphismReduction A B ρ I IB (wittCoordinateQuotientStep_surjective p k n) (wittCoordinateAuxiliaryIdeal_preimage p k n) (Fin r) (Fin s) (Fin r2) (Fin s2) P P2 Q Q2 e e2 hc hc2 g hgmem, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact normalOriginalSourceQMorphismReduction_coe A B ρ I IB (wittCoordinateQuotientStep_surjective p k n) (wittCoordinateAuxiliaryIdeal_preimage p k n) (Fin r) (Fin s) (Fin r2) (Fin s2) P P2 Q Q2 e e2 hc hc2 g hgmem
  · exact normalOriginalSourceMorphismReduction_divided_square A B ρ I IB (wittCoordinateQuotientStep_surjective p k n) (wittCoordinateAuxiliaryIdeal_preimage p k n) (Fin r) (Fin s) (Fin r2) (Fin s2) P P2 Q Q2 e e2 hc hc2 g hgmem σ τ D D2 (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)) (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r2) (Fin s2) (finiteCoordinateAutomorphismReduction A B ρ (Fin r2) (Fin s2) U2)) hd hd2 gq hg hgD
  · exact normalOriginalSourceMorphismReduction_frobenius_square A B ρ (wittCoordinateQuotientStep_surjective p k n)
      (Fin r) (Fin s) (Fin r2) (Fin s2) P P2 e e2 g σ τ F F2 (idealNormalFrobenius B τ θB (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)) (idealNormalFrobenius B τ θB (Fin r2) (Fin s2) (finiteCoordinateAutomorphismReduction A B ρ (Fin r2) (Fin s2) U2)) hf hf2 hgF
  · exact normalOriginalSourceMorphismReduction_readback A B ρ (Fin r) (Fin s) (Fin r2) (Fin s2) P P2 e e2 g
  · exact normalOriginalSourceQMorphismReduction_readback A B ρ I IB (wittCoordinateQuotientStep_surjective p k n) (wittCoordinateAuxiliaryIdeal_preimage p k n) (Fin r) (Fin s) (Fin r2) (Fin s2) P P2 Q Q2 e e2 hc hc2 g hgmem gq hg
  · intro gB hgB
    rcases hgB with ⟨gqB,_,_,_,hred,_⟩
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := hs v
    exact (hred w).trans (normalOriginalSourceMorphismReduction_readback A B ρ (Fin r) (Fin s) (Fin r2) (Fin s2) P P2 e e2 g w).symm

end VasiuICM
