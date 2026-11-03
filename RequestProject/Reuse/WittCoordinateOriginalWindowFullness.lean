import RequestProject.Reuse.WittCoordinateOriginalWindowReadbacks
import RequestProject.Reuse.WittCoordinateOriginalMorphismLift

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ)
local notation "A" => S ⧸ J^n
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "I" => Ideal.span {Ideal.Quotient.mk (J^n) E}
variable (P L T : Type*) [AddCommGroup P] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) P]
  [AddCommGroup L] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) L] [AddCommGroup T] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) T]
  [Module.Finite (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) P] [Module.Projective (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) P]

variable (hn : 1 ≤ n)
local notation "σ" => wittCoordinateQuotientFrobenius p k n
local notation "θ" => σ (Ideal.Quotient.mk (J^n) E)

local notation "Up" => S ⧸ J^(n+1)
local notation "IU" => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)
local notation "ρ" => wittCoordinateQuotientStep p k n
local notation "σU" => wittCoordinateQuotientFrobenius p k (n+1)
local notation "DU" => wittCoordinateAuxiliaryDivided p k n hn
local notation "θU" => σU (Ideal.Quotient.mk (J^(n+1)) E)

variable (P2 L2 T2 : Type*) [AddCommGroup P2] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) P2]
  [AddCommGroup L2] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) L2] [AddCommGroup T2] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) T2]
  [Module.Finite (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) P2] [Module.Projective (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) P2]


theorem wittCoordinatePrincipalWindows_exists_fullLift
    (Q : Submodule A P) (d : (L × T) ≃ₗ[A] P)
    (hQ : Q = ((⊤ : Submodule A L).prod (I • (⊤ : Submodule A T))).map d.toLinearMap)
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : ↥I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = ((wittCoordinateQuotientFrameData p k n).divided) a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤)
    (Q2 : Submodule A P2) (d2 : (L2 × T2) ≃ₗ[A] P2)
    (hQ2 : Q2 = ((⊤ : Submodule A L2).prod (I • (⊤ : Submodule A T2))).map d2.toLinearMap)
    (D2 : Q2 →ₛₗ[σ] P2) (F2 : P2 →ₛₗ[σ] P2)
    (hact2 : ∀ (a : ↥I) (v : P2) (q : Q2), (q:P2) = (a:A) • v → D2 q = ((wittCoordinateQuotientFrameData p k n).divided) a • F2 v)
    (hD2 : Submodule.span A (Set.range D2) = ⊤) :
    ∃ r s r2 s2 : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P, ∃ e2 : ((Fin r2 → A) × (Fin s2 → A)) ≃ₗ[A] P2,
    ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
    ∃ hc2 : Q2.comap e2.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r2) (Fin s2)),
    ∃ U : ((Fin r → Up) × (Fin s → Up)) ≃ₗ[Up] ((Fin r → Up) × (Fin s → Up)), ∃ U2 : ((Fin r2 → Up) × (Fin s2 → Up)) ≃ₗ[Up] ((Fin r2 → Up) × (Fin s2 → Up)),
    (∀ q, e ((idealNormalSubmoduleDivided A I σ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction Up A ρ (Fin r) (Fin s) U)) q) = D ((normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc) q)) ∧
    (∀ v, e ((idealNormalFrobenius A σ θ (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction Up A ρ (Fin r) (Fin s) U)) v) = F (e v)) ∧
    (∀ q, e2 ((idealNormalSubmoduleDivided A I σ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r2) (Fin s2) (finiteCoordinateAutomorphismReduction Up A ρ (Fin r2) (Fin s2) U2)) q) = D2 ((normalCoordinateSubmoduleEquiv A P2 I (Fin r2) (Fin s2) Q2 e2 hc2) q)) ∧
    (∀ v, e2 ((idealNormalFrobenius A σ θ (Fin r2) (Fin s2) (finiteCoordinateAutomorphismReduction Up A ρ (Fin r2) (Fin s2) U2)) v) = F2 (e2 v)) ∧
    ∀ (g : P →ₗ[A] P2) (gq : Q →ₗ[A] Q2),
      (∀ q : Q, (gq q : P2) = g q) →
      (∀ q, g (D q) = D2 (gq q)) → (∀ v, g (F v) = F2 (g v)) →
      ∃! f : ((Fin r → Up) × (Fin s → Up)) →ₗ[Up] ((Fin r2 → Up) × (Fin s2 → Up)), ∃ fq : (LinearMap.range (idealNormalInclusion Up IU (Fin r) (Fin s))) →ₗ[Up] (LinearMap.range (idealNormalInclusion Up IU (Fin r2) (Fin s2))),
        (∀ q : LinearMap.range (idealNormalInclusion Up IU (Fin r) (Fin s)), (fq q : ((Fin r2 → Up) × (Fin s2 → Up))) = f q) ∧
        f.comp (idealNormalSubmoduleDivided Up IU σU DU (Fin r) (Fin s) U) = (idealNormalSubmoduleDivided Up IU σU DU (Fin r2) (Fin s2) U2).comp fq ∧
        f.comp (idealNormalFrobenius Up σU θU (Fin r) (Fin s) U) = (idealNormalFrobenius Up σU θU (Fin r2) (Fin s2) U2).comp f ∧
        ∀ v, normalCoordinateOriginalReduction Up A ρ (Fin r2) (Fin s2) P2 e2 (f v) =
          g (normalCoordinateOriginalReduction Up A ρ (Fin r) (Fin s) P e v) := by
  have h1 := wittCoordinatePrincipalWindow_exists_canonicalReadbacks p k n P L T hn Q d hQ D F hact hD
  rcases h1 with ⟨r,s,e,hc,U,_,_,_,_,_,heD,heF⟩
  have h2 := wittCoordinatePrincipalWindow_exists_canonicalReadbacks p k n P2 L2 T2 hn Q2 d2 hQ2 D2 F2 hact2 hD2
  rcases h2 with ⟨r2,s2,e2,hc2,U2,_,_,_,_,_,heD2,heF2⟩
  refine ⟨r,s,r2,s2,e,e2,hc,hc2,U,U2,heD,heF,heD2,heF2,?_⟩
  intro g gq hg hgD hgF
  exact wittCoordinateAuxiliaryOriginal_morphism_existsUnique_lift p k n hn (Fin r) (Fin s) (Fin r2) (Fin s2) P P2
    U U2 Q Q2 e e2 hc hc2 D D2 F F2 heD heD2 heF heF2 g gq hg hgD hgF

end VasiuICM
