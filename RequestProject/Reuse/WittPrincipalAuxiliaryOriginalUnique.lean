import RequestProject.Reuse.WittPrincipalAuxiliaryOriginalEnlargement
import RequestProject.Reuse.IdealEnlargementDividedUnique
noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ)
local notation "A" => S ⧸ J^(n+1)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "H" => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E}
variable (P L T : Type*) [AddCommGroup P] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P]
  [AddCommGroup L] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) L] [AddCommGroup T] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) T]
  [Module.Finite (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P] [Module.Projective (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P]

variable (hn : 1 ≤ n)
local notation "σ" => wittCoordinateQuotientFrobenius p k (n+1)
local notation "θ" => σ (Ideal.Quotient.mk (J^(n+1)) E)

local notation "I" => H ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)

include hn

theorem wittPrincipalAuxiliaryOriginal_existsUnique_enlargement
    (Q : Submodule A P) (d : (L × T) ≃ₗ[A] P)
    (hQ : Q = ((⊤ : Submodule A L).prod (H • (⊤ : Submodule A T))).map d.toLinearMap)
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : H) (v : P) (q : Q), (q:P) = (a:A) • v →
      D q = (wittCoordinateQuotientFrameData p k (n+1)).divided a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    ∃! DI : ↥(Q ⊔ idealModuleProduct A P I) →ₛₗ[σ] P,
      (∀ q : Q, DI (Submodule.inclusion (show Q ≤ Q ⊔ idealModuleProduct A P I from le_sup_left) q) = D q) ∧
      (∀ (a : ↥I) (v : P) (q : ↥(Q ⊔ idealModuleProduct A P I)),
        (q:P) = (a:A) • v → DI q = wittCoordinateAuxiliaryDivided p k n hn a • F v) ∧
      Submodule.span A (Set.range DI) = ⊤ ∧
      (∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
        (Q ⊔ idealModuleProduct A P I).comap e.toLinearMap =
          LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s))) := by
  have hp := wittPrincipalAuxiliaryOriginal_exists_enlargement p k n P L T hn Q d hQ D F hact hD
  obtain ⟨DI,hDI⟩ := hp
  refine ⟨DI,hDI,?_⟩
  intro DI' hDI'
  exact idealEnlargement_divided_unique A P I σ (wittCoordinateAuxiliaryDivided p k n hn)
    Q (Q ⊔ idealModuleProduct A P I) (show Q ≤ Q ⊔ idealModuleProduct A P I from le_sup_left)
    (show idealModuleProduct A P I ≤ Q ⊔ idealModuleProduct A P I from le_sup_right) rfl
    DI' DI F (fun a v => hDI'.2.1 a v _ rfl) (fun a v => hDI.2.1 a v _ rfl)
    (fun q => (hDI'.1 q).trans (hDI.1 q).symm)
end VasiuICM
