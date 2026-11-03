import RequestProject.Reuse.OriginalHodgeSubmoduleRestriction
import RequestProject.Reuse.WittCoordinateAuxiliaryNormalPresentation
import RequestProject.Reuse.WittCoordinatePrincipalAuxiliaryDividedRestriction
import RequestProject.Reuse.WittCoordinateQuotientLocal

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

include hn in
theorem wittAuxiliaryOriginalHodge_restriction
    (Q : Submodule A P) (d : (L × T) ≃ₗ[A] P)
    (hQ : Q = ((⊤ : Submodule A L).prod (I • (⊤ : Submodule A T))).map d.toLinearMap)
    (V W : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P))))
    (hVW : IsCompl V W)
    (hV : Set.image (idealProductQuotientFactor A P H I (show H ≤ I from le_sup_left))
      (V : Set _) = (Q.map (idealProductQuotientProjection A P I) : Set _))
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : ↥I) (v : P) (q : Q), (q:P) = (a:A) • v →
      D q = wittCoordinateAuxiliaryDivided p k n hn a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    ∃ hinc : V.comap (idealProductQuotientProjection A P H) ≤ Q,
      (∃ r s : ℕ, ∃ eH : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
        (V.comap (idealProductQuotientProjection A P H)).comap eH.toLinearMap =
          LinearMap.range (idealNormalInclusion A H (Fin r) (Fin s))) ∧
      Submodule.span A (Set.range (D.comp (Submodule.inclusion hinc))) = ⊤ ∧
      ∀ (a : H) (v : P) (q : V.comap (idealProductQuotientProjection A P H)),
        (q:P) = (a:A) • v → (D.comp (Submodule.inclusion hinc)) q =
          (wittCoordinateQuotientFrameData p k (n+1)).divided a • F v := by
  have hp := wittCoordinateAuxiliaryNormal_exists_coordinatePresentation p k n P L T Q d hQ
  rcases hp with ⟨r,s,e,hc⟩
  have hIP := normalCoordinate_idealModuleProduct_le A P I (Fin r) (Fin s) Q e hc
  have hlocal := wittCoordinateQuotient_local p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
  letI : IsLocalRing A := hlocal.2
  exact originalHodgeSubmodule_restriction A P H I (show H ≤ I from le_sup_left)
    (le_trans le_sup_left (wittCoordinateQuotientFrameData p k (n+1)).jacobson)
    (Fin r) (Fin s) e Q hIP V W hVW hV σ
    (wittCoordinateQuotientFrameData p k (n+1)).divided
    (wittCoordinateAuxiliaryDivided p k n hn)
    (wittCoordinatePrincipalAuxiliary_divided_restriction p k n hn)
    (principalIdealGenerator A (Ideal.Quotient.mk (J^(n+1)) E))
    (regularPrincipalDividedFrobenius_generator A (Ideal.Quotient.mk (J^(n+1)) E)
      (wittCoordinateQuotient_relation_regular p k (n+1)) σ) D F hact hD
end VasiuICM
