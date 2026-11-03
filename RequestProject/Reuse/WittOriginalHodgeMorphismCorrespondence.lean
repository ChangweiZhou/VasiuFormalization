import RequestProject.Reuse.OriginalHodgeMorphismStatement
import RequestProject.Reuse.WittAuxiliaryOriginalHodgeRestriction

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
variable (P' L' T' : Type*) [AddCommGroup P'] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P']
  [AddCommGroup L'] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) L'] [AddCommGroup T'] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) T']
  [Module.Finite (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P'] [Module.Projective (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P']

variable (hn : 1 ≤ n)
local notation "σ" => wittCoordinateQuotientFrobenius p k (n+1)
local notation "θ" => σ (Ideal.Quotient.mk (J^(n+1)) E)

local notation "I" => H ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)

include hn in
theorem wittOriginalHodgeMorphism_correspondence
    (Q : Submodule A P) (d : (L × T) ≃ₗ[A] P)
    (hQ : Q = ((⊤ : Submodule A L).prod (I • (⊤ : Submodule A T))).map d.toLinearMap)
    (Q' : Submodule A P') (d' : (L' × T') ≃ₗ[A] P')
    (hQ' : Q' = ((⊤ : Submodule A L').prod (I • (⊤ : Submodule A T'))).map d'.toLinearMap)
    : OriginalHodgeMorphismStatement A P P' H I (show H ≤ I from le_sup_left) Q Q' σ
        (wittCoordinateAuxiliaryDivided p k n hn) := by
  have hp := wittCoordinateAuxiliaryNormal_exists_coordinatePresentation p k n P L T Q d hQ
  rcases hp with ⟨r,s,e,hc⟩
  have hp' := wittCoordinateAuxiliaryNormal_exists_coordinatePresentation p k n P' L' T' Q' d' hQ'
  rcases hp' with ⟨r',s',e',hc'⟩
  exact originalHodgeMorphismStatement_of_normalCoordinates A P P' H I
    (show H ≤ I from le_sup_left) Q Q' σ (wittCoordinateAuxiliaryDivided p k n hn)
    (Fin r) (Fin s) e hc (Fin r') (Fin s') e' hc'
end VasiuICM
