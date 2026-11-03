import RequestProject.Reuse.WittCoordinateAuxiliaryMorphismReduction
import RequestProject.Reuse.NormalMorphismComposition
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

theorem wittCoordinateAuxiliaryNormal_composite_eq_id
    (U : P ≃ₗ[A] P) (U2 : P2 ≃ₗ[A] P2)
    (f : P →ₗ[A] P2) (h : P2 →ₗ[A] P)
    (fq : Q →ₗ[A] Q2) (hq : Q2 →ₗ[A] Q)
    (hf : ∀ q : Q, (fq q : P2) = f (q : P))
    (hh : ∀ q : Q2, (hq q : P) = h (q : P2))
    (hfD : f.comp (idealNormalSubmoduleDivided A I σ F1 l t U) = (idealNormalSubmoduleDivided A I σ F1 l2 t2 U2).comp fq)
    (hhD : h.comp (idealNormalSubmoduleDivided A I σ F1 l2 t2 U2) = (idealNormalSubmoduleDivided A I σ F1 l t U).comp hq)
    (hred : ∀ v : P, finiteCoordinateReduction A B r l t (h (f v)) = finiteCoordinateReduction A B r l t v) :
    h.comp f = LinearMap.id := by
  exact wittCoordinateAuxiliaryNormal_morphism_unique_of_reduction p k n hn l t l t
    (idealNormalSubmoduleDivided A I σ F1 l t U)
    (idealNormalSubmoduleDivided A I σ F1 l t U)
    (idealNormalFrobenius A σ θ l t U)
    (wittCoordinateAuxiliaryNormal_submodule_span p k n hn l t U)
    (wittCoordinateAuxiliaryNormal_ideal_action p k n hn l t U)
    (h.comp f) LinearMap.id (hq.comp fq) LinearMap.id
    (normalMorphism_comp_coe A P P2 P Q Q2 Q f h fq hq hf hh)
    (fun q => rfl)
    (fun q => LinearMap.congr_fun (normalMorphism_comp_divided A σ P P2 P Q Q2 Q
      (idealNormalSubmoduleDivided A I σ F1 l t U)
      (idealNormalSubmoduleDivided A I σ F1 l2 t2 U2)
      (idealNormalSubmoduleDivided A I σ F1 l t U) f h fq hq hfD hhD) q)
    (fun q => rfl) hred

end VasiuICM
