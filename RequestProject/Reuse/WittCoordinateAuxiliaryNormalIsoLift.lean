import RequestProject.Reuse.WittCoordinateAuxiliaryNormalMorphismLift
import RequestProject.Reuse.WittCoordinateAuxiliaryMorphismReduction
import RequestProject.Reuse.WittCoordinateAuxiliaryNormalCompositeIdentity
import RequestProject.Reuse.NormalMorphismSubmoduleInverse
import RequestProject.Reuse.NormalMorphismInverseCompatibility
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

theorem wittCoordinateAuxiliaryNormal_iso_exists_lift
    (U : P ≃ₗ[A] P) (U2 : P2 ≃ₗ[A] P2)
    (g : PB ≃ₗ[B] P2B) (gq : QB ≃ₗ[B] Q2B)
    (hg : ∀ q : QB, (gq q : P2B) = g (q : PB))
    (hgD : ∀ q : QB, g ((idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l t (finiteCoordinateAutomorphismReduction A B r l t U)) q) = (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2)) (gq q))
    (hgF : ∀ v : PB, g ((idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l t (finiteCoordinateAutomorphismReduction A B r l t U)) v) = (idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2)) (g v)) :
    ∃ (f : P ≃ₗ[A] P2) (fq : Q ≃ₗ[A] Q2),
      (∀ q : Q, (fq q : P2) = f (q : P)) ∧
      (∀ q : Q, f ((idealNormalSubmoduleDivided A I σ F1 l t U) q) =
        (idealNormalSubmoduleDivided A I σ F1 l2 t2 U2) (fq q)) ∧
      (∀ v : P, f ((idealNormalFrobenius A σ θ l t U) v) =
        (idealNormalFrobenius A σ θ l2 t2 U2) (f v)) ∧
      ∀ v : P, finiteCoordinateReduction A B r l2 t2 (f v) = g (finiteCoordinateReduction A B r l t v) := by
  let D := idealNormalSubmoduleDivided A I σ F1 l t U
  let D2 := idealNormalSubmoduleDivided A I σ F1 l2 t2 U2
  let F := idealNormalFrobenius A σ θ l t U
  let F2 := idealNormalFrobenius A σ θ l2 t2 U2
  have hinv := normalMorphism_inverse_compatibility τ QB Q2B
    (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l t (finiteCoordinateAutomorphismReduction A B r l t U))
    (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2))
    (idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l t (finiteCoordinateAutomorphismReduction A B r l t U))
    (idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l2 t2 (finiteCoordinateAutomorphismReduction A B r l2 t2 U2))
    g gq hg hgD hgF
  have hex := wittCoordinateAuxiliaryNormal_morphism_exists_lift p k n hn l t l2 t2 U U2 g.toLinearMap gq.toLinearMap hg hgD hgF
  rcases hex with ⟨f, fq, hf, hfD, hfF, hredf⟩
  have hex' := wittCoordinateAuxiliaryNormal_morphism_exists_lift p k n hn l2 t2 l t U2 U g.symm.toLinearMap gq.symm.toLinearMap hinv.1 hinv.2.1 hinv.2.2
  rcases hex' with ⟨h, hq, hh, hhD, hhF, hredh⟩
  have hl : h.comp f = LinearMap.id :=
    wittCoordinateAuxiliaryNormal_composite_eq_id p k n hn l t l2 t2 U U2 f h fq hq hf hh hfD hhD
      (fun v => (hredh (f v)).trans ((congrArg g.symm (hredf v)).trans (g.symm_apply_apply _)))
  have hr : f.comp h = LinearMap.id :=
    wittCoordinateAuxiliaryNormal_composite_eq_id p k n hn l2 t2 l t U2 U h f hq fq hh hf hhD hfD
      (fun v => (hredf (h v)).trans ((congrArg g (hredh v)).trans (g.apply_symm_apply _)))
  have hql := normalMorphism_submodule_comp_eq_id A P P2 Q Q2 f h fq hq hf hh hl
  have hqr := normalMorphism_submodule_comp_eq_id A P2 P Q2 Q h f hq fq hh hf hr
  let e : P ≃ₗ[A] P2 := LinearEquiv.ofLinear f h hr hl
  let eq : Q ≃ₗ[A] Q2 := LinearEquiv.ofLinear fq hq hqr hql
  exact ⟨e, eq, hf, (fun q => LinearMap.congr_fun hfD q), (fun v => LinearMap.congr_fun hfF v), hredf⟩

end VasiuICM
