import RequestProject.Reuse.WittCoordinateAuxiliaryNormalKernel
import RequestProject.Reuse.FiniteCoordinateReductionKernel
import RequestProject.Reuse.WittCoordinateQuotientStep
import RequestProject.Reuse.WittCoordinateAuxiliaryMorphismUniqueness

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ) (hn : 1 ≤ n) (l t : Type*)
local notation "A" => S ⧸ J^(n+1)
local notation "I" => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)
local notation "P" => ((l → A) × (t → A))
local notation "F1" => wittCoordinateAuxiliaryDivided p k n hn
local notation "σ" => wittCoordinateQuotientFrobenius p k (n+1)
local notation "θ" => σ (Ideal.Quotient.mk (J^(n+1)) E)

local notation "K" => Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)

variable (l2 t2 : Type*)
local notation "P2" => ((l2 → A) × (t2 → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
local notation "Q2" => LinearMap.range (idealNormalInclusion A I l2 t2)

theorem wittCoordinateAuxiliaryNormal_morphism_unique_of_reduction [Fintype l2] [Fintype t2]
    (D : Q →ₛₗ[σ] P) (D2 : Q2 →ₛₗ[σ] P2) (F2 : P2 →ₛₗ[σ] P2)
    (hD : Submodule.span A (Set.range D) = ⊤)
    (hact2 : ∀ (a : ↥I) (v : P2), D2 (idealNormalSubmoduleScalarElement A I l2 t2 a v) = F1 a • F2 v)
    (f g : P →ₗ[A] P2) (fq gq : Q →ₗ[A] Q2)
    (hf : ∀ q : Q, (fq q : P2) = f (q : P))
    (hg : ∀ q : Q, (gq q : P2) = g (q : P))
    (hfc : ∀ q : Q, f (D q) = D2 (fq q))
    (hgc : ∀ q : Q, g (D q) = D2 (gq q))
    (hred : ∀ v : P,
      finiteCoordinateReduction A (S ⧸ J^n) (wittCoordinateQuotientStep p k n) l2 t2 (f v) =
      finiteCoordinateReduction A (S ⧸ J^n) (wittCoordinateQuotientStep p k n) l2 t2 (g v)) : f = g := by
  apply wittCoordinateAuxiliaryNormal_morphism_unique p k n hn l t l2 t2 D D2 F2 hD hact2 f g fq gq hf hg hfc hgc
  intro v
  have hk := finiteCoordinateReduction_kernel A (S ⧸ J^n) (wittCoordinateQuotientStep p k n) l2 t2
  rw [wittCoordinateQuotientStep_kernel] at hk
  rw [← hk]
  change finiteCoordinateReduction A (S ⧸ J^n) (wittCoordinateQuotientStep p k n) l2 t2 (f v - g v) = 0
  rw [map_sub,hred,sub_self]

end VasiuICM
