import RequestProject.Reuse.WittCoordinateAuxiliaryNormalKernel
import RequestProject.Reuse.FrameDividedMorphismUniqueness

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

theorem wittCoordinateAuxiliaryNormal_morphism_unique
    (D : Q →ₛₗ[σ] P) (D2 : Q2 →ₛₗ[σ] P2) (F2 : P2 →ₛₗ[σ] P2)
    (hD : Submodule.span A (Set.range D) = ⊤)
    (hact2 : ∀ (a : ↥I) (v : P2), D2 (idealNormalSubmoduleScalarElement A I l2 t2 a v) = F1 a • F2 v)
    (f g : P →ₗ[A] P2) (fq gq : Q →ₗ[A] Q2)
    (hf : ∀ q : Q, (fq q : P2) = f (q : P))
    (hg : ∀ q : Q, (gq q : P2) = g (q : P))
    (hfc : ∀ q : Q, f (D q) = D2 (fq q))
    (hgc : ∀ q : Q, g (D q) = D2 (gq q))
    (hred : ∀ v : P, f v - g v ∈ idealModuleProduct A P2 K) : f = g :=
  frameDividedMorphism_unique A σ P P2 Q Q2 D D2 hD K
    (wittCoordinateAuxiliaryNormal_divided_kernel p k n hn l2 t2 D2 F2 hact2)
    f g fq gq hf hg hfc hgc hred

end VasiuICM
