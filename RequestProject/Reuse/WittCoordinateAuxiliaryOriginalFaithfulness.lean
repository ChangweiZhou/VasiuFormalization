import RequestProject.Reuse.WittCoordinateAuxiliaryMorphismReduction
import RequestProject.Reuse.NormalCoordinateMorphismSquares
import RequestProject.Reuse.NormalOriginalSourceReduction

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

variable (M N : Type*) [AddCommGroup M] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) M] [AddCommGroup N] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) N]

theorem wittCoordinateAuxiliaryOriginal_morphism_unique_of_reduction
    (QM : Submodule A M) (QN : Submodule A N)
    (e : P ≃ₗ[A] M) (e2 : P2 ≃ₗ[A] N)
    (hc : QM.comap e.toLinearMap = Q) (hc2 : QN.comap e2.toLinearMap = Q2)
    (D : QM →ₛₗ[σ] M) (D2 : QN →ₛₗ[σ] N) (F2 : N →ₛₗ[σ] N)
    (hD : Submodule.span A (Set.range D) = ⊤)
    (hact2 : ∀ (a : ↥I) (v : N) (q : QN), (q:N) = (a:A) • v → D2 q = F1 a • F2 v)
    (f g : M →ₗ[A] N) (fq gq : QM →ₗ[A] QN)
    (hf : ∀ q : QM, (fq q : N) = f q) (hg : ∀ q : QM, (gq q : N) = g q)
    (hfD : ∀ q, f (D q) = D2 (fq q)) (hgD : ∀ q, g (D q) = D2 (gq q))
    (hred : ∀ v, normalOriginalSourceReduction A B r l2 t2 N e2 (f v) =
      normalOriginalSourceReduction A B r l2 t2 N e2 (g v)) : f = g := by
  let DC := normalCoordinateDivided A M I l t QM e hc σ D
  let DC2 := normalCoordinateDivided A N I l2 t2 QN e2 hc2 σ D2
  let FC2 := normalCoordinateFrobenius A N l2 t2 e2 σ F2
  let fc := normalCoordinateMorphism A M N l t l2 t2 e e2 f
  let gc := normalCoordinateMorphism A M N l t l2 t2 e e2 g
  let fqc := normalCoordinateQMorphism A M N I l t l2 t2 QM QN e e2 hc hc2 fq
  let gqc := normalCoordinateQMorphism A M N I l t l2 t2 QM QN e e2 hc hc2 gq
  have hh : fc = gc := wittCoordinateAuxiliaryNormal_morphism_unique_of_reduction p k n hn l t l2 t2 DC DC2 FC2
    (normalCoordinateDivided_span A M I l t QM e hc σ D hD)
    (normalCoordinateOperators_ideal_action A N I l2 t2 QN e2 hc2 σ F1 D2 F2 hact2)
    fc gc fqc gqc
    (normalCoordinateQMorphism_coe A M N I l t l2 t2 QM QN e e2 hc hc2 f fq hf)
    (normalCoordinateQMorphism_coe A M N I l t l2 t2 QM QN e e2 hc hc2 g gq hg)
    (normalCoordinateMorphism_divided_square A M N I l t l2 t2 QM QN e e2 hc hc2 σ DC DC2 D D2
      (normalCoordinateDivided_readback A M I l t QM e hc σ D)
      (normalCoordinateDivided_readback A N I l2 t2 QN e2 hc2 σ D2) f fq hfD)
    (normalCoordinateMorphism_divided_square A M N I l t l2 t2 QM QN e e2 hc hc2 σ DC DC2 D D2
      (normalCoordinateDivided_readback A M I l t QM e hc σ D)
      (normalCoordinateDivided_readback A N I l2 t2 QN e2 hc2 σ D2) g gq hgD)
    (fun v => hred (e v))
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := e.surjective v
  exact (normalCoordinateMorphism_readback A M N l t l2 t2 e e2 f w).symm.trans
    ((congrArg e2 (LinearMap.congr_fun hh w)).trans
      (normalCoordinateMorphism_readback A M N l t l2 t2 e e2 g w))

end VasiuICM
