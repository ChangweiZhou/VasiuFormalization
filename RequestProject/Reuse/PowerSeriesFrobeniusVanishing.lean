import RequestProject.Reuse.PowerSeriesFrobeniusTensorAction
import RequestProject.Reuse.PowerSeriesUniformOrderObstruction

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (d p : ℕ) (hp : 0 < p) (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
variable (M : Type*) [AddCommGroup M] [Module (MvPowerSeries (Fin d) k) M]
local notation "S" => MvPowerSeries (Fin d) k
local notation "N" => powerSeriesFrobeniusTensor d p k M

include hp in
/-- The strict characteristic-p order argument for the literal Frobenius base change.
A common nonzero annihilator and an h-annihilated cokernel force M to vanish.
No finite generation and no injectivity of φ are assumed. -/
theorem powerSeriesFrobenius_order_vanishing
    (a h : S) (ha : a ≠ 0) (hkill : ∀ c : M, a • c = 0)
    (he : h.order < ((p - 1 : ℕ) : ℕ∞)) :
    letI := powerSeriesFrobeniusTensorAddCommGroup d p k M
    letI := powerSeriesFrobeniusTensorTargetModule d p k M
    ∀ φ : M →ₗ[S] N,
      (∀ z : N, @SMul.smul S N (powerSeriesFrobeniusTensorTargetModule d p k M).toSMul
        h z ∈ LinearMap.range φ) → Subsingleton M := by
  letI := powerSeriesFrobeniusTensorAddCommGroup d p k M
  letI := powerSeriesFrobeniusTensorTargetModule d p k M
  intro φ himage
  by_contra hn
  letI : Nontrivial M := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨u, hu, hbound, c, hc⟩ := powerSeries_uniformAnnihilator_witness d k M a ha hkill
  apply powerSeries_uniformOrder_image_obstruction d k M N
    p u hu h he hbound φ himage (powerSeriesFrobeniusTmul d p k M 1 c)
  intro g hg
  letI := powerSeries_expChar d p k
  have hcyclic := powerSeriesFrobeniusTensor_annihilator d p k M hp c
  have hgker : g ∈ LinearMap.ker
      (LinearMap.toSpanSingleton S N (powerSeriesFrobeniusTmul d p k M 1 c)) := hg
  have hgmap : g ∈ Ideal.map (frobenius S p)
      (LinearMap.ker (LinearMap.toSpanSingleton S M c)) := by
    rw [hcyclic]
    exact hgker
  exact powerSeries_frobenius_map_order d k p _ (u : ℕ∞)
    (fun f hf => hc f hf) g hgmap
end VasiuICM
#print axioms VasiuICM.powerSeriesFrobenius_order_vanishing
