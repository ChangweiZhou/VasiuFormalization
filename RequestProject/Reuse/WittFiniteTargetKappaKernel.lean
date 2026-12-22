import RequestProject.Reuse.WittFiniteTargetKappaGenerators
import RequestProject.Reuse.WittTeichmullerSpanPowerKernel
import RequestProject.Reuse.IdealPowerQuotientImageNilpotent

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteKappaKernelLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
local notation "π" => Ideal.Quotient.mk (Ideal.span {E})
variable (n : ℕ) (hn : 1≤n)
local notation "Bn" => wittFiniteTargetRestrictedSubring p k n hn
local notation "Rn" => Q ⧸ m^n
-- Mathlib v4.31: state the map through `Ideal.Quotient.commRing`, the structure that
-- `WittVector.map` expects.
local notation "q" => (Ideal.Quotient.mk (m^n) : @RingHom Q Rn _
  (@Semiring.toNonAssocSemiring _ (@CommSemiring.toSemiring _
    (@CommRing.toCommSemiring _ (Ideal.Quotient.commRing (m^n))))))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

theorem wittFiniteTargetKappaMap_coordinate_power_le_kernel :
    J^n ≤ RingHom.ker (wittFiniteTargetKappaMap p k n hn) := by
  let f : S →+* WittVector p Rn := (wittFiniteTargetRestrictedSubring p k n hn).subtype.comp (wittFiniteTargetKappaMap p k n hn)
  let g : S →+* Rn := (q).comp π
  have hf : ∀ x ∈ Set.range (MvPowerSeries.X : Fin 2 → S),
      f x = WittVector.teichmuller p (g x) := by
    rintro x ⟨i,rfl⟩
    simpa only [f, g, RingHom.comp_apply, Subring.coe_subtype] using! wittFiniteTargetKappaMap_X p k n hn i
  have hg : ∀ x ∈ Set.range (MvPowerSeries.X : Fin 2 → S),
      g x ∈ Ideal.map q m := by
    rintro x ⟨i,rfl⟩
    simpa only [g, RingHom.comp_apply] using! Ideal.mem_map_of_mem q (wittFiniteTargetKappa_variable_mem_maximal p k i)
  have hd := wittTeichmuller_spanPower_le_kernel p S Rn f g
    (Set.range (MvPowerSeries.X : Fin 2 → S)) (Ideal.map q m) hf hg n
    (idealPowerQuotient_image_pow_zero Q m n)
  intro a ha
  have hz := hd ha
  apply Subtype.ext
  exact hz
end VasiuICM
