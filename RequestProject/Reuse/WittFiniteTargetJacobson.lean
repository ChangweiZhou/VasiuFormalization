import RequestProject.Reuse.WittFiniteTargetReductionReadbacks
import RequestProject.Reuse.WittRestrictedJacobson
import RequestProject.Reuse.SurjectiveRingHomJacobson

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteJacobsonLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "A" => Q ⧸ m^n
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn

theorem wittFiniteTarget_kernel_prime_le_jacobson :
    RingHom.ker (wittFiniteTargetConstantCoeff p k n hn) ⊔ Ideal.span {(p:B)} ≤ Ring.jacobson B := by
  apply sup_le
  · intro x hx
    have hx0 : ((x : WittVector p A)).coeff 0 = 0 := hx
    obtain ⟨u,hu,hu0,he⟩ := wittFiniteTarget_zeroConstant_lift p k n hn x x.property hx0
    let v : wittFinTwoRestrictedSubring p k := ⟨u,hu⟩
    have hv : v ∈ RingHom.ker (wittRestrictedConstantCoeff p k) := hu0
    have hj := wittRestricted_kernel_prime_le_jacobson p k (Ideal.mem_sup_left hv)
    have hm := surjectiveRingHom_map_mem_jacobson _ _ (wittFullToFiniteRestrictedMap p k n hn)
      (wittFullToFiniteRestrictedMap_surjective p k n hn) v hj
    have hev : wittFullToFiniteRestrictedMap p k n hn v = x := Subtype.ext he
    rwa [hev] at hm
  · apply Ideal.span_le.mpr
    intro x hx
    have he : x=(p:B) := Set.mem_singleton_iff.mp hx
    subst x
    have hj : (p : wittFinTwoRestrictedSubring p k) ∈ Ring.jacobson (wittFinTwoRestrictedSubring p k) :=
      wittRestricted_kernel_prime_le_jacobson p k (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    have hm := surjectiveRingHom_map_mem_jacobson _ _ (wittFullToFiniteRestrictedMap p k n hn)
      (wittFullToFiniteRestrictedMap_surjective p k n hn) (p : wittFinTwoRestrictedSubring p k) hj
    simpa only [map_natCast] using! hm
end VasiuICM
