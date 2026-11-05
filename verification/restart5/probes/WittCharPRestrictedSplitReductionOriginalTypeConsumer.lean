import RequestProject.Reuse.WittCharPRestrictedSplitReduction
noncomputable section
namespace WittCharPRestrictedSplitReductionOriginalConsumer
open VasiuICM
universe uA uK uB uL uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* l) (hB : Function.Surjective ρB)
  (N M : ℕ) (hN : (RingHom.ker ρA)^N = ⊥) (hM : (RingHom.ker ρB)^M = ⊥)
  (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)

variable (g : B →+* A) (s : l →+* k) (hgs : ρA.comp g = s.comp ρB)
  (hgf : g.comp f = RingHom.id A)

include hgf in
theorem consume_wittCharPRestrictedMap_retraction :
    (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) = RingHom.id (wittCharPRestrictedSubring p A k ρA hA N hN) := by
  exact VasiuICM.wittCharPRestrictedMap_retraction p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf

def consume_wittCharPRestrictedSplitRelativeKernelEquiv :
    letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs) ≃ₗ[(wittCharPRestrictedSubring p A k ρA hA N hN)] wittRestrictedIdeal p B (RingHom.ker g) := by
  exact VasiuICM.wittCharPRestrictedSplitRelativeKernelEquiv p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs

open TensorProduct
local notation "WA" => wittCharPRestrictedSubring p A k ρA hA N hN
local notation "WB" => wittCharPRestrictedSubring p B l ρB hB M hM
local notation "F" => wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft
local notation "G" => wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs
local notation "J" => wittRestrictedIdeal p B (RingHom.ker g)
local notation "E" => wittCharPRestrictedSplitRelativeKernelEquiv p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs
local notation "H" => wittCharPRestrictedMap_retraction p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]


include hgf in
def consume_wittCharPRestrictedRelativeTensorInclusion :
    letI := Module.compHom WB F;
    letI := Module.compHom J (((WB).subtype).comp F);
    J ⊗[WA] P →ₗ[WA] WB ⊗[WA] P := by
  exact VasiuICM.wittCharPRestrictedRelativeTensorInclusion p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf P

theorem consume_wittCharPRestrictedRelativeTensorInclusion_injective :
    letI := Module.compHom WB F;
    letI := Module.compHom J (((WB).subtype).comp F);
    Function.Injective (wittCharPRestrictedRelativeTensorInclusion p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf P) := by
  exact VasiuICM.wittCharPRestrictedRelativeTensorInclusion_injective p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf P

theorem consume_wittCharPRestrictedRelativeTensorInclusion_range :
    letI := Module.compHom WB F;
    letI := Module.compHom J (((WB).subtype).comp F);
    LinearMap.range (wittCharPRestrictedRelativeTensorInclusion p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf P) =
      LinearMap.ker (splitRingReductionTensorToModule WA WB F G H P) := by
  exact VasiuICM.wittCharPRestrictedRelativeTensorInclusion_range p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf P

theorem consume_wittCharPRestrictedRelativeTensorInclusion_tmul (j : J) (x : P) :
    letI := Module.compHom WB F;
    letI := Module.compHom J (((WB).subtype).comp F);
    wittCharPRestrictedRelativeTensorInclusion p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf P (j ⊗ₜ[WA] x) =
      (⟨(j : WittVector p B), wittCharPRestrictedRelative_mem p B l A k ρB hB ρA M hM g s hgs j j.property⟩ : WB) ⊗ₜ[WA] x := by
  exact VasiuICM.wittCharPRestrictedRelativeTensorInclusion_tmul p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf P j x

end WittCharPRestrictedSplitReductionOriginalConsumer
