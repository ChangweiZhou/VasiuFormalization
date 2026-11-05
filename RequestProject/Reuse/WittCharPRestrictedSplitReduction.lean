import RequestProject.Reuse.WittCharPRestrictedRelativeKernelLinear
import RequestProject.Reuse.SplitRingReductionLinear
import RequestProject.Reuse.SplitRingReductionTensorKernel
noncomputable section
namespace VasiuICM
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
/-- A split test-ring map gives a split actual restricted Witt map. -/
theorem wittCharPRestrictedMap_retraction :
    (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) = RingHom.id (wittCharPRestrictedSubring p A k ρA hA N hN) := by
  apply RingHom.ext
  intro w
  apply Subtype.ext
  apply WittVector.ext
  intro j
  change g (f ((w : WittVector p A).coeff j)) = (w : WittVector p A).coeff j
  exact DFunLike.congr_fun hgf _

/-- The actual split reduction kernel has its native coefficient-linear relative Witt comparison. -/
def wittCharPRestrictedSplitRelativeKernelEquiv :
    letI := Module.compHom (RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs)) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
    letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker g)) (((wittCharPRestrictedSubring p B l ρB hB M hM).subtype).comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
    RingHom.ker (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs) ≃ₗ[(wittCharPRestrictedSubring p A k ρA hA N hN)] wittRestrictedIdeal p B (RingHom.ker g) :=
  wittCharPRestrictedRelativeKernelLinearEquiv p B l A k ρB hB ρA hA M N hM hN g s hgs (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)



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
/-- The actual finite-support relative ideal tensor maps into the actual restricted Witt tensor. -/
def wittCharPRestrictedRelativeTensorInclusion :
    letI := Module.compHom WB F;
    letI := Module.compHom J (((WB).subtype).comp F);
    J ⊗[WA] P →ₗ[WA] WB ⊗[WA] P := by
  letI := Module.compHom WB F
  letI := Module.compHom (RingHom.ker G) F
  letI := Module.compHom J (((WB).subtype).comp F)
  exact (splitRingReductionTensorKernelInclusion WA WB F G H P).comp
    ((E).symm.toLinearMap.rTensor P)

include hgf in
/-- Split actual test rings give an injective relative tensor inclusion without flatness. -/
theorem wittCharPRestrictedRelativeTensorInclusion_injective :
    letI := Module.compHom WB F;
    letI := Module.compHom J (((WB).subtype).comp F);
    Function.Injective (wittCharPRestrictedRelativeTensorInclusion p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf P) := by
  letI := Module.compHom WB F
  letI := Module.compHom (RingHom.ker G) F
  letI := Module.compHom J (((WB).subtype).comp F)
  exact (splitRingReductionTensorKernelInclusion_injective WA WB F G H P).comp
    ((E).symm.rTensor P).injective

/-- The actual relative ideal tensor is precisely the kernel of reduction to the original module. -/
theorem wittCharPRestrictedRelativeTensorInclusion_range :
    letI := Module.compHom WB F;
    letI := Module.compHom J (((WB).subtype).comp F);
    LinearMap.range (wittCharPRestrictedRelativeTensorInclusion p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf P) =
      LinearMap.ker (splitRingReductionTensorToModule WA WB F G H P) := by
  letI := Module.compHom WB F
  letI := Module.compHom (RingHom.ker G) F
  letI := Module.compHom J (((WB).subtype).comp F)
  rw [← splitRingReductionTensorKernelInclusion_range_toModule WA WB F G H P]
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨((E).symm.rTensor P) x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨((E).symm.rTensor P).symm x, ?_⟩
    change (splitRingReductionTensorKernelInclusion WA WB F G H P)
      (((E).symm.rTensor P) (((E).symm.rTensor P).symm x)) = _
    rw [LinearEquiv.apply_symm_apply]

/-- Literal relative Witt vectors, with their derived subring membership, map as pure tensors. -/
theorem wittCharPRestrictedRelativeTensorInclusion_tmul (j : J) (x : P) :
    letI := Module.compHom WB F;
    letI := Module.compHom J (((WB).subtype).comp F);
    wittCharPRestrictedRelativeTensorInclusion p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf P (j ⊗ₜ[WA] x) =
      (⟨(j : WittVector p B), wittCharPRestrictedRelative_mem p B l A k ρB hB ρA M hM g s hgs j j.property⟩ : WB) ⊗ₜ[WA] x := rfl
end VasiuICM
