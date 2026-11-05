import RequestProject.Reuse.NilpotentSplitTestAlgebra
import RequestProject.Reuse.WittCharPRestrictedSplitReduction

noncomputable section
namespace VasiuICM
universe uA uN uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (N : Type uN) [NonUnitalCommRing N] [Module A N]
  [IsScalarTower A N N] [SMulCommClass A N N]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n m : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (hm : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))^m = ⊥)

local instance unitizationCharP : CharP (Unitization A N) p :=
  VasiuNilpotentSplitTest.characteristic A N p

local notation "B" => Unitization A N
local notation "ε" => VasiuNilpotentSplitTest.augmentation A N
local notation "σ" => VasiuNilpotentSplitTest.sectionMap A N
local notation "ρB" => VasiuNilpotentSplitTest.residue A N ρ
local notation "hB" => VasiuNilpotentSplitTest.residue_surjective A N ρ hρ
local notation "hbound" => VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A N ρ n m hn hm
local notation "WA" => wittCharPRestrictedSubring p A k ρ hρ n hn
local notation "WB" => wittCharPRestrictedSubring p B k ρB hB (n*m) hbound

/-- The residue field is unchanged by the genuine nilpotent split extension. -/
theorem unitization_section_residue : (ρB).comp σ = (RingHom.id k).comp ρ := by
  ext a
  rfl

theorem unitization_augmentation_residue : ρ.comp ε = (RingHom.id k).comp ρB := by
  ext b
  rfl

local notation "hf" => unitization_section_residue A k N ρ
local notation "hg" => unitization_augmentation_residue A k N ρ

/-- Actual restricted Witt section into the genuine unitization test ring. -/
def wittCharPUnitizationSection : WA →+* WB :=
  wittCharPRestrictedMap p A k B k ρ hρ ρB hB n (n*m) hn hbound σ (RingHom.id k) hf

/-- Actual restricted Witt reduction from the genuine unitization test ring. -/
def wittCharPUnitizationReduction : WB →+* WA :=
  wittCharPRestrictedMap p B k A k ρB hB ρ hρ (n*m) n hbound hn ε (RingHom.id k) hg

local notation "F" => wittCharPUnitizationSection p A k N ρ hρ n m hn hm
local notation "G" => wittCharPUnitizationReduction p A k N ρ hρ n m hn hm

/-- The actual restricted Witt reduction retracts its canonical section. -/
theorem wittCharPUnitization_retraction : (G).comp F = RingHom.id WA :=
  wittCharPRestrictedMap_retraction p A k B k ρ hρ ρB hB n (n*m) hn hbound
    σ (RingHom.id k) hf ε (RingHom.id k) hg
    (VasiuNilpotentSplitTest.augmentation_section_comp A N)

local notation "J" => wittRestrictedIdeal p B (RingHom.ker ε)

/-- Concrete relative Witt kernel with its native coefficient action. -/
def wittCharPUnitizationRelativeKernelEquiv :
    letI := Module.compHom (RingHom.ker G) F;
    letI := Module.compHom J (((WB).subtype).comp F);
    RingHom.ker G ≃ₗ[WA] J :=
  wittCharPRestrictedSplitRelativeKernelEquiv p A k B k ρ hρ ρB hB n (n*m) hn hbound
    σ (RingHom.id k) hf ε (RingHom.id k) hg

open TensorProduct
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]

/-- Relative Witt tensors inject for the actual unitization, without flatness. -/
def wittCharPUnitizationRelativeTensorInclusion :
    letI := Module.compHom WB F;
    letI := Module.compHom J (((WB).subtype).comp F);
    J ⊗[WA] P →ₗ[WA] WB ⊗[WA] P :=
  wittCharPRestrictedRelativeTensorInclusion p A k B k ρ hρ ρB hB n (n*m) hn hbound
    σ (RingHom.id k) hf ε (RingHom.id k) hg
    (VasiuNilpotentSplitTest.augmentation_section_comp A N) P

theorem wittCharPUnitizationRelativeTensorInclusion_injective :
    letI := Module.compHom WB F;
    letI := Module.compHom J (((WB).subtype).comp F);
    Function.Injective (wittCharPUnitizationRelativeTensorInclusion p A k N ρ hρ n m hn hm P) :=
  wittCharPRestrictedRelativeTensorInclusion_injective p A k B k ρ hρ ρB hB n (n*m) hn hbound
    σ (RingHom.id k) hf ε (RingHom.id k) hg
    (VasiuNilpotentSplitTest.augmentation_section_comp A N) P

end VasiuICM
