import RequestProject.Reuse.WittCharPUnitizationTest

set_option pp.universes true
noncomputable section
namespace WittCharPUnitizationOriginalConsumer
open VasiuICM
universe uA uN uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (N : Type uN) [NonUnitalCommRing N] [Module A N]
  [IsScalarTower A N N] [SMulCommClass A N N]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n m : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (hm : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N))^m = ⊥)

/-- Consume the exported local-instance declaration as well as the eight public declarations. -/
local instance consume_unitizationCharP : CharP (Unitization A N) p :=
  VasiuICM.unitizationCharP p A N

local notation "B" => Unitization A N
local notation "ε" => VasiuNilpotentSplitTest.augmentation A N
local notation "σ" => VasiuNilpotentSplitTest.sectionMap A N
local notation "ρB" => VasiuNilpotentSplitTest.residue A N ρ
local notation "hB" => VasiuNilpotentSplitTest.residue_surjective A N ρ hρ
local notation "hbound" => VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A N ρ n m hn hm
local notation "WA" => wittCharPRestrictedSubring p A k ρ hρ n hn
local notation "WB" => wittCharPRestrictedSubring p B k ρB hB (n*m) hbound

theorem consume_unitization_section_residue :
    (ρB).comp σ = (RingHom.id k).comp ρ :=
  VasiuICM.unitization_section_residue A k N ρ

theorem consume_unitization_augmentation_residue :
    ρ.comp ε = (RingHom.id k).comp ρB :=
  VasiuICM.unitization_augmentation_residue A k N ρ

local notation "hf" => VasiuICM.unitization_section_residue A k N ρ
local notation "hg" => VasiuICM.unitization_augmentation_residue A k N ρ

def consume_wittCharPUnitizationSection : WA →+* WB :=
  VasiuICM.wittCharPUnitizationSection p A k N ρ hρ n m hn hm

def consume_wittCharPUnitizationReduction : WB →+* WA :=
  VasiuICM.wittCharPUnitizationReduction p A k N ρ hρ n m hn hm

local notation "F" => VasiuICM.wittCharPUnitizationSection p A k N ρ hρ n m hn hm
local notation "G" => VasiuICM.wittCharPUnitizationReduction p A k N ρ hρ n m hn hm

theorem consume_wittCharPUnitization_retraction : (G).comp F = RingHom.id WA :=
  VasiuICM.wittCharPUnitization_retraction p A k N ρ hρ n m hn hm

local notation "J" => wittRestrictedIdeal p B (RingHom.ker ε)

def consume_wittCharPUnitizationRelativeKernelEquiv :
    letI := Module.compHom (RingHom.ker G) F;
    letI := Module.compHom J (((WB).subtype).comp F);
    RingHom.ker G ≃ₗ[WA] J :=
  VasiuICM.wittCharPUnitizationRelativeKernelEquiv p A k N ρ hρ n m hn hm

open TensorProduct
variable (P : Type uP) [AddCommGroup P]
  [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]

def consume_wittCharPUnitizationRelativeTensorInclusion :
    letI := Module.compHom WB F;
    letI := Module.compHom J (((WB).subtype).comp F);
    J ⊗[WA] P →ₗ[WA] WB ⊗[WA] P :=
  VasiuICM.wittCharPUnitizationRelativeTensorInclusion p A k N ρ hρ n m hn hm P

theorem consume_wittCharPUnitizationRelativeTensorInclusion_injective :
    letI := Module.compHom WB F;
    letI := Module.compHom J (((WB).subtype).comp F);
    Function.Injective
      (VasiuICM.wittCharPUnitizationRelativeTensorInclusion p A k N ρ hρ n m hn hm P) :=
  VasiuICM.wittCharPUnitizationRelativeTensorInclusion_injective p A k N ρ hρ n m hn hm P

end WittCharPUnitizationOriginalConsumer
