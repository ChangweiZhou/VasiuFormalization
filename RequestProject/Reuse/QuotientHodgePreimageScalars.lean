import RequestProject.Reuse.QuotientHodgePreimageEnlargement

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (H : Ideal A) (l t : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))
local notation "RH" => finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t

theorem quotientHodgePreimage_ideal_product_le
    (V : Submodule (A ⧸ H) ((l → A ⧸ H) × (t → A ⧸ H))) :
    idealModuleProduct A P H ≤ V.comap RH := by
  have hk : LinearMap.ker RH = idealModuleProduct A P H :=
    idealNormalHodgeReduction_kernel A H l t
  rw [← hk]
  intro v hv
  change RH v ∈ V
  rw [show RH v = 0 from hv]
  exact V.zero_mem

theorem quotientHodgePreimage_scalar_mem
    (V : Submodule (A ⧸ H) ((l → A ⧸ H) × (t → A ⧸ H))) (a : H) (v : P) :
    (a:A) • v ∈ V.comap RH :=
  quotientHodgePreimage_ideal_product_le A H l t V
    (Submodule.smul_mem_smul a.property (show v ∈ (⊤ : Submodule A P) from trivial))
end VasiuICM
