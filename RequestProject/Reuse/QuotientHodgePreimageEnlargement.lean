import RequestProject.Reuse.IdealNormalHodgeFactor
import RequestProject.Reuse.FrameKernelSubmoduleCertificate

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (H I : Ideal A) (hHI : H ≤ I)
    (l t : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))
local notation "RH" => finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t
local notation "RI" => finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t
local notation "φ" => finiteCoordinateReduction (A ⧸ H) (A ⧸ I) (Ideal.Quotient.factor hHI) l t

theorem quotientHodgePreimage_enlargement
    (V : Submodule (A ⧸ H) ((l → A ⧸ H) × (t → A ⧸ H)))
    (VI : Submodule (A ⧸ I) ((l → A ⧸ I) × (t → A ⧸ I)))
    (hV : Set.image φ (V : Set _) = (VI : Set _)) :
    V.comap RH ⊔ idealModuleProduct A P I = VI.comap RI := by
  have hcomp : ∀ x : P, φ (RH x) = RI x := by
    intro x
    apply Prod.ext <;> funext j <;> rfl
  have hk : LinearMap.ker RI = idealModuleProduct A P I :=
    idealNormalHodgeReduction_kernel A I l t
  rw [← hk]
  apply le_antisymm
  · apply sup_le
    · intro x hx
      change RI x ∈ VI
      rw [← hcomp]
      change φ (RH x) ∈ (VI : Set _)
      rw [← hV]
      exact ⟨RH x,hx,rfl⟩
    · intro x hx
      change RI x ∈ VI
      rw [show RI x = 0 from hx]
      exact VI.zero_mem
  · intro x hx
    have hx' : RI x ∈ Set.image φ (V : Set _) := hV.symm ▸ hx
    obtain ⟨v,hv,hvx⟩ := hx'
    obtain ⟨y,hy⟩ := finiteCoordinateReduction_surjective A (A ⧸ H)
      (Ideal.Quotient.mk H) Ideal.Quotient.mk_surjective l t v
    have hyV : y ∈ V.comap RH := by change RH y ∈ V; rw [hy]; exact hv
    have hxy : x-y ∈ LinearMap.ker RI := by
      change RI (x-y) = 0
      rw [map_sub,← hcomp y,hy,hvx,sub_self]
    exact Submodule.mem_sup.mpr ⟨y,hyV,x-y,hxy,by rw [add_comm,sub_add_cancel]⟩
end VasiuICM
