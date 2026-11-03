import RequestProject.Reuse.IdealProductQuotientEquiv
import RequestProject.Reuse.IdealNormalStandardHodge

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (l t : Type*) [Fintype l] [Fintype t]
local notation "C" => ((l → A) × (t → A))
local notation "Cbar" => ((l → A ⧸ I) × (t → A ⧸ I))

def finiteCoordinateIdealQuotientMap :
    (C ⧸ (I • (⊤ : Submodule A C))) →ₗ[A ⧸ I] Cbar :=
  { ((idealModuleProduct A C I).liftQ
      (finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t)
      (by rw [idealNormalHodgeReduction_kernel]; exact le_rfl)).toAddHom with
    map_smul' := by
      intro a x
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨x,rfl⟩ := (idealModuleProduct A C I).mkQ_surjective x
      exact (finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t).map_smulₛₗ a x }

theorem finiteCoordinateIdealQuotientMap_mk (v : C) :
    finiteCoordinateIdealQuotientMap A I l t (Submodule.Quotient.mk v) =
      finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t v := rfl

theorem finiteCoordinateIdealQuotientMap_bijective :
    Function.Bijective (finiteCoordinateIdealQuotientMap A I l t) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨v,rfl⟩ := (idealModuleProduct A C I).mkQ_surjective x
    change finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t v = 0 at hx
    change Submodule.Quotient.mk (p := idealModuleProduct A C I) v = 0
    apply (Submodule.Quotient.mk_eq_zero (idealModuleProduct A C I)).mpr
    have hv : v ∈ LinearMap.ker (finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t) := hx
    rw [idealNormalHodgeReduction_kernel] at hv
    exact hv
  · intro v
    obtain ⟨x,hx⟩ := finiteCoordinateReduction_surjective A (A ⧸ I) (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective l t v
    exact ⟨Submodule.Quotient.mk x,hx⟩

def finiteCoordinateIdealQuotientEquiv :
    (C ⧸ (I • (⊤ : Submodule A C))) ≃ₗ[A ⧸ I] Cbar :=
  LinearEquiv.ofBijective (finiteCoordinateIdealQuotientMap A I l t)
    (finiteCoordinateIdealQuotientMap_bijective A I l t)

theorem finiteCoordinateIdealQuotientEquiv_mk (v : C) :
    finiteCoordinateIdealQuotientEquiv A I l t (Submodule.Quotient.mk v) =
      finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t v := rfl
end VasiuICM
