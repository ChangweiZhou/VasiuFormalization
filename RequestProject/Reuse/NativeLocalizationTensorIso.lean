import RequestProject.Vasiu.DonorAffineLocalization
import Mathlib.RingTheory.Localization.BaseChange

noncomputable section
namespace VasiuICM
open TensorProduct
variable {B C P N : Type*} [CommRing B] [CommRing C] [CommRing P] [CommRing N]
  [Algebra B C] [Algebra B P] [Algebra C N] [Algebra P N] [Algebra B N]
  [IsScalarTower B C N] [IsScalarTower B P N]
  (t : B) [IsLocalization.Away t C]
  [IsLocalization.Away (algebraMap B P t) N]

/-- The actual restriction algebra, viewed over the scalar chart. -/
def nativeLocalizationTensorIso : C ⊗[B] P ≃ₗ[C] N := by
  let f := (Algebra.linearMap P N).restrictScalars B
  haveI : IsLocalizedModule (Submonoid.powers (algebraMap B P t))
      (Algebra.linearMap P N) := inferInstance
  haveI : IsLocalizedModule (Submonoid.powers t) f :=
    IsLocalizedModule.restrictScalars_powers t (Algebra.linearMap P N)
  exact (IsLocalizedModule.isBaseChange (Submonoid.powers t) C f).equiv

theorem nativeLocalizationTensorIso_tmul (c : C) (p : P) :
    nativeLocalizationTensorIso (C := C) (N := N) t (c ⊗ₜ[B] p) =
      c • algebraMap P N p := rfl

theorem nativeLocalizationTensorIso_one (p : P) :
    nativeLocalizationTensorIso (C := C) (N := N) t (1 ⊗ₜ[B] p) =
      algebraMap P N p := by
  rw [nativeLocalizationTensorIso_tmul, one_smul]
end VasiuICM
#print axioms VasiuICM.nativeLocalizationTensorIso
#print axioms VasiuICM.nativeLocalizationTensorIso_tmul
#print axioms VasiuICM.nativeLocalizationTensorIso_one
