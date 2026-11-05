import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Regular.SMul

/-! Injectivity descends from canonical localization away from an element that
acts regularly on the source. No target regularity or finite-generation hypothesis. -/
noncomputable section
namespace VasiuICM
universe uA uM uN

theorem awayLocalizedMap_injective_of_source_regular :
    ∀ (A : Type uA) [CommRing A] (M : Type uM) (N : Type uN)
      [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      (t : A) (g : M →ₗ[A] N),
    IsSMulRegular M t →
    let U := Submonoid.powers t
    Function.Injective (IsLocalizedModule.map U
      (LocalizedModule.mkLinearMap U M) (LocalizedModule.mkLinearMap U N) g) →
    Function.Injective g := by
  intro A _ M N _ _ _ _ t g ht U hinj
  let lM := LocalizedModule.mkLinearMap U M
  let lN := LocalizedModule.mkLinearMap U N
  have hloc : Function.Injective lM := by
    apply (IsLocalizedModule.injective_iff_isRegular U lM).mpr
    intro s
    obtain ⟨n, hn⟩ := s.property
    change IsSMulRegular M (s : A)
    rw [← hn]
    exact IsSMulRegular.pow n ht
  intro x y hxy
  apply hloc
  apply hinj
  change IsLocalizedModule.map U lM lN g (lM x) = IsLocalizedModule.map U lM lN g (lM y)
  rw [IsLocalizedModule.map_apply, IsLocalizedModule.map_apply, hxy]

end VasiuICM
#print axioms VasiuICM.awayLocalizedMap_injective_of_source_regular
