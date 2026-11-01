import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.FinitePresentation

/-! Scalar linearity across a principal localization, and restriction of finite
presentation. These statements retain the given rings, algebra maps, and towers. -/
set_option autoImplicit false
noncomputable section
namespace VasiuICM

section Linearity
variable {D C B E : Type*} [CommRing D] [CommRing C] [CommRing B] [CommRing E]
variable [Algebra D C] [Algebra D B] [Algebra D E]
variable [Algebra C B] [Algebra C E] [IsScalarTower D C B] [IsScalarTower D C E]
variable (s : D) [IsLocalization.Away s C]
include s

/-- A D-linear map automatically respects the given localized scalars. -/
theorem localizedScalar_commutes (f : B →ₐ[D] E) (c : C) :
    f (algebraMap C B c) = algebraMap C E c := by
  have h : f.toRingHom.comp (algebraMap C B) = algebraMap C E := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply RingHom.ext
    intro d
    change f (algebraMap C B (algebraMap D C d)) =
      algebraMap C E (algebraMap D C d)
    rw [← IsScalarTower.algebraMap_apply D C B,
      ← IsScalarTower.algebraMap_apply D C E]
    exact f.commutes d
  exact RingHom.congr_fun h c

/-- The same underlying ring homomorphism with its uniquely determined C-linearity. -/
def localizedScalarUpgrade (f : B →ₐ[D] E) : B →ₐ[C] E where
  __ := f.toRingHom
  commutes' := localizedScalar_commutes s f

@[simp] theorem localizedScalarUpgrade_apply (f : B →ₐ[D] E) (b : B) :
    localizedScalarUpgrade (C := C) s f b = f b := rfl

@[simp] theorem localizedScalarUpgrade_restrictScalars (f : B →ₐ[D] E) :
    (localizedScalarUpgrade (C := C) s f).restrictScalars D = f := by
  ext b
  rfl

/-- Uniqueness is equality on the original underlying map, not a chosen replacement. -/
theorem existsUnique_localizedScalarUpgrade (f : B →ₐ[D] E) :
    ∃! g : B →ₐ[C] E, g.restrictScalars D = f := by
  refine ⟨localizedScalarUpgrade (C := C) s f,
    localizedScalarUpgrade_restrictScalars (C := C) s f, ?_⟩
  intro g hg
  apply AlgHom.ext
  intro b
  exact congrArg (fun k : B →ₐ[D] E => k b) hg
end Linearity

/-- A finitely presented algebra over a principal localization is finitely
presented over the original base, with its specified scalar tower. -/
theorem finitePresentation_of_localizedScalars
    (D C B : Type*) [CommRing D] [CommRing C] [CommRing B]
    [Algebra D C] [Algebra D B] [Algebra C B] [IsScalarTower D C B]
    (s : D) [IsLocalization.Away s C] [Algebra.FinitePresentation C B] :
    Algebra.FinitePresentation D B := by
  letI : Algebra.FinitePresentation D C := IsLocalization.Away.finitePresentation s
  exact Algebra.FinitePresentation.trans D C B

end VasiuICM
#print axioms VasiuICM.localizedScalar_commutes
#print axioms VasiuICM.existsUnique_localizedScalarUpgrade
#print axioms VasiuICM.finitePresentation_of_localizedScalars
