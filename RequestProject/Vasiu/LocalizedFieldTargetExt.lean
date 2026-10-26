import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Algebra.Tower

/-! Uniqueness out of a genuine principal localization into a module over a
field. Only the principal element's image is required nonzero: the target
module is NOT asserted to be a localization at that one element. -/
noncomputable section
universe u v w w' w''
namespace VasiuICM

variable {R : Type u} [CommRing R] {E : Type v} [Field E] [Algebra R E]
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {N : Type w'} [AddCommGroup N] [Module R N]
variable {T : Type w''} [AddCommGroup T] [Module R T] [Module E T]
  [IsScalarTower R E T]

lemma fieldTarget_powers_map_units (a : R) (ha : algebraMap R E a ≠ 0) :
    ∀ x : Submonoid.powers a,
      IsUnit ((algebraMap R (Module.End R T)) x) := by
  intro x
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp x.property
  have hu : IsUnit (algebraMap R E (x : R)) := by
    rw [← hn, map_pow]
    exact (isUnit_iff_ne_zero.mpr ha).pow n
  have hm := hu.map (Algebra.lsmul R R T : E →ₐ[R] Module.End R T).toMonoidHom
  change IsUnit ((Algebra.lsmul R R T : E →ₐ[R] Module.End R T)
    (algebraMap R E (x : R))) at hm
  rw [(Algebra.lsmul R R T : E →ₐ[R] Module.End R T).commutes] at hm
  exact hm

theorem localizedFieldTarget_ext (a : R) (ha : algebraMap R E a ≠ 0)
    (f : M →ₗ[R] N) [IsLocalizedModule (Submonoid.powers a) f]
    (j k : N →ₗ[R] T) (h : j.comp f = k.comp f) : j = k := by
  exact IsLocalizedModule.ext (Submonoid.powers a) f
    (fieldTarget_powers_map_units (T := T) a ha) h

end VasiuICM
#print axioms VasiuICM.localizedFieldTarget_ext
