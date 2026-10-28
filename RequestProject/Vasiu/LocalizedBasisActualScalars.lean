import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Basis.Defs

noncomputable section
universe u v
namespace VasiuICM

/-- Only localization's canonical scalar equivalence is used. For the actual
application f is M116 restriction and D is Gamma(S,basicOpen r), not R. -/
def basisOverActualLocalization
    {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (r : R)
    (D : Type u) [CommRing D] [Algebra R D] [IsLocalization.Away r D]
    [Module D N] [IsScalarTower R D N]
    (f : M →ₗ[R] N) [IsLocalizedModule (.powers r) f]
    {κ : Type v}
    (b : Module.Basis κ (Localization.Away r) (LocalizedModule (.powers r) M)) :
    Module.Basis κ D N := by
  let L := Localization.Away r
  let e : L ≃ₐ[R] D := IsLocalization.algEquiv (.powers r) L D
  letI : Module L N := Module.compHom N e.toRingHom
  letI : IsScalarTower R L N := IsScalarTower.of_algebraMap_smul (by
    intro a x
    change e (algebraMap R L a) • x = a • x
    rw [e.commutes]
    exact IsScalarTower.algebraMap_smul D a x)
  let E : LocalizedModule (.powers r) M ≃ₗ[L] N :=
    (IsLocalizedModule.linearEquiv (.powers r)
      (LocalizedModule.mkLinearMap (.powers r) M) f).extendScalarsOfIsLocalization
        (.powers r) L
  exact (b.map E).mapCoeffs e.toRingEquiv (fun _ _ => rfl)

end VasiuICM

#print axioms VasiuICM.basisOverActualLocalization
