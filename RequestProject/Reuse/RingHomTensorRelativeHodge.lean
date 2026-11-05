import RequestProject.Reuse.RingHomScalarExtensionData
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.Algebra.Module.Submodule.LinearMap

noncomputable section
namespace VasiuICM
open TensorProduct
universe uR uS uP uL
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (i : R →+* S) (P : Type uP) [AddCommGroup P] [Module R P]

/-- Native source action, constructed from the specified ring map. -/
def ringHomTensorSourceModule :
    letI := ringHomTensorAddCommGroup R S i P;
    Module R (ringHomTensorCarrier R S i P) :=
  letI := i.toAlgebra
  inferInstanceAs (Module R (S ⊗[R] P))

/-- The source action is exactly the tensor action used with Module.compHom S i. -/
theorem ringHomTensorSourceModule_eq_compHomTensor :
    ringHomTensorSourceModule R S i P =
      (letI := Module.compHom S i
       inferInstanceAs (Module R (S ⊗[R] P))) := rfl

/-- The native source and target actions form the canonical scalar tower. -/
theorem ringHomTensorSourceTargetTower :
    letI := i.toAlgebra;
    letI := ringHomTensorAddCommGroup R S i P;
    letI := ringHomTensorSourceModule R S i P;
    letI := ringHomTensorTargetModule R S i P;
    IsScalarTower R S (ringHomTensorCarrier R S i P) := by
  letI := i.toAlgebra
  exact inferInstanceAs (IsScalarTower R S (S ⊗[R] P))

theorem ringHomTensorSource_smul (r : R) (s : S) (x : P) :
    @SMul.smul R (ringHomTensorCarrier R S i P)
      (ringHomTensorSourceModule R S i P).toSMul r (ringHomTensorTmul R S i P s x) =
      ringHomTensorTmul R S i P (i r * s) x := rfl

variable (L : Type uL) [AddCommGroup L] [Module R L]

/-- Relative Hodge submodule as the literal inverse image, not a tensor of Q. -/
def ringHomTensorRelativeHodge :
    letI := ringHomTensorAddCommGroup R S i P;
    letI := ringHomTensorSourceModule R S i P;
    letI := ringHomTensorTargetModule R S i P;
    (Q : Submodule S (ringHomTensorCarrier R S i P)) →
    (j : L →ₗ[R] ringHomTensorCarrier R S i P) → Submodule R L := by
  letI := i.toAlgebra
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorSourceModule R S i P
  letI := ringHomTensorTargetModule R S i P
  letI := ringHomTensorSourceTargetTower R S i P
  intro Q j
  exact (Q.restrictScalars R).comap j

theorem ringHomTensorRelativeHodge_mem :
    letI := ringHomTensorAddCommGroup R S i P;
    letI := ringHomTensorSourceModule R S i P;
    letI := ringHomTensorTargetModule R S i P;
    ∀ (Q : Submodule S (ringHomTensorCarrier R S i P))
      (j : L →ₗ[R] ringHomTensorCarrier R S i P) (x : L),
      x ∈ ringHomTensorRelativeHodge R S i P L Q j ↔ j x ∈ Q := by
  intros
  rfl

/-- Literal linear inclusion into the restricted-scalar Hodge module. -/
def ringHomTensorRelativeHodgeToHodge :
    letI := i.toAlgebra;
    letI := ringHomTensorAddCommGroup R S i P;
    letI := ringHomTensorSourceModule R S i P;
    letI := ringHomTensorTargetModule R S i P;
    letI := ringHomTensorSourceTargetTower R S i P;
    (Q : Submodule S (ringHomTensorCarrier R S i P)) →
    (j : L →ₗ[R] ringHomTensorCarrier R S i P) →
    ringHomTensorRelativeHodge R S i P L Q j →ₗ[R] Q.restrictScalars R := by
  letI := i.toAlgebra
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorSourceModule R S i P
  letI := ringHomTensorTargetModule R S i P
  letI := ringHomTensorSourceTargetTower R S i P
  exact fun Q j =>
    { toFun := fun x => ⟨j x, x.property⟩
      map_add' := fun x y => Subtype.ext (j.map_add x y)
      map_smul' := fun r x => Subtype.ext (j.map_smul r x) }

/-- The map is literally j on underlying vectors. -/
theorem ringHomTensorRelativeHodgeToHodge_coe :
    letI := i.toAlgebra;
    letI := ringHomTensorAddCommGroup R S i P;
    letI := ringHomTensorSourceModule R S i P;
    letI := ringHomTensorTargetModule R S i P;
    letI := ringHomTensorSourceTargetTower R S i P;
    ∀ (Q : Submodule S (ringHomTensorCarrier R S i P))
      (j : L →ₗ[R] ringHomTensorCarrier R S i P)
      (x : ringHomTensorRelativeHodge R S i P L Q j),
      (ringHomTensorRelativeHodgeToHodge R S i P L Q j x : ringHomTensorCarrier R S i P) =
        j (x : L) := by
  intros
  rfl

end VasiuICM
