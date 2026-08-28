import RequestProject.Verified.MixedTensorLieAction
import RequestProject.Conditional.MixedTensorRawActionFamily

/-!
# Lie stabilizer of an actual mixed-tensor family

This upgrades the common-kernel submodule from Lemma `lem:tangent` of
`Vasiu_integral_models_streamlined.tex` to the Lie subalgebra required in §3,
deriving bracket closure from the actual mixed-tensor Lie formula.
-/

universe uK uH uM uI
namespace VasiuICM

variable {k : Type uK} {H : Type uH} {M : Type uM} {ι : Type uI}
variable [CommRing k] [LieRing H] [LieAlgebra k H]
variable [AddCommGroup M] [Module k M] [Fintype ι]

namespace MixedTensorFamily

/-- **Infinitesimal stabilizer Lie algebra — §3 and Lemma `lem:tangent`.**  Its
carrier is exactly the already proved common-kernel submodule; bracket closure
is derived from the mixed-tensor action's bracket identity. -/
noncomputable def infinitesimalStabilizerLie (T : MixedTensorFamily k M ι)
    (A : AmbientLieRepresentation k H M) : LieSubalgebra k H where
  toSubmodule := T.infinitesimalStabilizer A.toAmbientLinearRepresentation
  lie_mem' := by
    intro X Y hX hY
    change X ∈ T.infinitesimalStabilizer A.toAmbientLinearRepresentation at hX
    change Y ∈ T.infinitesimalStabilizer A.toAmbientLinearRepresentation at hY
    change ⁅X, Y⁆ ∈ T.infinitesimalStabilizer A.toAmbientLinearRepresentation
    rw [mem_infinitesimalStabilizer_iff] at hX hY ⊢
    intro i
    exact A.tensorVariation_lie_of_both_stabilize (T.tensor i) X Y (hX i) (hY i)

/-- The source's Lie stabilizer has precisely the previously constructed
common-kernel submodule as its underlying submodule. -/
@[simp] theorem infinitesimalStabilizerLie_toSubmodule
    (T : MixedTensorFamily k M ι) (A : AmbientLieRepresentation k H M) :
    (T.infinitesimalStabilizerLie A).toSubmodule =
      T.infinitesimalStabilizer A.toAmbientLinearRepresentation := rfl

/-- **Common-annihilator membership — §3 and Lemma `lem:tangent`.**  An element
belongs to the Lie stabilizer exactly when it kills every supplied tensor. -/
theorem mem_infinitesimalStabilizerLie_iff
    (T : MixedTensorFamily k M ι) (A : AmbientLieRepresentation k H M)
    (X : H) :
    X ∈ T.infinitesimalStabilizerLie A ↔
      ∀ i, A.toAmbientLinearRepresentation.tensorVariation (T.tensor i) X = 0 :=
  T.mem_infinitesimalStabilizer_iff A.toAmbientLinearRepresentation X

end MixedTensorFamily
end VasiuICM
