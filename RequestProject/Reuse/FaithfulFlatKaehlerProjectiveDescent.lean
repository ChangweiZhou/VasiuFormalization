import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! Projectivity of differentials descends through a genuine faithfully-flat
pushout, using finite presentation of the ORIGINAL algebra. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace VasiuICM
universe u
variable (D S B C : Type u) [CommRing D] [CommRing S] [CommRing B] [CommRing C]
  [Algebra D S] [Algebra D B] [Algebra D C] [Algebra S C] [Algebra B C]
  [IsScalarTower D S C] [IsScalarTower D B C] [Algebra.IsPushout D S B C]
  [Module.FaithfullyFlat D S] [Algebra.FinitePresentation D B]
  [Algebra.FormallySmooth S C]

include S C
/-- Finite presentation is essential here: flatness alone is not projectivity. -/
theorem kaehler_projective_of_faithful_pushout :
    Module.Projective B (KaehlerDifferential D B) := by
  letI : Module.FaithfullyFlat B C := RingHom.faithfullyFlat_algebraMap_iff.mp
    (RingHom.FaithfullyFlat.isStableUnderBaseChange D S B C
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance))
  letI : Module.Flat C (C ⊗[B] KaehlerDifferential D B) :=
    Module.Flat.of_linearEquiv (KaehlerDifferential.tensorKaehlerEquiv D S B C)
  letI : Module.Flat B (KaehlerDifferential D B) :=
    Module.Flat.of_flat_tensorProduct B (KaehlerDifferential D B) C
  exact Module.Flat.projective_of_finitePresentation
end VasiuICM
#print axioms VasiuICM.kaehler_projective_of_faithful_pushout
