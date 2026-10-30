import RequestProject.Vasiu.IdealQuotientBaseChangePushout
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! A supplied actual faithfully flat cover remains faithfully flat after the
literal quotient by the extended ideal. Cover existence is not assumed proved here. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (C S : Type u) [CommRing C] [CommRing S] [Algebra C S]
variable (I : Ideal C) [Module.FaithfullyFlat C S]

local instance reducedCoverBaseAlgebra : Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
  idealReducedBaseAlgebra C S I

theorem idealReducedCover_faithfullyFlat :
    Module.FaithfullyFlat (C ⧸ I) (S ⧸ I.map (algebraMap C S)) := by
  letI : Algebra.IsPushout C S (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
    idealReducedBase_isPushout C S I
  letI : Algebra.IsPushout C (C ⧸ I) S (S ⧸ I.map (algebraMap C S)) :=
    Algebra.IsPushout.symm inferInstance
  exact Module.FaithfullyFlat.of_linearEquiv (R := C ⧸ I) (M := (C ⧸ I) ⊗[C] S)
    (Algebra.IsPushout.equiv C (C ⧸ I) S (S ⧸ I.map (algebraMap C S))).symm.toLinearEquiv

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.idealReducedCover_faithfullyFlat
