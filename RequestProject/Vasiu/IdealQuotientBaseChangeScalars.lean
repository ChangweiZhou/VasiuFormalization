import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Algebra.Tower

/-! Literal reduced scalar algebra and its original-ground triangle. -/
namespace VasiuICM.EtaleDeformation
universe u
variable (C S : Type u) [CommRing C] [CommRing S] [Algebra C S]
variable (I : Ideal C)

def idealReducedBaseAlgebra : Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.le_comap_map (f := algebraMap C S) (I := I))

local instance idealReducedLocalScalarAlgebra : Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
  idealReducedBaseAlgebra C S I

@[simp] theorem idealReducedBaseAlgebra_mk (c : C) :
    algebraMap (C ⧸ I) (S ⧸ I.map (algebraMap C S)) (Ideal.Quotient.mk I c) =
      Ideal.Quotient.mk (I.map (algebraMap C S)) (algebraMap C S c) := rfl

instance idealReducedBaseScalarTower : IsScalarTower C (C ⧸ I)
    (S ⧸ I.map (algebraMap C S)) :=
  IsScalarTower.of_algebraMap_eq (fun c => (idealReducedBaseAlgebra_mk C S I c).symm)

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.idealReducedBaseAlgebra_mk
