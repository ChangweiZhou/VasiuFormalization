import RequestProject.Vasiu.OriginalMarkedFamilyIsoclass
import RequestProject.Vasiu.IntrinsicDrinfeldBasisMatrix

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Arbitrary full-three matrix re-marking of the SAME original abelian
family. The carrier, group law, relative dimension and ground map are unchanged;
only the ordered full-three marking changes. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
variable {T : Type} [CommRing T]

def matrix (M : OriginalMarkedFamily T)
    (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) : OriginalMarkedFamily T where
  family := M.family
  relativeDimension := M.relativeDimension
  first := M.family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) M.first M.second B.val
  second := M.family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) M.first M.second B.val
  basis := M.basis.matrix M.family.toCommGroupSchemeOver (by decide) B
  three_isUnit := M.three_isUnit

@[simp] theorem matrix_family (M : OriginalMarkedFamily T)
    (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) : (M.matrix B).family = M.family := rfl

@[simp] theorem matrix_first (M : OriginalMarkedFamily T)
    (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    (M.matrix B).first = M.family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) M.first M.second B.val := rfl

@[simp] theorem matrix_second (M : OriginalMarkedFamily T)
    (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    (M.matrix B).second = M.family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) M.first M.second B.val := rfl

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.matrix
