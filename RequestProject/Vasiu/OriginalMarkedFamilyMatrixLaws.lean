import RequestProject.Vasiu.OriginalMarkedFamilyMatrix
import RequestProject.Vasiu.DrinfeldMatrixSectionComposition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Identity and product re-markings on the literal unchanged carrier.
The ordered marking row acts on the right: first A, then B, gives A*B. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore
variable {T : Type} [CommRing T]

def matrixOneIso (M : OriginalMarkedFamily T) :
    (M.matrix 1).family.carrier ≅ M.family.carrier := Iso.refl _

theorem matrixOneIso_marked (M : OriginalMarkedFamily T) :
    OriginalMarkedCarrierComparison (M.matrix 1).family M.family
      (M.matrix 1).first (M.matrix 1).second M.first M.second (matrixOneIso M) := by
  refine ⟨Category.id_comp _, Category.comp_id _, ?_, ?_⟩
  · change (M.family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) M.first M.second 1).val ≫ 𝟙 _ = M.first.val
    rw [Category.comp_id, M.family.toCommGroupSchemeOver.matrixFirstSection_one (𝟙 _) M.first M.second (by decide)]
  · change (M.family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) M.first M.second 1).val ≫ 𝟙 _ = M.second.val
    rw [Category.comp_id, M.family.toCommGroupSchemeOver.matrixSecondSection_one (𝟙 _) M.first M.second (by decide)]

def matrixMulIso (M : OriginalMarkedFamily T)
    (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    ((M.matrix A).matrix B).family.carrier ≅ (M.matrix (A*B)).family.carrier := Iso.refl _

theorem matrixMulIso_marked (M : OriginalMarkedFamily T)
    (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    OriginalMarkedCarrierComparison ((M.matrix A).matrix B).family (M.matrix (A*B)).family
      ((M.matrix A).matrix B).first ((M.matrix A).matrix B).second
      (M.matrix (A*B)).first (M.matrix (A*B)).second (matrixMulIso M A B) := by
  let G := M.family.toCommGroupSchemeOver
  have ht := M.basis.generators_pow_eq_one G (𝟙 _) (by decide : 2 ≤ 3)
  refine ⟨Category.id_comp _, Category.comp_id _, ?_, ?_⟩
  · change (G.matrixFirstSection (𝟙 _) (G.matrixFirstSection (𝟙 _) M.first M.second A.val)
      (G.matrixSecondSection (𝟙 _) M.first M.second A.val) B.val).val ≫ 𝟙 _ =
        (G.matrixFirstSection (𝟙 _) M.first M.second (A.val*B.val)).val
    rw [Category.comp_id, G.matrixFirstSection_comp (𝟙 _) M.first M.second ht.1 ht.2]
  · change (G.matrixSecondSection (𝟙 _) (G.matrixFirstSection (𝟙 _) M.first M.second A.val)
      (G.matrixSecondSection (𝟙 _) M.first M.second A.val) B.val).val ≫ 𝟙 _ =
        (G.matrixSecondSection (𝟙 _) M.first M.second (A.val*B.val)).val
    rw [Category.comp_id, G.matrixSecondSection_comp (𝟙 _) M.first M.second ht.1 ht.2]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.matrixOneIso_marked
#print axioms VasiuICM.OriginalMarkedFamily.matrixMulIso_marked
