import RequestProject.Crystalline.GroupSchemeOver

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {S T X Y : Scheme.{u}} (f : X ⟶ S) (p : Y ⟶ T)
  (b : S ⟶ T) (q : X ⟶ Y) (hq : q ≫ p = f ≫ b)

theorem operationPairMap_symmetry :
    pullback.map f f p p q q b hq.symm hq.symm ≫ (pullbackSymmetry p p).hom =
      (pullbackSymmetry f f).hom ≫ pullback.map f f p p q q b hq.symm hq.symm := by
  apply pullback.hom_ext <;> simp [pullback.map,Category.assoc]

theorem operationPairMap_commutativity_word
    (m : sqOver f ⟶ X) (n : sqOver p ⟶ Y)
    (h : pullback.map f f p p q q b hq.symm hq.symm ≫ n = m ≫ q) :
    pullback.map f f p p q q b hq.symm hq.symm ≫ (pullbackSymmetry p p).hom ≫ n =
      (pullbackSymmetry f f).hom ≫ m ≫ q := by
  rw [← Category.assoc,operationPairMap_symmetry f p b q hq,Category.assoc,h]

end VasiuICM
#print axioms VasiuICM.operationPairMap_symmetry
#print axioms VasiuICM.operationPairMap_commutativity_word
