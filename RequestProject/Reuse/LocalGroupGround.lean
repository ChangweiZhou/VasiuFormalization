import RequestProject.Reuse.GroupReadbackChain
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {S T Z : Scheme} (G : CommGroupSchemeOver S)
  (i : G.carrier ⟶ Z) (p : Z ⟶ T) (k : S ⟶ T) (h : i ≫ p = G.hom ≫ k)
include h
 theorem localGroupUnitGround : (G.one ≫ i) ≫ p = k := by
  rw [Category.assoc, h, ← Category.assoc, G.one_hom, Category.id_comp]
 theorem localGroupInverseGround : (G.inv ≫ i) ≫ p = i ≫ p := by
  rw [Category.assoc, h, ← Category.assoc, G.inv_hom]
end VasiuICM
