import RequestProject.Vasiu.OriginalPointedMorphismMultiplicationCompatibility
import RequestProject.Crystalline.MultiplicationByN

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Native group-object packaging of the proved original pointed-morphism
compatibility. The target retains its independently specified group law. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]
  (H : CommGroupSchemeOver S) [IsSeparated H.hom]

theorem pointedMorphism_isMonHom
    (f : A.carrier ⟶ H.carrier) (hf : f ≫ H.hom = A.hom)
    (hpoint : A.one ≫ f = H.one) :
    IsMonHom (Over.homMk f hf : A.toCommGroupSchemeOver.overObj ⟶ H.overObj) := by
  constructor
  · apply Over.OverMorphism.ext
    exact hpoint
  · apply Over.OverMorphism.ext
    change A.mul ≫ f =
      ((Over.homMk f hf : A.toCommGroupSchemeOver.overObj ⟶ H.overObj) ⊗ₘ
        (Over.homMk f hf : A.toCommGroupSchemeOver.overObj ⟶ H.overObj)).left ≫ H.mul
    rw [Over.tensorHom_left]
    simpa only [pullback.map,Category.comp_id] using!
      A.pointed_morphism_multiplication_compatibility H f hf hpoint

def pointedGroupObjectIso
    (e : A.carrier ≅ H.carrier) (he : e.hom ≫ H.hom = A.hom)
    (hpoint : A.one ≫ e.hom = H.one) :
    Grp.mk A.toCommGroupSchemeOver.overObj ≅ Grp.mk H.overObj := by
  let E : A.toCommGroupSchemeOver.overObj ≅ H.overObj := Over.isoMk e he
  letI : IsMonHom E.hom := A.pointedMorphism_isMonHom H e.hom he hpoint
  exact Grp.mkIso' E

@[simp] theorem pointedGroupObjectIso_hom_left
    (e : A.carrier ≅ H.carrier) (he : e.hom ≫ H.hom = A.hom)
    (hpoint : A.one ≫ e.hom = H.one) :
    (A.pointedGroupObjectIso H e he hpoint).hom.hom.hom.left = e.hom := by
  simp [pointedGroupObjectIso]

@[simp] theorem pointedGroupObjectIso_inv_left
    (e : A.carrier ≅ H.carrier) (he : e.hom ≫ H.hom = A.hom)
    (hpoint : A.one ≫ e.hom = H.one) :
    (A.pointedGroupObjectIso H e he hpoint).inv.hom.hom.left = e.inv := by
  simp [pointedGroupObjectIso]

theorem pointedMorphism_mulByN
    (f : A.carrier ⟶ H.carrier) (hf : f ≫ H.hom = A.hom)
    (hpoint : A.one ≫ f = H.one) (n : ℕ) :
    A.toCommGroupSchemeOver.mulByN n ≫ f = f ≫ H.mulByN n := by
  let h : A.toCommGroupSchemeOver.overObj ⟶ H.overObj := Over.homMk f hf
  letI : IsMonHom h := A.pointedMorphism_isMonHom H f hf hpoint
  have hp : ((𝟙 A.toCommGroupSchemeOver.overObj) ^ n) ≫ h =
      h ≫ ((𝟙 H.overObj) ^ n) := by
    rw [MonObj.pow_comp,MonObj.comp_pow]
    simp only [Category.id_comp,Category.comp_id]
  exact congrArg (fun z : A.toCommGroupSchemeOver.overObj ⟶ H.overObj => z.left) hp

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pointedMorphism_isMonHom
#print axioms VasiuICM.AbelianSchemeCore.pointedGroupObjectIso
#print axioms VasiuICM.AbelianSchemeCore.pointedMorphism_mulByN

#print axioms VasiuICM.AbelianSchemeCore.pointedGroupObjectIso_hom_left
#print axioms VasiuICM.AbelianSchemeCore.pointedGroupObjectIso_inv_left
