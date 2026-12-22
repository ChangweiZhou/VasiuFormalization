import RequestProject.Vasiu.DominantFunctionFieldMap
import Mathlib.AlgebraicGeometry.Stalk

/-! Naturality of the SAME actual generic-field map: Spec, affine germs,
and original structural scalar actions. No scalar-square premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (g : X ⟶ Y) [IsDominant g]

lemma dominantFunctionFieldMap_spec :
    Spec.map (dominantFunctionFieldMap g) ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ g := by
  simp only [dominantFunctionFieldMap, Spec.map_comp, Category.assoc,
    TopCat.Presheaf.stalkCongr_inv,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk g

lemma dominantFunctionFieldMap_germ (U : Y.Opens)
    [Nonempty U] [Nonempty (g ⁻¹ᵁ U)] :
    Y.germToFunctionField U ≫ dominantFunctionFieldMap g =
      g.app U ≫ X.germToFunctionField (g ⁻¹ᵁ U) := by
  have hx : g (genericPoint X) ∈ U := by
    rw [dominant_genericPoint g]
    exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr
      (by simpa using! (inferInstance : Nonempty U))
  simp only [Scheme.germToFunctionField, dominantFunctionFieldMap,
    ← Category.assoc, TopCat.Presheaf.stalkCongr_inv,
    TopCat.Presheaf.germ_stalkSpecializes]
  exact g.germ_stalkMap U (genericPoint X) hx

lemma dominantFunctionFieldMap_base_comp
    (K : Type u) [CommRing K]
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K))
    (hbase : g ≫ sY = sX) :
    Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ sY) ≫
      dominantFunctionFieldMap g =
    Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX) := by
  apply Spec.map_injective
  simp only [Spec.map_comp, Spec.map_preimage, ← Category.assoc]
  rw [dominantFunctionFieldMap_spec, Category.assoc, hbase]

def dominantFunctionFieldAlgHom
    (K : Type u) [CommRing K]
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K))
    (hbase : g ≫ sY = sX) :
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    letI : Algebra K Y.functionField :=
      (Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ sY)).hom.toAlgebra
    Y.functionField →ₐ[K] X.functionField := by
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  letI : Algebra K Y.functionField :=
    (Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ sY)).hom.toAlgebra
  refine { (dominantFunctionFieldMap g).hom with commutes' := ?_ }
  intro a
  change (Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ sY) ≫
      dominantFunctionFieldMap g).hom a =
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom a
  exact congrArg (fun f : CommRingCat.of K ⟶ X.functionField => f.hom a)
    (dominantFunctionFieldMap_base_comp g K sX sY hbase)

end VasiuICM


#print axioms VasiuICM.dominantFunctionFieldMap_germ
#print axioms VasiuICM.dominantFunctionFieldAlgHom
