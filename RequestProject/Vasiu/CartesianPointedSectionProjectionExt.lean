import RequestProject.Vasiu.PointedNativeSectionProjectionArithmetic
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Section equality in a literal Cartesian family, tested by its original
family projection. Both sections have the same base map; the projection
alone is not asserted to be a monomorphism. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM
variable {X S T Y U : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S)
  (q : Y ⟶ T) (e : pullback p g ≅ Y)
  (he : e.hom ≫ q = pullback.snd p g)

include he in
theorem cartesianNativeSection_ext (t : U ⟶ T)
    (P Q : SchemeHomOver t q)
    (h : P.val ≫ (e.inv ≫ pullback.fst p g) =
      Q.val ≫ (e.inv ≫ pullback.fst p g)) : P = Q := by
  apply Subtype.ext
  apply (cancel_mono e.inv).mp
  apply pullback.hom_ext
  · simpa only [Category.assoc] using! h
  · have hinv : e.inv ≫ pullback.snd p g = q := by
      rw [← he, Iso.inv_hom_id_assoc]
    simpa only [Category.assoc,hinv,P.property,Q.property]

end VasiuICM
#print axioms VasiuICM.cartesianNativeSection_ext
