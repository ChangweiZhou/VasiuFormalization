import RequestProject.Vasiu.NativeGroupHomDescentFiniteEtale

/-! A projection-preserving scheme comparison between actual quotient group
schemes preserves the existing group laws by étale descent, not by transport. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme} (G H K : CommGroupSchemeOver S)
variable (q : G.overObj ⟶ H.overObj) (r : G.overObj ⟶ K.overObj)
variable [IsMonHom q] [IsMonHom r] [Etale q.left] [Surjective q.left]
variable (e : H.carrier ≅ K.carrier) (he : q.left ≫ e.hom = r.left)
include he

theorem etaleQuotientComparison_over : e.hom ≫ K.hom = H.hom := by
  letI : Epi q.left := Flat.epi_of_flat_of_surjective q.left
  apply (cancel_epi q.left).1
  calc
    q.left ≫ (e.hom ≫ K.hom) = r.left ≫ K.hom := by rw [← Category.assoc,he]
    _ = G.hom := r.w
    _ = q.left ≫ H.hom := q.w.symm

def etaleQuotientComparisonGroupIso : Grp.mk H.overObj ≅ Grp.mk K.overObj := by
  let E : H.overObj ≅ K.overObj := Over.isoMk e (G.etaleQuotientComparison_over H K q r e he)
  have hcomp : q ≫ E.hom = r := by
    apply Over.OverMorphism.ext
    exact he
  letI : IsMonHom (q ≫ E.hom) := by rw [hcomp]; infer_instance
  letI : IsMonHom E.hom := G.isMonHom_of_comp_etale_surjective H K q E.hom
  exact Grp.mkIso' E

theorem etaleQuotientComparisonGroupIso_hom_left :
    (G.etaleQuotientComparisonGroupIso H K q r e he).hom.hom.hom.left = e.hom := rfl

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.etaleQuotientComparisonGroupIso
#print axioms VasiuICM.CommGroupSchemeOver.etaleQuotientComparisonGroupIso_hom_left
