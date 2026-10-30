import RequestProject.Vasiu.FiniteEtaleOverProductCover
import RequestProject.Crystalline.GroupSchemeOver

/-! Identity and inverse laws transfer along an actual finite étale
surjective cover once multiplication, identity and inversion have their
literal original-operation readbacks. No group structure on Q is assumed.
The later native application supplies these readbacks by fpqc descent. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {S Q : Scheme} (G : CommGroupSchemeOver S)
variable (r : Q ⟶ S) (q : G.carrier ⟶ Q) (hqr : q ≫ r = G.hom)
variable [Etale q] [Surjective q]
variable (m : pullback r r ⟶ Q) (e : S ⟶ Q) (j : Q ⟶ Q)
variable (he : e ≫ r = 𝟙 S) (hj : j ≫ r = r)
variable (hmq : finiteEtaleOverProductMap G.hom G.hom r r q q hqr hqr ≫ m = G.mul ≫ q)
variable (heq : e = G.one ≫ q) (hjq : q ≫ j = G.inv ≫ q)

include heq in
theorem quotient_oneSectionLift_comparison :
    q ≫ oneSectionLift r e he =
      oneSectionLift G.hom G.one G.one_hom ≫
        finiteEtaleOverProductMap G.hom G.hom r r q q hqr hqr := by
  apply pullback.hom_ext <;>
    simp only [oneSectionLift,finiteEtaleOverProductMap,pullback.map,Category.assoc,
      pullback.lift_fst,pullback.lift_snd,pullback.lift_fst_assoc,pullback.lift_snd_assoc,
      Category.comp_id,Category.id_comp,heq] <;>
      rw [← Category.assoc q r, hqr]

include heq in
theorem quotient_sectionOneLift_comparison :
    q ≫ sectionOneLift r e he =
      sectionOneLift G.hom G.one G.one_hom ≫
        finiteEtaleOverProductMap G.hom G.hom r r q q hqr hqr := by
  apply pullback.hom_ext <;>
    simp only [sectionOneLift,finiteEtaleOverProductMap,pullback.map,Category.assoc,
      pullback.lift_fst,pullback.lift_snd,pullback.lift_fst_assoc,pullback.lift_snd_assoc,
      Category.comp_id,Category.id_comp,heq] <;>
      rw [← Category.assoc q r, hqr]

include hjq in
theorem quotient_invLeftLift_comparison :
    q ≫ invLeftLift r j hj =
      invLeftLift G.hom G.inv G.inv_hom ≫
        finiteEtaleOverProductMap G.hom G.hom r r q q hqr hqr := by
  apply pullback.hom_ext <;>
    simp only [invLeftLift,finiteEtaleOverProductMap,pullback.map,Category.assoc,
      pullback.lift_fst,pullback.lift_snd,pullback.lift_fst_assoc,pullback.lift_snd_assoc,
      Category.comp_id,Category.id_comp,hjq]

include hjq in
theorem quotient_invRightLift_comparison :
    q ≫ invRightLift r j hj =
      invRightLift G.hom G.inv G.inv_hom ≫
        finiteEtaleOverProductMap G.hom G.hom r r q q hqr hqr := by
  apply pullback.hom_ext <;>
    simp only [invRightLift,finiteEtaleOverProductMap,pullback.map,Category.assoc,
      pullback.lift_fst,pullback.lift_snd,pullback.lift_fst_assoc,pullback.lift_snd_assoc,
      Category.comp_id,Category.id_comp,hjq]

include hmq heq in
theorem quotient_one_mul : oneSectionLift r e he ≫ m = 𝟙 Q := by
  letI : Epi q := Flat.epi_of_flat_of_surjective q
  apply (cancel_epi q).mp
  rw [← Category.assoc,quotient_oneSectionLift_comparison G r q hqr e he heq,
    Category.assoc,hmq,← Category.assoc,G.one_mul]
  simp

include hmq heq in
theorem quotient_mul_one : sectionOneLift r e he ≫ m = 𝟙 Q := by
  letI : Epi q := Flat.epi_of_flat_of_surjective q
  apply (cancel_epi q).mp
  rw [← Category.assoc,quotient_sectionOneLift_comparison G r q hqr e he heq,
    Category.assoc,hmq,← Category.assoc,G.mul_one]
  simp

include hmq heq hjq in
theorem quotient_inv_mul_cancel : invLeftLift r j hj ≫ m = r ≫ e := by
  letI : Epi q := Flat.epi_of_flat_of_surjective q
  apply (cancel_epi q).mp
  rw [← Category.assoc,quotient_invLeftLift_comparison G r q hqr j hj hjq,
    Category.assoc,hmq,← Category.assoc,G.inv_mul_cancel]
  simp only [Category.assoc,heq,← hqr]

include hmq heq hjq in
theorem quotient_mul_inv_cancel : invRightLift r j hj ≫ m = r ≫ e := by
  letI : Epi q := Flat.epi_of_flat_of_surjective q
  apply (cancel_epi q).mp
  rw [← Category.assoc,quotient_invRightLift_comparison G r q hqr j hj hjq,
    Category.assoc,hmq,← Category.assoc,G.mul_inv_cancel]
  simp only [Category.assoc,heq,← hqr]

end VasiuICM
#print axioms VasiuICM.quotient_one_mul
#print axioms VasiuICM.quotient_mul_one
#print axioms VasiuICM.quotient_inv_mul_cancel
#print axioms VasiuICM.quotient_mul_inv_cancel
