import RequestProject.Vasiu.FiniteEtaleOverProductCover
import RequestProject.Crystalline.GroupSchemeOver

/-! Associativity and commutativity descend through literal finite étale
surjective product covers. Only original multiplication readback is supplied;
no group axioms on the target are assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {S Q : Scheme} (G : CommGroupSchemeOver S)
variable (r : Q ⟶ S) (q : G.carrier ⟶ Q) (hqr : q ≫ r = G.hom)

abbrev quotientProductCover :=
  finiteEtaleOverProductMap G.hom G.hom r r q q hqr hqr

theorem quotientProductCover_over :
    quotientProductCover G r q hqr ≫ (pullback.fst r r ≫ r) =
      pullback.fst G.hom G.hom ≫ G.hom := by
  rw [← Category.assoc,finiteEtaleOverProductMap_fst,Category.assoc,hqr]

abbrev quotientTripleCover : cubeOver G.hom ⟶ cubeOver r :=
  finiteEtaleOverProductMap (pullback.fst G.hom G.hom ≫ G.hom) G.hom
    (pullback.fst r r ≫ r) r (quotientProductCover G r q hqr) q
    (quotientProductCover_over G r q hqr) hqr

variable (m : sqOver r ⟶ Q) (hm : m ≫ r = pullback.fst r r ≫ r)
variable (hmq : quotientProductCover G r q hqr ≫ m = G.mul ≫ q)

include hmq in
theorem quotient_mulFirstTwo_comparison :
    quotientTripleCover G r q hqr ≫ mulFirstTwo r m hm =
      mulFirstTwo G.hom G.mul G.mul_hom ≫ quotientProductCover G r q hqr := by
  apply pullback.hom_ext
  · simp only [mulFirstTwo,Category.assoc,pullback.lift_fst,
      pullback.lift_fst_assoc,finiteEtaleOverProductMap_fst,
      finiteEtaleOverProductMap_fst_assoc]
    change pullback.fst _ _ ≫ quotientProductCover G r q hqr ≫ m = _
    rw [hmq]
  · simp only [mulFirstTwo,Category.assoc,pullback.lift_snd,
      pullback.lift_snd_assoc,finiteEtaleOverProductMap_snd,
      finiteEtaleOverProductMap_snd_assoc]

include hmq in
theorem quotient_mulLastTwo_comparison :
    quotientTripleCover G r q hqr ≫ mulLastTwo r m hm =
      mulLastTwo G.hom G.mul G.mul_hom ≫ quotientProductCover G r q hqr := by
  have hp : quotientTripleCover G r q hqr ≫
      pullback.lift
        (pullback.fst (pullback.fst r r ≫ r) r ≫ pullback.snd r r)
        (pullback.snd (pullback.fst r r ≫ r) r)
        (by
          rw [Category.assoc, ← pullback.condition (f := r) (g := r)]
          exact pullback.condition) =
      pullback.lift
        (pullback.fst (pullback.fst G.hom G.hom ≫ G.hom) G.hom ≫
          pullback.snd G.hom G.hom)
        (pullback.snd (pullback.fst G.hom G.hom ≫ G.hom) G.hom)
        (by
          rw [Category.assoc, ← pullback.condition (f := G.hom) (g := G.hom)]
          exact pullback.condition) ≫
      quotientProductCover G r q hqr := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc,pullback.lift_fst,pullback.lift_snd,
        pullback.lift_fst_assoc,pullback.lift_snd_assoc,
        finiteEtaleOverProductMap_fst,finiteEtaleOverProductMap_snd,
        finiteEtaleOverProductMap_fst_assoc,finiteEtaleOverProductMap_snd_assoc]
  apply pullback.hom_ext
  · simp only [mulLastTwo,Category.assoc,pullback.lift_fst,
      pullback.lift_fst_assoc,finiteEtaleOverProductMap_fst,
      finiteEtaleOverProductMap_fst_assoc]
  · simp only [mulLastTwo,Category.assoc,pullback.lift_snd,
      pullback.lift_snd_assoc,finiteEtaleOverProductMap_snd,
      finiteEtaleOverProductMap_snd_assoc]
    rw [← Category.assoc, hp, Category.assoc, hmq]

include hmq in
theorem quotient_mul_assoc [Etale q] [Surjective q] :
    mulFirstTwo r m hm ≫ m = mulLastTwo r m hm ≫ m := by
  apply (cancel_epi (quotientTripleCover G r q hqr)).mp
  calc
    quotientTripleCover G r q hqr ≫ (mulFirstTwo r m hm ≫ m) =
        mulFirstTwo G.hom G.mul G.mul_hom ≫ (G.mul ≫ q) := by
      rw [← Category.assoc,quotient_mulFirstTwo_comparison G r q hqr m hm hmq,
        Category.assoc,hmq]
    _ = mulLastTwo G.hom G.mul G.mul_hom ≫ (G.mul ≫ q) := by
      rw [← Category.assoc,G.mul_assoc,Category.assoc]
    _ = quotientTripleCover G r q hqr ≫ (mulLastTwo r m hm ≫ m) := by
      symm
      rw [← Category.assoc,quotient_mulLastTwo_comparison G r q hqr m hm hmq,
        Category.assoc,hmq]


include hmq in
theorem quotient_mul_comm [Etale q] [Surjective q] :
    (pullbackSymmetry r r).hom ≫ m = m := by
  have hs : quotientProductCover G r q hqr ≫ (pullbackSymmetry r r).hom =
      (pullbackSymmetry G.hom G.hom).hom ≫ quotientProductCover G r q hqr := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc,pullbackSymmetry_hom_comp_fst,
        pullbackSymmetry_hom_comp_snd,pullbackSymmetry_hom_comp_fst_assoc,
        pullbackSymmetry_hom_comp_snd_assoc,finiteEtaleOverProductMap_fst,
        finiteEtaleOverProductMap_snd,finiteEtaleOverProductMap_fst_assoc,
        finiteEtaleOverProductMap_snd_assoc]
  apply (cancel_epi (quotientProductCover G r q hqr)).mp
  rw [← Category.assoc,hs,Category.assoc,hmq,← Category.assoc,G.mul_comm]

end VasiuICM
#print axioms VasiuICM.quotient_mul_assoc
#print axioms VasiuICM.quotient_mul_comm
