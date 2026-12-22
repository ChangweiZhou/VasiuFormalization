import RequestProject.Vasiu.NativeCyclicQuotientOperationInvariance
import RequestProject.Vasiu.FiniteEtaleOverProductCover
import RequestProject.Verified.FpqcMorphismDescentGeneral

/-! Multiplication on the SAME native group scheme descends to an actual
finite étale surjective translation quotient. The product-cover cocycle is
produced using arbitrary-test graph covers and native group operations;
no multiplication or group structure on the quotient is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S Q : Scheme} (G : CommGroupSchemeOver S)
variable {I : Type} [Group I] (s : I →* (𝟙_ (Over S) ⟶ G.overObj))
variable (r : Q ⟶ S) (q : G.carrier ⟶ Q) (hqr : q ≫ r = G.hom)
variable (hq : ∀ i, G.quotientLabelTranslation s i ≫ q = q)
variable (l : I → (G.carrier ⟶ pullback q q))
variable (hf : ∀ i, l i ≫ pullback.fst q q = 𝟙 G.carrier)
variable (hs : ∀ i, l i ≫ pullback.snd q q = G.quotientLabelTranslation s i)
variable [IsIso (Sigma.desc l)]

def quotientMultiplicationCover : pullback G.hom G.hom ⟶ pullback r r :=
  finiteEtaleOverProductMap G.hom G.hom r r q q hqr hqr

include hq hf hs in
theorem quotientMultiplication_cocycle :
    pullback.fst (G.quotientMultiplicationCover r q hqr)
      (G.quotientMultiplicationCover r q hqr) ≫ (G.mul ≫ q) =
    pullback.snd (G.quotientMultiplicationCover r q hqr)
      (G.quotientMultiplicationCover r q hqr) ≫ (G.mul ≫ q) := by
  let k := G.quotientMultiplicationCover r q hqr
  let u := pullback.fst k k
  let v := pullback.snd k k
  have hup : (u ≫ pullback.fst G.hom G.hom) ≫ G.hom =
      (u ≫ pullback.snd G.hom G.hom) ≫ G.hom := by
    simpa only [Category.assoc] using! congrArg (u ≫ ·) (pullback.condition (f := G.hom) (g := G.hom))
  have hvp : (v ≫ pullback.fst G.hom G.hom) ≫ G.hom =
      (v ≫ pullback.snd G.hom G.hom) ≫ G.hom := by
    simpa only [Category.assoc] using! congrArg (v ≫ ·) (pullback.condition (f := G.hom) (g := G.hom))
  have hfirst : (u ≫ pullback.fst G.hom G.hom) ≫ q =
      (v ≫ pullback.fst G.hom G.hom) ≫ q := by
    have h := congrArg (fun z => z ≫ pullback.fst r r) (pullback.condition (f := k) (g := k))
    simpa only [k,quotientMultiplicationCover,Category.assoc,finiteEtaleOverProductMap_fst] using! h
  have hsecond : (u ≫ pullback.snd G.hom G.hom) ≫ q =
      (v ≫ pullback.snd G.hom G.hom) ≫ q := by
    have h := congrArg (fun z => z ≫ pullback.snd r r) (pullback.condition (f := k) (g := k))
    simpa only [k,quotientMultiplicationCover,Category.assoc,finiteEtaleOverProductMap_snd] using! h
  have h := kernelRelation_binary_congruence G.hom q
    (G.quotientLabelTranslation s) (G.quotientLabelTranslation_over s) l hf hs
    (G.mul ≫ q) (G.quotientLabel_multiplication_invariant s q hq)
    (u ≫ pullback.fst G.hom G.hom) (u ≫ pullback.snd G.hom G.hom)
    (v ≫ pullback.fst G.hom G.hom) (v ≫ pullback.snd G.hom G.hom)
    hup hvp hfirst hsecond
  have hu : pullback.lift (u ≫ pullback.fst G.hom G.hom)
      (u ≫ pullback.snd G.hom G.hom) hup = u := by
    apply pullback.hom_ext <;> simp only [pullback.lift_fst,pullback.lift_snd]
  have hv : pullback.lift (v ≫ pullback.fst G.hom G.hom)
      (v ≫ pullback.snd G.hom G.hom) hvp = v := by
    apply pullback.hom_ext <;> simp only [pullback.lift_fst,pullback.lift_snd]
  rw [hu,hv] at h
  exact h

include hq hf hs in
theorem existsUnique_quotientMultiplication [IsFinite q] [Etale q] [Surjective q] :
    ∃! m : pullback r r ⟶ Q,
      G.quotientMultiplicationCover r q hqr ≫ m = G.mul ≫ q := by
  let k := G.quotientMultiplicationCover r q hqr
  letI : IsFinite k := by unfold k quotientMultiplicationCover; infer_instance
  letI : Etale k := by unfold k quotientMultiplicationCover; infer_instance
  letI : Surjective k := by unfold k quotientMultiplicationCover; infer_instance
  exact FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target k (G.mul ≫ q)
    (G.quotientMultiplication_cocycle s r q hqr hq l hf hs)

include hq hf hs in
theorem existsUnique_quotientInverse [IsFinite q] [Etale q] [Surjective q] :
    ∃! j : Q ⟶ Q, q ≫ j = G.inv ≫ q := by
  apply FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target q (G.inv ≫ q)
  apply (cancel_epi (Sigma.desc l)).mp
  apply Sigma.hom_ext
  intro i
  simp only [← Category.assoc,Sigma.ι_desc,hf,hs,Category.id_comp]
  exact (G.quotientLabel_inverse_invariant s q hq i).symm

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.quotientMultiplication_cocycle
#print axioms VasiuICM.CommGroupSchemeOver.existsUnique_quotientMultiplication
#print axioms VasiuICM.CommGroupSchemeOver.existsUnique_quotientInverse
