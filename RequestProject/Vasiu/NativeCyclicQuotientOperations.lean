import RequestProject.Vasiu.NativeCyclicQuotientMultiplicationDescent

/-! Actual descended multiplication/inversion and the original identity
section on the same quotient carrier, with literal quotient/base readbacks.
Group axioms are a subsequent faithful-flat cancellation step; no group
structure on the quotient is presumed here. -/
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
variable [IsIso (Sigma.desc l)] [IsFinite q] [Etale q] [Surjective q]

def descendedQuotientMul : pullback r r ⟶ Q :=
  (G.existsUnique_quotientMultiplication s r q hqr hq l hf hs).choose

def descendedQuotientInv : Q ⟶ Q :=
  (G.existsUnique_quotientInverse s q hq l hf hs).choose

def descendedQuotientOne : S ⟶ Q := G.one ≫ q

@[reassoc] theorem descendedQuotientMul_readback :
    G.quotientMultiplicationCover r q hqr ≫ G.descendedQuotientMul s r q hqr hq l hf hs =
      G.mul ≫ q :=
  (G.existsUnique_quotientMultiplication s r q hqr hq l hf hs).choose_spec.1

@[reassoc] theorem descendedQuotientInv_readback :
    q ≫ G.descendedQuotientInv s q hq l hf hs = G.inv ≫ q :=
  (G.existsUnique_quotientInverse s q hq l hf hs).choose_spec.1

include hqr in
@[reassoc] theorem descendedQuotientOne_over :
    G.descendedQuotientOne q ≫ r = 𝟙 S := by
  rw [descendedQuotientOne,Category.assoc,hqr,G.one_hom]

@[reassoc] theorem descendedQuotientMul_over :
    G.descendedQuotientMul s r q hqr hq l hf hs ≫ r = pullback.fst r r ≫ r := by
  let k := G.quotientMultiplicationCover r q hqr
  letI : Epi k := by unfold k quotientMultiplicationCover; infer_instance
  apply (cancel_epi k).mp
  calc
    k ≫ (G.descendedQuotientMul s r q hqr hq l hf hs ≫ r) =
        (G.mul ≫ q) ≫ r := by rw [← Category.assoc,G.descendedQuotientMul_readback]
    _ = G.mul ≫ G.hom := by rw [Category.assoc,hqr]
    _ = pullback.fst G.hom G.hom ≫ G.hom := G.mul_hom
    _ = k ≫ (pullback.fst r r ≫ r) := by
      simp only [k,quotientMultiplicationCover,← Category.assoc,finiteEtaleOverProductMap_fst]
      rw [Category.assoc,hqr]

include hqr in
@[reassoc] theorem descendedQuotientInv_over :
    G.descendedQuotientInv s q hq l hf hs ≫ r = r := by
  letI : Epi q := Flat.epi_of_flat_of_surjective q
  apply (cancel_epi q).mp
  rw [← Category.assoc,G.descendedQuotientInv_readback,Category.assoc,hqr,G.inv_hom]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.descendedQuotientMul_readback
#print axioms VasiuICM.CommGroupSchemeOver.descendedQuotientInv_readback
#print axioms VasiuICM.CommGroupSchemeOver.descendedQuotientMul_over
#print axioms VasiuICM.CommGroupSchemeOver.descendedQuotientInv_over
