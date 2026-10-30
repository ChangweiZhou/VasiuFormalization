import RequestProject.Vasiu.NativeCyclicQuotientCommGroup
import RequestProject.Crystalline.MultiplicationByN

/-! The literal quotient map is a native group-object morphism into the
PRODUCED group structure on the same Q, and commutes with every [n].
Only the explicit global quotient/translation-kernel inputs of the receiver
remain; no target group structure or homomorphism premise is supplied. -/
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

def descendedQuotientOverHom : G.overObj ⟶
    (G.descendedQuotientCommGroup s r q hqr hq l hf hs).overObj := Over.homMk q hqr

instance descendedQuotientOverHom_isMonHom :
    IsMonHom (G.descendedQuotientOverHom s r q hqr hq l hf hs) := by
  constructor
  · apply Over.OverMorphism.ext
    rfl
  · apply Over.OverMorphism.ext
    change G.mul ≫ q =
      ((G.descendedQuotientOverHom s r q hqr hq l hf hs) ⊗ₘ
        (G.descendedQuotientOverHom s r q hqr hq l hf hs)).left ≫
          G.descendedQuotientMul s r q hqr hq l hf hs
    rw [Over.tensorHom_left]
    change G.mul ≫ q = G.quotientMultiplicationCover r q hqr ≫
      G.descendedQuotientMul s r q hqr hq l hf hs
    exact (G.descendedQuotientMul_readback s r q hqr hq l hf hs).symm

def descendedQuotientGroupHom : Grp.mk G.overObj ⟶
    Grp.mk (G.descendedQuotientCommGroup s r q hqr hq l hf hs).overObj :=
  Grp.homMk (G.descendedQuotientOverHom s r q hqr hq l hf hs)

@[simp] theorem descendedQuotientGroupHom_left :
    (G.descendedQuotientGroupHom s r q hqr hq l hf hs).hom.hom.left = q := rfl

theorem descendedQuotient_mulByN (n : ℕ) :
    G.mulByN n ≫ q = q ≫
      (G.descendedQuotientCommGroup s r q hqr hq l hf hs).mulByN n := by
  let H := G.descendedQuotientCommGroup s r q hqr hq l hf hs
  let f : G.overObj ⟶ H.overObj := G.descendedQuotientOverHom s r q hqr hq l hf hs
  letI : IsMonHom f := G.descendedQuotientOverHom_isMonHom s r q hqr hq l hf hs
  have hp : ((𝟙 G.overObj) ^ n) ≫ f = f ≫ ((𝟙 H.overObj) ^ n) := by
    rw [MonObj.pow_comp,MonObj.comp_pow]
    simp only [Category.id_comp,Category.comp_id]
  exact congrArg (fun z : G.overObj ⟶ H.overObj => z.left) hp

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.descendedQuotientOverHom_isMonHom
#print axioms VasiuICM.CommGroupSchemeOver.descendedQuotientGroupHom_left
#print axioms VasiuICM.CommGroupSchemeOver.descendedQuotient_mulByN
