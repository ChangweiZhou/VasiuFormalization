import RequestProject.Vasiu.NativeCyclicQuotientOperations
import RequestProject.Vasiu.FiniteEtaleCommGroupStructureTransfer

/-! Native commutative group structure on the SAME quotient carrier. Its
operations are produced by fpqc descent of the original native operations.
Explicit global quotient and translation-kernel graph hypotheses remain
until the geometric global quotient producer is applied. No ellipticity,
properness, smoothness, dimension or isogeny degree is asserted here. -/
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

def descendedQuotientCommGroup : CommGroupSchemeOver S :=
  quotientCommGroupStructure G r q hqr
    (G.descendedQuotientMul s r q hqr hq l hf hs)
    (G.descendedQuotientOne q)
    (G.descendedQuotientInv s q hq l hf hs)
    (G.descendedQuotientMul_over s r q hqr hq l hf hs)
    (G.descendedQuotientOne_over r q hqr)
    (G.descendedQuotientInv_over s r q hqr hq l hf hs)
    (G.descendedQuotientMul_readback s r q hqr hq l hf hs)
    rfl
    (G.descendedQuotientInv_readback s q hq l hf hs)

@[simp] theorem descendedQuotientCommGroup_carrier :
    (G.descendedQuotientCommGroup s r q hqr hq l hf hs).carrier = Q := rfl

@[simp] theorem descendedQuotientCommGroup_hom :
    (G.descendedQuotientCommGroup s r q hqr hq l hf hs).hom = r := rfl

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.descendedQuotientCommGroup
