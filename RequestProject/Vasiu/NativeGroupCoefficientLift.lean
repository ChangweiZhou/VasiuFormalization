import RequestProject.Crystalline.MultiplicationByN

/-! A literal coefficient-compatible map of native group schemes lifts to
the native base-changed group. Its one/multiplication laws are checked on the
actual pullback projections; no group structure is transported or replaced. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S T : Scheme} (G : CommGroupSchemeOver S) (H : CommGroupSchemeOver T)
variable (t : T ⟶ S) (c : H.carrier ⟶ G.carrier) (hc : c ≫ G.hom = H.hom ≫ t)

def coefficientGroupSquareMap : pullback H.hom H.hom ⟶ pullback G.hom G.hom :=
  pullback.map H.hom H.hom G.hom G.hom c c t hc.symm hc.symm

def coefficientGroupLift : H.overObj ⟶ (G.baseChange t).overObj :=
  Over.homMk (pullback.lift c H.hom hc) (pullback.lift_snd _ _ _)

@[reassoc] theorem coefficientGroupLift_fst :
    (G.coefficientGroupLift H t c hc).left ≫ pullback.fst G.hom t = c :=
  pullback.lift_fst _ _ _

@[reassoc] theorem coefficientGroupLift_snd :
    (G.coefficientGroupLift H t c hc).left ≫ pullback.snd G.hom t = H.hom :=
  pullback.lift_snd _ _ _

@[reassoc] theorem coefficientGroupLift_over :
    (G.coefficientGroupLift H t c hc).left ≫ (G.baseChange t).hom = H.hom :=
  Over.w (G.coefficientGroupLift H t c hc)

@[reassoc] theorem coefficientGroupLift_tensor_fst :
    ((G.coefficientGroupLift H t c hc) ⊗ₘ (G.coefficientGroupLift H t c hc)).left ≫
      pullback.fst (G.baseChange t).hom (G.baseChange t).hom =
    pullback.fst H.hom H.hom ≫ (G.coefficientGroupLift H t c hc).left :=
  Over.tensorHom_left_fst (G.baseChange t).hom (G.baseChange t).hom
    (G.coefficientGroupLift H t c hc) (G.coefficientGroupLift H t c hc)

@[reassoc] theorem coefficientGroupLift_tensor_snd :
    ((G.coefficientGroupLift H t c hc) ⊗ₘ (G.coefficientGroupLift H t c hc)).left ≫
      pullback.snd (G.baseChange t).hom (G.baseChange t).hom =
    pullback.snd H.hom H.hom ≫ (G.coefficientGroupLift H t c hc).left :=
  Over.tensorHom_left_snd (G.baseChange t).hom (G.baseChange t).hom
    (G.coefficientGroupLift H t c hc) (G.coefficientGroupLift H t c hc)

theorem coefficientGroupLift_isMonHom
    (hone : H.one ≫ c = t ≫ G.one)
    (hmul : H.mul ≫ c = G.coefficientGroupSquareMap H t c hc ≫ G.mul) :
    IsMonHom (G.coefficientGroupLift H t c hc) := by
  constructor
  · apply Over.OverMorphism.ext
    change H.one ≫ (G.coefficientGroupLift H t c hc).left = (G.baseChange t).one
    apply pullback.hom_ext
    · simp only [Category.assoc,coefficientGroupLift_fst,G.baseChange_one_comp_fst,hone]
    · simp only [Category.assoc,coefficientGroupLift_snd,H.one_hom]
      exact ((G.baseChange t).one_hom).symm
  · apply Over.OverMorphism.ext
    change H.mul ≫ (G.coefficientGroupLift H t c hc).left =
      ((G.coefficientGroupLift H t c hc) ⊗ₘ (G.coefficientGroupLift H t c hc)).left ≫
        (G.baseChange t).mul
    apply pullback.hom_ext
    · simp only [Category.assoc,coefficientGroupLift_fst,G.baseChange_mul_comp_fst]
      rw [hmul,← Category.assoc]
      congr 1
      apply pullback.hom_ext <;>
        simp only [coefficientGroupSquareMap,pullback.map,Category.assoc,
          pullback.lift_fst,pullback.lift_snd,pullback.lift_fst_assoc,pullback.lift_snd_assoc,
          coefficientGroupLift_tensor_fst_assoc,coefficientGroupLift_tensor_snd_assoc,
          coefficientGroupLift_fst,Category.comp_id]
    · change (H.mul ≫ (G.coefficientGroupLift H t c hc).left) ≫ (G.baseChange t).hom =
        (((G.coefficientGroupLift H t c hc) ⊗ₘ (G.coefficientGroupLift H t c hc)).left ≫
          (G.baseChange t).mul) ≫ (G.baseChange t).hom
      rw [Category.assoc,coefficientGroupLift_over,Category.assoc,(G.baseChange t).mul_hom]
      rw [← Category.assoc,coefficientGroupLift_tensor_fst,Category.assoc,coefficientGroupLift_over,H.mul_hom]

#print axioms coefficientGroupLift
#print axioms coefficientGroupLift_isMonHom
end VasiuICM.CommGroupSchemeOver
