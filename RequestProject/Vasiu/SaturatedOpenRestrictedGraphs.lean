import RequestProject.Vasiu.SaturatedOpenQuotientRestriction
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Universe-0 literal restrictions of invariant graphs to a saturated open. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM
variable {X Y : Scheme} (q : X ⟶ Y) (U : X.Opens) (V : Y.Opens)
variable (hUV : q ⁻¹ᵁ V = U)

def stableOpenMap (a : X ⟶ X) (hU : a ⁻¹ᵁ U = U) : U.toScheme ⟶ U.toScheme :=
  a.resLE U U (by rw [hU])

@[reassoc] theorem stableOpenMap_ι (a : X ⟶ X) (hU : a ⁻¹ᵁ U = U) :
    stableOpenMap U a hU ≫ U.ι = U.ι ≫ a := Scheme.Hom.resLE_comp_ι _ _

 theorem stableOpenMap_quotient (a : X ⟶ X) (ha : a ≫ q = q)
    (hU : a ⁻¹ᵁ U = U) :
    stableOpenMap U a hU ≫ saturatedOpenRestriction q U V hUV =
      saturatedOpenRestriction q U V hUV := by
  apply (cancel_mono V.ι).mp
  rw [Category.assoc, saturatedOpenRestriction_over, stableOpenMap_ι_assoc,
    ha]

def saturatedOpenGraph (a : X ⟶ X) (ha : a ≫ q = q) (hU : a ⁻¹ᵁ U = U) :
    U.toScheme ⟶ pullback (saturatedOpenRestriction q U V hUV)
      (saturatedOpenRestriction q U V hUV) :=
  pullback.lift (𝟙 _) (stableOpenMap U a hU)
    (by rw [Category.id_comp, stableOpenMap_quotient q U V hUV a ha hU])

@[reassoc] theorem saturatedOpenGraph_fst (a : X ⟶ X) (ha : a ≫ q = q)
    (hU : a ⁻¹ᵁ U = U) :
    saturatedOpenGraph q U V hUV a ha hU ≫ pullback.fst _ _ = 𝟙 _ :=
  pullback.lift_fst _ _ _
@[reassoc] theorem saturatedOpenGraph_snd (a : X ⟶ X) (ha : a ≫ q = q)
    (hU : a ⁻¹ᵁ U = U) :
    saturatedOpenGraph q U V hUV a ha hU ≫ pullback.snd _ _ = stableOpenMap U a hU :=
  pullback.lift_snd _ _ _

def saturatedOpenProductMap :
    pullback (saturatedOpenRestriction q U V hUV) (saturatedOpenRestriction q U V hUV) ⟶
      pullback q q :=
  pullback.map _ _ q q U.ι U.ι V.ι
    (saturatedOpenRestriction_over q U V hUV)
    (saturatedOpenRestriction_over q U V hUV)

instance saturatedOpenProductMap_isOpenImmersion :
    IsOpenImmersion (saturatedOpenProductMap q U V hUV) := by
  unfold saturatedOpenProductMap
  infer_instance

@[reassoc] theorem saturatedOpenProductMap_fst :
    saturatedOpenProductMap q U V hUV ≫ pullback.fst q q = pullback.fst _ _ ≫ U.ι :=
  by simp only [saturatedOpenProductMap, pullback.map, pullback.lift_fst]
@[reassoc] theorem saturatedOpenProductMap_snd :
    saturatedOpenProductMap q U V hUV ≫ pullback.snd q q = pullback.snd _ _ ≫ U.ι :=
  by simp only [saturatedOpenProductMap, pullback.map, pullback.lift_snd]

theorem saturatedOpenGraph_into_ambient (a : X ⟶ X) (ha : a ≫ q = q)
    (hU : a ⁻¹ᵁ U = U) (l : X ⟶ pullback q q)
    (hf : l ≫ pullback.fst q q = 𝟙 X) (hs : l ≫ pullback.snd q q = a) :
    saturatedOpenGraph q U V hUV a ha hU ≫ saturatedOpenProductMap q U V hUV = U.ι ≫ l := by
  apply pullback.hom_ext
  · simp only [Category.assoc, saturatedOpenProductMap_fst,
      saturatedOpenGraph_fst_assoc, Category.id_comp, hf, Category.comp_id]
  · simp only [Category.assoc, saturatedOpenProductMap_snd,
      saturatedOpenGraph_snd_assoc, hs]
    exact stableOpenMap_ι U a hU

#print axioms saturatedOpenProductMap_isOpenImmersion
#print axioms saturatedOpenGraph_into_ambient
end VasiuICM
