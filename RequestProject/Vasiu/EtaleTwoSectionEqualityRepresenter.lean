import RequestProject.Vasiu.EtaleSectionEqualityOpenCut
import RequestProject.Vasiu.IdealCutRepresenterIso

/-! A representer of two literal section equalities in an étale separated
family is an open immersion. The cut used is the actual diagonal of the
fiber-square family; its scheme-test property is proved, not supplied. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.SectionEqualityCut
variable {S X T D : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [Etale f]
  (P P' Q Q' : T ⟶ X)
  (hP : P ≫ f = P' ≫ f) (hQ : Q ≫ f = Q' ≫ f)
  (hPQ : P ≫ f = Q ≫ f)

def pairEqualityIdeal : T.IdealSheafData :=
  equalityIdeal (pullback.fst f f ≫ f)
    (pullback.lift P Q hPQ)
    (pullback.lift P' Q' (hP.symm.trans (hPQ.trans hQ)))
    (by simp only [Category.assoc,pullback.lift_fst_assoc]; exact hP)

theorem pairEqualityIdeal_comap_iff {Z : Scheme.{u}} (v : Z ⟶ T) :
    (pairEqualityIdeal f P P' Q Q' hP hQ hPQ).comap v = ⊥ ↔
      v ≫ P = v ≫ P' ∧ v ≫ Q = v ≫ Q' := by
  rw [pairEqualityIdeal, equalityIdeal_comap_eq_bot_iff]
  constructor
  · intro he
    constructor
    · simpa only [Category.assoc,pullback.lift_fst] using!
        congrArg (fun k => k ≫ pullback.fst f f) he
    · simpa only [Category.assoc,pullback.lift_snd] using!
        congrArg (fun k => k ≫ pullback.snd f f) he
  · rintro ⟨hp,hq⟩
    apply pullback.hom_ext
    · simpa only [Category.assoc,pullback.lift_fst] using! hp
    · simpa only [Category.assoc,pullback.lift_snd] using! hq

theorem pairEqualityIdeal_isOpenImmersion :
    IsOpenImmersion (pairEqualityIdeal f P P' Q Q' hP hQ hPQ).subschemeι :=
  equalityIdeal_isOpenImmersion _ _ _ _

include f hP hQ hPQ in
theorem twoSectionEqualityRepresenter_isOpenImmersion (k : D ⟶ T)
    (hkP : k ≫ P = k ≫ P') (hkQ : k ≫ Q = k ≫ Q')
    (hrep : ∀ (Z : Scheme.{u}) (v : Z ⟶ T),
      (v ≫ P = v ≫ P' ∧ v ≫ Q = v ≫ Q') ↔
        ∃! l : Z ⟶ D, l ≫ k = v) : IsOpenImmersion k := by
  let J := pairEqualityIdeal f P P' Q Q' hP hQ hPQ
  letI : IsOpenImmersion J.subschemeι :=
    pairEqualityIdeal_isOpenImmersion f P P' Q Q' hP hQ hPQ
  apply idealCutRepresenter_isOpenImmersion J k
  · intro Z v
    exact (pairEqualityIdeal_comap_iff f P P' Q Q' hP hQ hPQ v).trans (hrep Z v)
  · exact (pairEqualityIdeal_comap_iff f P P' Q Q' hP hQ hPQ k).mpr ⟨hkP,hkQ⟩

end VasiuICM.SectionEqualityCut
#print axioms VasiuICM.SectionEqualityCut.pairEqualityIdeal_comap_iff
#print axioms VasiuICM.SectionEqualityCut.twoSectionEqualityRepresenter_isOpenImmersion
