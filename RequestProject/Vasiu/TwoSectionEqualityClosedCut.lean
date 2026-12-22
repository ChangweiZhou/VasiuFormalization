import RequestProject.Reuse.AnthropicDrinfeldBasisRepresentation

/-! A scheme-theoretic equality cut for two pairs of sections on the SAME
separated family. The cut represents literal morphism equalities on every
scheme test, including nonreduced tests. No flatness or coverage is claimed. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.SectionEqualityCut
variable {S X T : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]

def equalityIdeal (P Q : T ⟶ X) (h : P ≫ f = Q ≫ f) : T.IdealSheafData :=
  (pullback.diagonal f).ker.comap (pullback.lift P Q h)

theorem equalityIdeal_comap_eq_bot_iff (P Q : T ⟶ X) (h : P ≫ f = Q ≫ f)
    {Z : Scheme.{u}} (u : Z ⟶ T) :
    (equalityIdeal f P Q h).comap u = ⊥ ↔ u ≫ P = u ≫ Q := by
  let d := pullback.diagonal f
  let a := pullback.lift P Q h
  change (d.ker.comap a).comap u = ⊥ ↔ _
  rw [← Scheme.IdealSheafData.comap_comp]
  have hk : d.ker.comap (u ≫ a) = ⊥ ↔ d.ker ≤ (u ≫ a).ker := by
    rw [← le_bot_iff, ← Scheme.IdealSheafData.le_map_iff_comap_le,
      Scheme.IdealSheafData.map_bot]
  rw [hk]
  constructor
  · intro H
    let l := IsClosedImmersion.lift d (u ≫ a) H
    have hl : l ≫ d = u ≫ a := IsClosedImmersion.lift_fac d (u ≫ a) H
    have hP := congrArg (fun k => k ≫ pullback.fst f f) hl
    have hQ := congrArg (fun k => k ≫ pullback.snd f f) hl
    simp only [d,a,Category.assoc,pullback.diagonal_fst,pullback.diagonal_snd,
      Category.comp_id,pullback.lift_fst,pullback.lift_snd] at hP hQ
    exact hP.symm.trans hQ
  · intro H
    have hf : (u ≫ P) ≫ d = u ≫ a := by
      apply pullback.hom_ext
      · simp only [d,a,Category.assoc,pullback.diagonal_fst,Category.comp_id,pullback.lift_fst]
      · simpa only [d,a,Category.assoc,pullback.diagonal_snd,Category.comp_id,pullback.lift_snd] using! H
    rw [← hf]
    exact (u ≫ P).le_ker_comp d

def twoEqualityIdeal (P P' Q Q' : T ⟶ X)
    (hP : P ≫ f = P' ≫ f) (hQ : Q ≫ f = Q' ≫ f) : T.IdealSheafData :=
  equalityIdeal f P P' hP ⊔ equalityIdeal f Q Q' hQ

theorem twoEqualityIdeal_comap_eq_bot_iff (P P' Q Q' : T ⟶ X)
    (hP : P ≫ f = P' ≫ f) (hQ : Q ≫ f = Q' ≫ f)
    {Z : Scheme.{u}} (u : Z ⟶ T) :
    (twoEqualityIdeal f P P' Q Q' hP hQ).comap u = ⊥ ↔
      u ≫ P = u ≫ P' ∧ u ≫ Q = u ≫ Q' := by
  rw [twoEqualityIdeal, AnthropicBasisEqualizerAux.comap_sup_eq_bot_iff,
    equalityIdeal_comap_eq_bot_iff, equalityIdeal_comap_eq_bot_iff]

theorem twoEqualityIdeal_existsUnique_lift_iff (P P' Q Q' : T ⟶ X)
    (hP : P ≫ f = P' ≫ f) (hQ : Q ≫ f = Q' ≫ f)
    {Z : Scheme.{u}} (u : Z ⟶ T) :
    (u ≫ P = u ≫ P' ∧ u ≫ Q = u ≫ Q') ↔
      ∃! l : Z ⟶ (twoEqualityIdeal f P P' Q Q' hP hQ).subscheme,
        l ≫ (twoEqualityIdeal f P P' Q Q' hP hQ).subschemeι = u := by
  let J := twoEqualityIdeal f P P' Q Q' hP hQ
  rw [← twoEqualityIdeal_comap_eq_bot_iff f P P' Q Q' hP hQ u]
  constructor
  · intro h
    obtain ⟨l,hl⟩ := AnthropicBasisRepresentationAux.exists_fac_of_comap_eq_bot J u h
    refine ⟨l,hl,?_⟩
    intro l' hl'
    exact (cancel_mono J.subschemeι).mp (hl'.trans hl.symm)
  · rintro ⟨l,hl,_⟩
    rw [← hl]
    exact AnthropicBasisRepresentationAux.comap_comp_subschemeι_eq_bot J l

end VasiuICM.SectionEqualityCut
#print axioms VasiuICM.SectionEqualityCut.equalityIdeal_comap_eq_bot_iff
#print axioms VasiuICM.SectionEqualityCut.twoEqualityIdeal_existsUnique_lift_iff
