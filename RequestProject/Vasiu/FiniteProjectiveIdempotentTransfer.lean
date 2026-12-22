import RequestProject.Vasiu.CompletedFamilySourceIso
import RequestProject.Vasiu.ProjectiveIdealCompletedBaseIdempotentLift
import RequestProject.Vasiu.FiniteIndexProjectiveClosedImmersionGlobalSections

/-! Transfer the actual completed-base idempotent lift through the canonical
closed-immersion image iso and finite-coordinate projective rename. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem completedFamily_idempotent_lift_of_sourceIso
    {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (q : Y ⟶ Spec (.of R))
    (e : X ≅ Y) (he : e.hom ≫ q = p) (a : Ideal R)
    (hq : ∀ d : Γ(idealPowerFamily a q 0,⊤), IsIdempotentElem d →
      ∃! s : Γ(coefficientCompletedFamily a q,⊤), IsIdempotentElem s ∧
        (coefficientCompletedFamilyPowerRestriction a q 0).appTop.hom s = d)
    (d : Γ(idealPowerFamily a p 0,⊤)) (hd : IsIdempotentElem d) :
    ∃! s : Γ(coefficientCompletedFamily a p,⊤), IsIdempotentElem s ∧
      (coefficientCompletedFamilyPowerRestriction a p 0).appTop.hom s = d := by
  let E := familySourceIsoBaseChange p q e he (coefficientCompletedBaseStructure a)
  let F := familySourceIsoBaseChange p q e he (idealPowerCoefficientStructure a 0)
  let A := (asIso E.hom.appTop).commRingCatIsoToRingEquiv
  let B := (asIso F.hom.appTop).commRingCatIsoToRingEquiv
  have hsquare (s : Γ(coefficientCompletedFamily a q,⊤)) :
      (coefficientCompletedFamilyPowerRestriction a p 0).appTop.hom (A s) =
        B ((coefficientCompletedFamilyPowerRestriction a q 0).appTop.hom s) :=
    completedFamilySourceIso_powerRestriction_sections p q e he a 0 s
  obtain ⟨s,hs,huniq⟩ := hq (B.symm d) (hd.map B.symm.toRingHom)
  refine ⟨A s,⟨hs.1.map A.toRingHom,?_⟩,?_⟩
  · rw [hsquare,hs.2,B.apply_symm_apply]
  · intro t ht
    have hpre : (coefficientCompletedFamilyPowerRestriction a q 0).appTop.hom
        (A.symm t) = B.symm d := by
      apply B.injective
      rw [← hsquare,A.apply_symm_apply,ht.2,B.apply_symm_apply]
    have hh := huniq (A.symm t) ⟨ht.1.map A.symm.toRingHom,hpre⟩
    have hh' := congrArg A hh
    simpa only [A.apply_symm_apply] using! hh'

theorem finiteIndexProjectiveCompletedBase_existsUnique_idempotent
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {κ : Type} [Fintype κ] [Nonempty κ] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R))
    (c : X ⟶ Proj (MvPolynomial.homogeneousSubmodule κ R)) [IsClosedImmersion c]
    (hc : c ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec κ R = p)
    (a : Ideal R) (d : Γ(idealPowerFamily a p 0,⊤)) (hd : IsIdempotentElem d) :
    ∃! s : Γ(coefficientCompletedFamily a p,⊤), IsIdempotentElem s ∧
      (coefficientCompletedFamilyPowerRestriction a p 0).appTop.hom s = d := by
  let E := polynomialProjectiveRenameIso R (Fintype.equivFin κ)
  let k := c ≫ E.hom
  letI : IsClosedImmersion k := by dsimp only [k]; infer_instance
  have hk : k ≫ polynomialProjectiveStructure (Fintype.card κ) R = p := by
    change (c ≫ polynomialProjectiveRename R (Fintype.equivFin κ)) ≫
      FiniteCoordinate.polynomialProjectiveSpaceToSpec (Fin (Fintype.card κ)) R = p
    rw [Category.assoc,polynomialProjectiveRename_structure]
    exact hc
  let q := k.ker.subschemeι ≫ polynomialProjectiveStructure (Fintype.card κ) R
  have hq : k.toImage ≫ q = p := by
    change k.toImage ≫ (k.imageι ≫ polynomialProjectiveStructure (Fintype.card κ) R) = p
    rw [← Category.assoc,k.toImage_imageι,hk]
  exact completedFamily_idempotent_lift_of_sourceIso p q (asIso k.toImage) hq a
    (fun d hd => projectiveIdealCompletedBase_existsUnique_idempotent
      (Fintype.card κ) R k.ker a Fintype.card_pos d hd) d hd
end VasiuICM
#print axioms VasiuICM.completedFamily_idempotent_lift_of_sourceIso
#print axioms VasiuICM.finiteIndexProjectiveCompletedBase_existsUnique_idempotent
