import RequestProject.Vasiu.TwoSectionEqualityFiniteAlgebra
import RequestProject.Vasiu.IntrinsicDrinfeldBasisTestNaturality

/-! Finite refinement of an actual full-basis parameter algebra by prescribed
lower sections. The group scheme is unchanged, and full graph-ideal equality
is retained by the checked arbitrary-test pullback theorem. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]

theorem exists_finiteAlgebra_prescribedLowerBasis
    (C : Type u) [CommRing C] (t : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of R))
    (n m : ℕ) (P Q : SchemeHomOver t G.hom)
    (hb : G.IsDrinfeldBasisOver n t P Q)
    (P₀ Q₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra C D) (_ : Module.Finite C D),
      let k := Spec.map (CommRingCat.ofHom (algebraMap C D))
      let PD := schemeHomOverComp k rfl P
      let QD := schemeHomOverComp k rfl Q
      G.IsDrinfeldBasisOver n (k ≫ t) PD QD ∧
      (G.toAnthropicRelativeGroupLaw.nsmul (k ≫ t) m PD).val = (k ≫ t) ≫ P₀.val ∧
      (G.toAnthropicRelativeGroupLaw.nsmul (k ≫ t) m QD).val = (k ≫ t) ≫ Q₀.val ∧
      ∀ (Z : Scheme.{u}) (u : Z ⟶ Spec (CommRingCat.of C)),
        (u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t m P).val = (u ≫ t) ≫ P₀.val ∧
         u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t m Q).val = (u ≫ t) ≫ Q₀.val) ↔
        ∃! l : Z ⟶ Spec (CommRingCat.of D), l ≫ k = u := by
  let LP := (G.toAnthropicRelativeGroupLaw.nsmul t m P).val
  let LQ := (G.toAnthropicRelativeGroupLaw.nsmul t m Q).val
  have hP : LP ≫ G.hom = (t ≫ P₀.val) ≫ G.hom := by
    rw [Category.assoc,P₀.property,Category.comp_id]
    exact (G.toAnthropicRelativeGroupLaw.nsmul t m P).property
  have hQ : LQ ≫ G.hom = (t ≫ Q₀.val) ≫ G.hom := by
    rw [Category.assoc,Q₀.property,Category.comp_id]
    exact (G.toAnthropicRelativeGroupLaw.nsmul t m Q).property
  obtain ⟨D,hD,hCD,hfin,hPD,hQD,hrep⟩ :=
    SectionEqualityCut.exists_finiteAlgebra_twoSectionEquality G.hom C
      LP (t ≫ P₀.val) LQ (t ≫ Q₀.val) hP hQ
  letI := hD
  letI := hCD
  let k := Spec.map (CommRingCat.ofHom (algebraMap C D))
  refine ⟨D,hD,hCD,hfin,?_,?_,?_,?_⟩
  · exact hb.test_natural G t (k ≫ t) k rfl n P Q
  · have he := congrArg Subtype.val
      (G.toAnthropicRelativeGroupLaw.nsmul_natural t (k ≫ t) k rfl m P)
    change k ≫ LP = (G.toAnthropicRelativeGroupLaw.nsmul (k ≫ t) m
      (schemeHomOverComp k rfl P)).val at he
    simpa only [Category.assoc] using! he.symm.trans hPD
  · have he := congrArg Subtype.val
      (G.toAnthropicRelativeGroupLaw.nsmul_natural t (k ≫ t) k rfl m Q)
    change k ≫ LQ = (G.toAnthropicRelativeGroupLaw.nsmul (k ≫ t) m
      (schemeHomOverComp k rfl Q)).val at he
    simpa only [Category.assoc] using! he.symm.trans hQD
  · intro Z u
    simpa only [Category.assoc] using! hrep Z u

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.exists_finiteAlgebra_prescribedLowerBasis
