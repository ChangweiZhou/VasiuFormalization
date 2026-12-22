import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodMarked

/-! Scheme-level uniqueness of actual marked native isomorphisms, retaining
recognition's equality of the original morphism, not just coordinate data. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
open WeierstrassCubic VasiuFLT.ModularCurve
variable {A : Type u} [CommRing A]

theorem exists_variableChange_realizing_marked_projectiveIso (P Q : MarkedPresentation A)
    (e : projectiveScheme Q.curve ≅ projectiveScheme P.curve)
    (hO : yOriginSection Q.curve ≫ e.hom = yOriginSection P.curve)
    (he : e.hom ≫ structureMorphism P.curve = structureMorphism Q.curve)
    (hfirst : Q.firstSection ≫ e.hom = P.firstSection)
    (hsecond : Q.secondSection ≫ e.hom = P.secondSection) :
    ∃ (v : WeierstrassCurve.VariableChange A) (h : P.variableChange v = Q),
      e.hom = (P.projectiveIsoOfChange Q v h).hom := by
  rcases Q with ⟨WQ, huQ, DQ, hDQ⟩
  let Q : MarkedPresentation A := ⟨WQ, huQ, DQ, hDQ⟩
  obtain ⟨v, hcurve, heq⟩ :=
    exists_variableChange_of_originPreserving_projectiveIso WQ P.curve e hO he
  subst WQ
  have hvmap : e.hom = (P.projectiveChangeIso v).hom := by
    simpa only [eqToHom_refl, Category.id_comp] using! heq
  change Q.firstSection ≫ e.hom = P.firstSection at hfirst
  change Q.secondSection ≫ e.hom = P.secondSection at hsecond
  rw [hvmap] at hfirst hsecond
  have hfirstEq := (cancel_mono (P.projectiveChangeIso v).hom).mp
    (hfirst.trans (firstSection_projectiveChangeIso P v).symm)
  have hsecondEq := (cancel_mono (P.projectiveChangeIso v).hom).mp
    (hsecond.trans (secondSection_projectiveChangeIso P v).symm)
  have hP := affineEquationSection_coordinates (v • P.curve)
    hDQ.equation_P (P.variableChange v).isLevel.equation_P hfirstEq
  have hQ := affineEquationSection_coordinates (v • P.curve)
    hDQ.equation_Q (P.variableChange v).isLevel.equation_Q hsecondEq
  have hm : P.variableChange v = Q := by
    apply MarkedPresentation.ext (P := P.variableChange v) (Q := Q) rfl
    exact LevelPData.ext hP.1.symm hP.2.symm hQ.1.symm hQ.2.symm
  refine ⟨v,hm,?_⟩
  simpa only [projectiveIsoOfChange,Iso.trans_hom,eqToIso.hom,eqToHom_refl,
    Category.id_comp] using hvmap

theorem marked_projectiveIso_unique (P Q : MarkedPresentation A)
    (e f : projectiveScheme Q.curve ≅ projectiveScheme P.curve)
    (heO : yOriginSection Q.curve ≫ e.hom = yOriginSection P.curve)
    (he : e.hom ≫ structureMorphism P.curve = structureMorphism Q.curve)
    (heP : Q.firstSection ≫ e.hom = P.firstSection)
    (heQ : Q.secondSection ≫ e.hom = P.secondSection)
    (hfO : yOriginSection Q.curve ≫ f.hom = yOriginSection P.curve)
    (hf : f.hom ≫ structureMorphism P.curve = structureMorphism Q.curve)
    (hfP : Q.firstSection ≫ f.hom = P.firstSection)
    (hfQ : Q.secondSection ≫ f.hom = P.secondSection) : e = f := by
  obtain ⟨v,hv,hev⟩ := exists_variableChange_realizing_marked_projectiveIso P Q e heO he heP heQ
  obtain ⟨w,hw,hfw⟩ := exists_variableChange_realizing_marked_projectiveIso P Q f hfO hf hfP hfQ
  have h : v = w := P.variableChange_injective (hv.trans hw.symm)
  subst w
  apply Iso.ext
  exact hev.trans hfw.symm

end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.exists_variableChange_realizing_marked_projectiveIso
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.marked_projectiveIso_unique
