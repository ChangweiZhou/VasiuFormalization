import RequestProject.Crystalline.IntrinsicDrinfeldBasis

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.CommGroupSchemeOver
variable {R B : Type u} [CommRing R] [CommRing B]
  (G : CommGroupSchemeOver (Spec (.of R))) (g : Spec (.of B) ⟶ Spec (.of R))

def baseChangeProjectSection
    (P : SchemeHomOver (𝟙 (Spec (.of B))) (G.baseChange g).hom) :
    SchemeHomOver g G.hom :=
  ⟨P.1 ≫ pullback.fst G.hom g, by
    rw [Category.assoc,pullback.condition,← Category.assoc]
    change (P.1 ≫ (G.baseChange g).hom) ≫ g = g
    rw [P.2,Category.id_comp]⟩

theorem baseChangeProjectSection_one :
    G.baseChangeProjectSection g ((G.baseChange g).toAnthropicRelativeGroupLaw.one (𝟙 _)) =
      G.toAnthropicRelativeGroupLaw.one g := by
  apply Subtype.ext
  change ((𝟙 _) ≫ (G.baseChange g).one) ≫ pullback.fst G.hom g = g ≫ G.one
  simpa only [Category.id_comp] using! G.baseChange_one_comp_fst g

theorem baseChangeProjectSection_mul
    (P Q : SchemeHomOver (𝟙 (Spec (.of B))) (G.baseChange g).hom) :
    G.baseChangeProjectSection g ((G.baseChange g).toAnthropicRelativeGroupLaw.mul (𝟙 _) P Q) =
      G.toAnthropicRelativeGroupLaw.mul g
        (G.baseChangeProjectSection g P) (G.baseChangeProjectSection g Q) := by
  apply Subtype.ext
  change (pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫ (G.baseChange g).mul) ≫ pullback.fst G.hom g =
    pullback.lift (P.1 ≫ pullback.fst G.hom g) (Q.1 ≫ pullback.fst G.hom g)
      ((G.baseChangeProjectSection g P).2.trans (G.baseChangeProjectSection g Q).2.symm) ≫ G.mul
  rw [Category.assoc,G.baseChange_mul_comp_fst,← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc,pullback.lift_fst,pullback.lift_snd,
    pullback.lift_fst_assoc,pullback.lift_snd_assoc]

theorem baseChangeProjectSection_nsmul (n : ℕ)
    (P : SchemeHomOver (𝟙 (Spec (.of B))) (G.baseChange g).hom) :
    G.baseChangeProjectSection g ((G.baseChange g).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n P) =
      G.toAnthropicRelativeGroupLaw.nsmul g n (G.baseChangeProjectSection g P) := by
  induction n with
  | zero => exact G.baseChangeProjectSection_one g
  | succ n ih =>
    rw [GoodReductionJacobian.RelativeGroupLaw.nsmul_succ,
      GoodReductionJacobian.RelativeGroupLaw.nsmul_succ,baseChangeProjectSection_mul,ih]

theorem baseChange_basisTuple_project (n : ℕ)
    (P Q : SchemeHomOver (𝟙 (Spec (.of B))) (G.baseChange g).hom) (i : Fin (n*n)) :
    (G.baseChange g).toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 _) P Q i ≫
        pullback.fst G.hom g =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n g
        (G.baseChangeProjectSection g P) (G.baseChangeProjectSection g Q) i := by
  change (G.baseChangeProjectSection g
    ((G.baseChange g).toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q (i.val/n) (i.val%n))).1 = _
  simp only [GoodReductionJacobian.RelativeGroupLaw.linCombOver,
    baseChangeProjectSection_mul,baseChangeProjectSection_nsmul]
  rfl
end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.baseChangeProjectSection_one
#print axioms VasiuICM.CommGroupSchemeOver.baseChangeProjectSection_mul
#print axioms VasiuICM.CommGroupSchemeOver.baseChangeProjectSection_nsmul
#print axioms VasiuICM.CommGroupSchemeOver.baseChange_basisTuple_project
