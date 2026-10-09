import RequestProject.Crystalline.IntrinsicDrinfeldBasisKernelGeometry
import RequestProject.Crystalline.EtaleGraphProductDisjoint

/-! # An actual basis splits the intrinsic étale torsion kernel

The isomorphism is constructed from the literal graph sections, their proved
disjointness, and the intrinsic kernel pullback. It is over the test base; no
split-kernel isomorphism or global rank formula is assumed.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry

theorem subscheme_eqToHom_comp_ι {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I = J) :
    eqToHom (congrArg Scheme.IdealSheafData.subscheme h) ≫ J.subschemeι = I.subschemeι := by
  cases h
  simp

theorem graphProductSplit_over {C S T : Scheme.{u}} (f : C ⟶ S) [IsSeparated f]
    {t : T ⟶ S} {r : ℕ} (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t) :
    graphProductSplit f a ha ≫ ((prodKerGraph f a ha).subschemeι ≫ pullback.snd f t) =
      Sigma.desc (fun _ : Fin r => 𝟙 T) := by
  apply Sigma.hom_ext
  intro i
  simp only [graphProductSplit, Sigma.ι_desc_assoc, Sigma.ι_desc,
    graphProductSection_over]

end AlgebraicGeometry

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]

/-- A genuine intrinsic basis gives a concrete splitting of the actual
base-changed torsion kernel by its `n²` linear-combination sections. -/
theorem IsDrinfeldBasisOver.exists_splitTorsion
    {n : ℕ} [Etale (G.torsion n).hom]
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {P Q : SchemeHomOver t G.hom} (h : G.IsDrinfeldBasisOver n t P Q) :
    ∃ e : (∐ fun _ : Fin (n * n) => T) ≅ pullback (G.torsion n).hom t,
      (e.hom ≫ pullback.snd (G.torsion n).hom t =
        Sigma.desc (fun _ : Fin (n * n) => 𝟙 T)) ∧
      ∀ i, Sigma.ι (fun _ : Fin (n * n) => T) i ≫ e.hom ≫
        pullback.fst (G.torsion n).hom t ≫ G.torsionIncl n =
          G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i := by
  let a := G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
  let ha := G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q
  have heq : prodKerGraph G.hom a ha = G.torsionIdealOver n t :=
    (G.isDrinfeldBasisOver_iff n t P Q).mp h
  haveI : Etale ((G.torsionIdealOver n t).subschemeι ≫ pullback.snd G.hom t) :=
    G.torsionIdealStruct_property (@Etale) n t inferInstance
  haveI : Etale ((prodKerGraph G.hom a ha).subschemeι ≫ pullback.snd G.hom t) := by
    rw [heq]
    infer_instance
  haveI : IsIso (graphProductSplit G.hom a ha) :=
    graphProductSplit_isIso G.hom a ha
      (pairwise_disjoint_graphOver_ranges_of_etale_prodKerGraph G.hom a ha)
  let hpb := G.isPullback_torsionIdealToTorsion n t
  let e := asIso (graphProductSplit G.hom a ha) ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.subscheme heq) ≪≫ hpb.isoPullback
  refine ⟨e, ?_, ?_⟩
  · simp only [e, Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc]
    rw [hpb.isoPullback_hom_snd,
      ← Category.assoc (eqToHom (congrArg Scheme.IdealSheafData.subscheme heq))
        (G.torsionIdealOver n t).subschemeι (pullback.snd G.hom t),
      subscheme_eqToHom_comp_ι heq]
    exact graphProductSplit_over G.hom a ha
  · intro i
    simp only [e, Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc]
    rw [hpb.isoPullback_hom_fst_assoc, G.torsionIdealToTorsion_incl,
      ← Category.assoc (eqToHom (congrArg Scheme.IdealSheafData.subscheme heq))
        (G.torsionIdealOver n t).subschemeι (pullback.fst G.hom t),
      subscheme_eqToHom_comp_ι heq]
    simp only [graphProductSplit, Sigma.ι_desc_assoc,
      graphProductSection_subschemeι_assoc, graphOver_fst, a]

end VasiuICM.CommGroupSchemeOver
