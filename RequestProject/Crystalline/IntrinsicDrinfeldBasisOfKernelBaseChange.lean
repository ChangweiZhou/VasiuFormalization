import RequestProject.Crystalline.IntrinsicDrinfeldBasisOfGlobalSections

/-! # A split base-changed intrinsic kernel gives the genuine divisor basis

This criterion uses any actual pullback presentation of the intrinsic kernel.
It applies to geometric coefficient fibres while preserving the original group
scheme and the original graph-product ideal definition.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]

theorem isDrinfeldBasisOver_of_kernel_baseChange
    (n : ℕ) [Etale (G.torsion n).hom]
    {T X : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (c : X ⟶ (G.torsion n).carrier) (p : X ⟶ T)
    (H : IsPullback c p (G.torsion n).hom t)
    (P Q : SchemeHomOver t G.hom)
    (k : Fin (n * n) → (T ⟶ X))
    (hk : ∀ i, k i ≫ p = 𝟙 T)
    (hcomb : ∀ i, k i ≫ c ≫ G.torsionIncl n =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i)
    (hdisj : Pairwise fun i j => Disjoint (Set.range (k i)) (Set.range (k j)))
    (hcover : ∀ x : X, ∃ i y, k i y = x) :
    G.IsDrinfeldBasisOver n t P Q := by
  let I := G.torsionIdealOver n t
  let HI := G.isPullback_torsionIdealToTorsion n t
  let e : X ≅ I.subscheme := H.isoPullback ≪≫ HI.isoPullback.symm
  have hec : e.hom ≫ G.torsionIdealToTorsion n t = c := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      IsPullback.isoPullback_inv_fst, IsPullback.isoPullback_hom_fst]
  have hep : e.hom ≫ I.subschemeι ≫ pullback.snd G.hom t = p := by
    change (H.isoPullback.hom ≫ HI.isoPullback.inv) ≫
      (I.subschemeι ≫ pullback.snd G.hom t) = p
    rw [Category.assoc, HI.isoPullback_inv_snd, H.isoPullback_hom_snd]
  let a := G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
  let ha := G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q
  have hfac (i : Fin (n * n)) : (k i ≫ e.hom) ≫ I.subschemeι =
      graphOver G.hom (a i) (ha i) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, ← G.torsionIdealToTorsion_incl,
        ← Category.assoc e.hom, hec, graphOver_fst]
      exact hcomb i
    · rw [Category.assoc, Category.assoc, hep, graphOver_snd]
      exact hk i
  have hinj : Function.Injective (fun x => I.subschemeι (e.hom x)) :=
    I.subschemeι.isClosedEmbedding.injective.comp e.hom.isOpenEmbedding.injective
  have heval (i : Fin (n * n)) (y : T) :
      I.subschemeι (e.hom (k i y)) = graphOver G.hom (a i) (ha i) y := by
    simpa only [Scheme.Hom.comp_apply] using!
      congrArg (fun q : T ⟶ pullback G.hom t => q y) (hfac i)
  haveI : Etale (I.subschemeι ≫ pullback.snd G.hom t) :=
    G.torsionIdealStruct_property (@Etale) n t inferInstance
  apply (G.isDrinfeldBasisOver_iff n t P Q).mpr
  apply prodKerGraph_eq_of_etale_graph_cover G.hom a ha I (fun i => k i ≫ e.hom) hfac
  · intro i j hij
    apply Set.disjoint_iff_forall_ne.mpr
    rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ hh
    have hb : k i y = k j z := hinj ((heval i y).trans (hh.trans (heval j z).symm))
    exact (Set.disjoint_iff_forall_ne.mp (hdisj hij)) ⟨y, rfl⟩ ⟨z, rfl⟩ hb
  · intro x
    obtain ⟨i, y, hy⟩ := hcover (e.inv x)
    refine ⟨i, y, ?_⟩
    rw [← heval, hy]
    exact congrArg I.subschemeι
      (congrArg (fun q : I.subscheme ⟶ I.subscheme => q x) e.inv_hom_id)

end VasiuICM.CommGroupSchemeOver
