import RequestProject.Crystalline.IntrinsicDrinfeldPairSections

/-! # Literal base change of the universal torsion combinations

The universal kernel over the torsion-pair scheme, pulled back to any test
scheme, is identified with the actual intrinsic kernel ideal on that test.
The canonical sections are carried to precisely the pulled-back graph tuple.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
variable (n : ℕ) {T : Scheme.{u}} (v : T ⟶ G.torsionPairCarrier n)

def torsionPairKernelPullbackSection (i : Fin (n * n)) :
    T ⟶ pullback (G.torsionPairKernelStruct n) v :=
  pullback.lift (v ≫ G.torsionPairKernelSection n i) (𝟙 T)
    (by rw [Category.assoc, G.torsionPairKernelSection_over, Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)] theorem torsionPairKernelPullbackSection_fst (i : Fin (n * n)) :
    G.torsionPairKernelPullbackSection n v i ≫ pullback.fst (G.torsionPairKernelStruct n) v =
      v ≫ G.torsionPairKernelSection n i := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem torsionPairKernelPullbackSection_snd (i : Fin (n * n)) :
    G.torsionPairKernelPullbackSection n v i ≫ pullback.snd (G.torsionPairKernelStruct n) v =
      𝟙 T := pullback.lift_snd _ _ _

theorem isPullback_torsionPairKernelPullback :
    IsPullback (pullback.fst (G.torsionPairKernelStruct n) v ≫
      G.torsionIdealToTorsion n (G.torsionPairStruct n))
      (pullback.snd (G.torsionPairKernelStruct n) v) (G.torsion n).hom
      (v ≫ G.torsionPairStruct n) :=
  (IsPullback.of_hasPullback (G.torsionPairKernelStruct n) v).paste_horiz
    (G.isPullback_torsionIdealToTorsion n (G.torsionPairStruct n))

def torsionPairKernelPullbackIso :
    pullback (G.torsionPairKernelStruct n) v ≅
      (G.torsionIdealOver n (v ≫ G.torsionPairStruct n)).subscheme :=
  (G.isPullback_torsionPairKernelPullback n v).isoPullback ≪≫
    (G.isPullback_torsionIdealToTorsion n (v ≫ G.torsionPairStruct n)).isoPullback.symm

@[reassoc] theorem torsionPairKernelPullbackIso_hom_torsion :
    (G.torsionPairKernelPullbackIso n v).hom ≫
      G.torsionIdealToTorsion n (v ≫ G.torsionPairStruct n) =
      pullback.fst (G.torsionPairKernelStruct n) v ≫
        G.torsionIdealToTorsion n (G.torsionPairStruct n) := by
  simp only [torsionPairKernelPullbackIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    IsPullback.isoPullback_inv_fst, IsPullback.isoPullback_hom_fst]

@[reassoc] theorem torsionPairKernelPullbackIso_hom_struct :
    (G.torsionPairKernelPullbackIso n v).hom ≫
      ((G.torsionIdealOver n (v ≫ G.torsionPairStruct n)).subschemeι ≫
        pullback.snd G.hom (v ≫ G.torsionPairStruct n)) =
      pullback.snd (G.torsionPairKernelStruct n) v := by
  simp only [torsionPairKernelPullbackIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    IsPullback.isoPullback_inv_snd, IsPullback.isoPullback_hom_snd]

theorem torsionPairCombination_baseChange (i : Fin (n * n)) :
    v ≫ (G.torsionPairCombination n i).1 =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n (v ≫ G.torsionPairStruct n)
        (schemeHomOverComp v rfl (G.torsionPairLeft n))
        (schemeHomOverComp v rfl (G.torsionPairRight n)) i := by
  unfold torsionPairCombination RelativeGroupLaw.basisTupleOver RelativeGroupLaw.linCombOver
  rw [← schemeHomOverComp_coe v rfl, RelativeGroupLaw.mul_natural,
    RelativeGroupLaw.nsmul_natural, RelativeGroupLaw.nsmul_natural]

/-- The base-changed universal section is the literal graph of the pulled-back combination. -/
theorem torsionPairKernelPullbackSection_graph (i : Fin (n * n)) :
    (G.torsionPairKernelPullbackSection n v i ≫ (G.torsionPairKernelPullbackIso n v).hom) ≫
        (G.torsionIdealOver n (v ≫ G.torsionPairStruct n)).subschemeι =
      graphOver G.hom
        (G.toAnthropicRelativeGroupLaw.basisTupleOver n (v ≫ G.torsionPairStruct n)
          (schemeHomOverComp v rfl (G.torsionPairLeft n))
          (schemeHomOverComp v rfl (G.torsionPairRight n)) i)
        (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n (v ≫ G.torsionPairStruct n)
          (schemeHomOverComp v rfl (G.torsionPairLeft n))
          (schemeHomOverComp v rfl (G.torsionPairRight n)) i) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, graphOver_fst]
    rw [← G.torsionIdealToTorsion_incl, G.torsionPairKernelPullbackIso_hom_torsion_assoc,
      G.torsionPairKernelPullbackSection_fst_assoc, G.torsionIdealToTorsion_incl,
      ← Category.assoc (G.torsionPairKernelSection n i),
      G.torsionPairKernelSection_graph, graphOver_fst, G.torsionPairCombination_baseChange]
  · simp only [Category.assoc, graphOver_snd]
    rw [G.torsionPairKernelPullbackIso_hom_struct, G.torsionPairKernelPullbackSection_snd]

end VasiuICM.CommGroupSchemeOver
