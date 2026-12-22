import RequestProject.Vasiu.NativeTorsionPairBasisLocus
import RequestProject.Vasiu.FiniteEtaleLabelLocusIsoDescent
import RequestProject.Crystalline.IntrinsicDrinfeldBasisSplit

/-! An actual full basis on any test of the native torsion-pair scheme forces
that test into the clopen basis locus. The same literal kernel splitting is
used, with direct/iterated pullbacks compared by their genuine iso. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
  [SmoothOfRelativeDimension 1 G.hom]
  (n : ℕ) [IsFinite (G.torsion n).hom] [Etale (G.torsion n).hom]
  {T : Scheme} (u : T ⟶ G.torsionPair n)

theorem iteratedTorsionPair_hom_ext {Z : Scheme}
    (f g : Z ⟶ pullback (G.torsionPairKernelMap n) u)
    (hf : f ≫ pullback.fst (G.torsionPairKernelMap n) u ≫
        pullback.fst (G.torsion n).hom (G.torsionPairBase n) ≫ G.torsionIncl n =
      g ≫ pullback.fst (G.torsionPairKernelMap n) u ≫
        pullback.fst (G.torsion n).hom (G.torsionPairBase n) ≫ G.torsionIncl n)
    (hs : f ≫ pullback.snd (G.torsionPairKernelMap n) u =
      g ≫ pullback.snd (G.torsionPairKernelMap n) u) : f=g := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · apply (cancel_mono (G.torsionIncl n)).mp
      simpa only [Category.assoc] using! hf
    · change (f ≫ pullback.fst (G.torsionPairKernelMap n) u) ≫
          G.torsionPairKernelMap n =
        (g ≫ pullback.fst (G.torsionPairKernelMap n) u) ≫ G.torsionPairKernelMap n
      simp only [Category.assoc,pullback.condition]
      simpa only [Category.assoc] using! congrArg (fun k => k ≫ u) hs
  · exact hs

theorem torsionPair_range_subset_basisLocus
    (hb : G.IsDrinfeldBasisOver n (u ≫ G.torsionPairBase n)
      (schemeHomOverComp u rfl (G.torsionPairFirst n))
      (schemeHomOverComp u rfl (G.torsionPairSecond n))) :
    Set.range u ⊆ (G.torsionPairBasisLocus n : Set (G.torsionPair n)) := by
  obtain ⟨e,he,hl⟩ := hb.exists_splitTorsion G
  let I := iteratedTargetPullbackIso (G.torsion n).hom (G.torsionPairBase n) u
  have hIf : I.inv ≫ pullback.fst (G.torsionPairKernelMap n) u ≫
      pullback.fst (G.torsion n).hom (G.torsionPairBase n) =
      pullback.fst (G.torsion n).hom (u ≫ G.torsionPairBase n) := by
    rw [← iteratedTargetPullbackIso_hom_fst (G.torsion n).hom (G.torsionPairBase n) u,
      Iso.inv_hom_id_assoc]
  have hIs : I.inv ≫ pullback.snd (G.torsionPairKernelMap n) u =
      pullback.snd (G.torsion n).hom (u ≫ G.torsionPairBase n) := by
    rw [← iteratedTargetPullbackIso_hom_snd (G.torsion n).hom (G.torsionPairBase n) u,
      Iso.inv_hom_id_assoc]
  apply FiniteEtaleSectionLocus.range_subset_labelLocus_of_labeledIso
    (G.torsionPairKernelMap n) (G.torsionPairLabel n) (G.torsionPairLabel_snd n)
    u (e ≪≫ I.symm)
  intro i
  apply G.iteratedTorsionPair_hom_ext n u
  · simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc]
    rw [reassoc_of% hIf,hl i]
    rw [FiniteEtaleSectionLocus.baseChangedLabel_fst_assoc]
    exact (G.torsionPairLabel_restrict n u i).symm
  · simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc]
    rw [hIs,he,Sigma.ι_desc,FiniteEtaleSectionLocus.baseChangedLabel_snd]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.iteratedTorsionPair_hom_ext
#print axioms VasiuICM.CommGroupSchemeOver.torsionPair_range_subset_basisLocus
