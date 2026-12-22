import RequestProject.Vasiu.NativeTorsionPairLabels
import RequestProject.Vasiu.FiniteEtaleLabelLocusIso
import RequestProject.Vasiu.IntrinsicDrinfeldBasisOfLabeledSplit
import RequestProject.Vasiu.IteratedTargetPullbackIso

/-! The actual clopen full-basis locus of the native torsion-pair scheme,
with its original tautological sections and a proved full graph-divisor basis.
This is universe zero, as used by the actual universal coordinate algebra. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
  (n : ℕ) [IsFinite (G.torsion n).hom] [Etale (G.torsion n).hom]

abbrev torsionPairKernelMap := pullback.snd (G.torsion n).hom (G.torsionPairBase n)

def torsionPairBasisLocus : (G.torsionPair n).Opens :=
  FiniteEtaleSectionLocus.labelLocus (G.torsionPairKernelMap n)
    (G.torsionPairLabel n) (G.torsionPairLabel_snd n)

theorem torsionPairBasisLocus_isClopen :
    IsClopen (G.torsionPairBasisLocus n : Set (G.torsionPair n)) :=
  FiniteEtaleSectionLocus.labelLocus_isClopen (G.torsionPairKernelMap n)
    (G.torsionPairLabel n) (G.torsionPairLabel_snd n)

def torsionPairBasisLocusSplit :
    (∐ fun _ : Fin (n*n) => (G.torsionPairBasisLocus n).toScheme) ≅
      pullback (G.torsion n).hom ((G.torsionPairBasisLocus n).ι ≫ G.torsionPairBase n) :=
  FiniteEtaleSectionLocus.labelLocusIso (G.torsionPairKernelMap n)
    (G.torsionPairLabel n) (G.torsionPairLabel_snd n) ≪≫
    iteratedTargetPullbackIso (G.torsion n).hom (G.torsionPairBase n)
      (G.torsionPairBasisLocus n).ι

theorem torsionPairBasisLocusSplit_over :
    (G.torsionPairBasisLocusSplit n).hom ≫
      pullback.snd (G.torsion n).hom ((G.torsionPairBasisLocus n).ι ≫ G.torsionPairBase n) =
      Sigma.desc (fun _ : Fin (n*n) => 𝟙 (G.torsionPairBasisLocus n).toScheme) := by
  apply Sigma.hom_ext
  intro i
  simp only [torsionPairBasisLocusSplit,Iso.trans_hom,Category.assoc,
    iteratedTargetPullbackIso_hom_snd,Sigma.ι_desc]
  have hc := congrArg (fun f => f ≫ pullback.snd (G.torsionPairKernelMap n)
      (G.torsionPairBasisLocus n).ι)
    (FiniteEtaleSectionLocus.labelLocusIso_component (G.torsionPairKernelMap n)
      (G.torsionPairLabel n) (G.torsionPairLabel_snd n) i)
  simpa only [Category.assoc] using! hc.trans
    (FiniteEtaleSectionLocus.labelLocusSection_snd (G.torsionPairKernelMap n)
      (G.torsionPairLabel n) (G.torsionPairLabel_snd n) i)

theorem torsionPairBasisLocusSplit_incl (i : Fin (n*n)) :
    Sigma.ι (fun _ : Fin (n*n) => (G.torsionPairBasisLocus n).toScheme) i ≫
      (G.torsionPairBasisLocusSplit n).hom ≫
      pullback.fst (G.torsion n).hom ((G.torsionPairBasisLocus n).ι ≫ G.torsionPairBase n) ≫
      G.torsionIncl n =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n
        ((G.torsionPairBasisLocus n).ι ≫ G.torsionPairBase n)
        (schemeHomOverComp (G.torsionPairBasisLocus n).ι rfl (G.torsionPairFirst n))
        (schemeHomOverComp (G.torsionPairBasisLocus n).ι rfl (G.torsionPairSecond n)) i := by
  simp only [torsionPairBasisLocusSplit,Iso.trans_hom,Category.assoc,
    iteratedTargetPullbackIso_hom_fst_assoc]
  have hc := congrArg (fun f => f ≫ pullback.fst (G.torsionPairKernelMap n)
      (G.torsionPairBasisLocus n).ι ≫
      pullback.fst (G.torsion n).hom (G.torsionPairBase n) ≫ G.torsionIncl n)
    (FiniteEtaleSectionLocus.labelLocusIso_component (G.torsionPairKernelMap n)
      (G.torsionPairLabel n) (G.torsionPairLabel_snd n) i)
  have hf := congrArg (fun f => f ≫
      pullback.fst (G.torsion n).hom (G.torsionPairBase n) ≫ G.torsionIncl n)
    (FiniteEtaleSectionLocus.labelLocusSection_fst (G.torsionPairKernelMap n)
      (G.torsionPairLabel n) (G.torsionPairLabel_snd n) i)
  simp only [Category.assoc] at hc hf
  exact hc.trans (hf.trans (G.torsionPairLabel_restrict n (G.torsionPairBasisLocus n).ι i))

theorem torsionPairBasisLocus_basis : G.IsDrinfeldBasisOver n
    ((G.torsionPairBasisLocus n).ι ≫ G.torsionPairBase n)
    (schemeHomOverComp (G.torsionPairBasisLocus n).ι rfl (G.torsionPairFirst n))
    (schemeHomOverComp (G.torsionPairBasisLocus n).ι rfl (G.torsionPairSecond n)) :=
  G.isDrinfeldBasisOver_of_labeledSplit _ _ _ (G.torsionPairBasisLocusSplit n)
    (G.torsionPairBasisLocusSplit_over n) (G.torsionPairBasisLocusSplit_incl n)

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.torsionPairBasisLocus_isClopen
#print axioms VasiuICM.CommGroupSchemeOver.torsionPairBasisLocusSplit
#print axioms VasiuICM.CommGroupSchemeOver.torsionPairBasisLocus_basis
