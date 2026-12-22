import RequestProject.Vasiu.CyclicDegreeTargetTorsionLabelDisjoint
import RequestProject.Vasiu.IntrinsicDrinfeldBasisOfLabeledKernelIso

/-! Final scheme-theoretic receiver: the explicit target-label coproduct,
with actual kernel components and actual surjectivity, is the target torsion
scheme and gives the original graph-divisor Drinfeld basis. Surjectivity is
an explicit input here, discharged by the separate actual preimage cover in
the original cyclic-map application. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable (d N : ℕ) [NeZero d] [NeZero N] [Etale (G.torsion (d*N)).hom] [Etale (H.torsion N).hom]
variable (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (hb : G.IsDrinfeldBasisOver (d*N) (𝟙 (Spec (CommRingCat.of R))) A B)
variable (hN : 2 ≤ d*N)
variable (hker : ((schemeHomOverToOverHom A)^N) ≫ φ = 1)
variable (I : Type u) (κ : I → ZMod (d*N))
variable (e : (∐ fun _ : I => (Spec (CommRingCat.of R))) ≅ pullback φ.left H.one)
variable (he : ∀ i : I, Sigma.ι (fun _ : I => (Spec (CommRingCat.of R))) i ≫ e.hom ≫
  pullback.fst φ.left H.one =
  G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 (Spec (CommRingCat.of R))) A B
    (DrinfeldIndex.pairEquiv ((N : ZMod (d*N)) * (κ i), 0)))

include e he in
 theorem cyclicDegreeTargetTorsionLabelMap_isIso_of_coverage
    [Surjective (G.cyclicDegreeTargetTorsionLabelMap H φ d N hN A B hb hker)] :
    IsIso (G.cyclicDegreeTargetTorsionLabelMap H φ d N hN A B hb hker) := by
  let hU := (G.cyclicDegreeImage_generators_torsion H φ d N hN A B hb hker).1
  let hV := (G.cyclicDegreeImage_generators_torsion H φ d N hN A B hb hker).2
  let l := H.torsionLabelLift N (G.cyclicImageFirst H φ A)
    (G.cyclicDegreeImageSecond H d φ B) hU hV
  letI : ∀ i, IsOpenImmersion (l i) := fun i =>
    H.torsionLabelLift_isOpenImmersion N _ _ hU hV i
  letI : IsOpenImmersion (Sigma.desc l) :=
    isOpenImmersion_sigmaDesc _ _
      (G.cyclicDegreeTargetTorsionLabels_disjoint H d N φ A B hb hN I κ e he hU hV)
  letI : IsOpenImmersion (G.cyclicDegreeTargetTorsionLabelMap H φ d N hN A B hb hker) := by
    change IsOpenImmersion (Sigma.desc l)
    infer_instance
  exact (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩

include e he in
 theorem cyclicDegreeTarget_isDrinfeldBasis_of_coverage [IsSeparated H.hom]
    [Surjective (G.cyclicDegreeTargetTorsionLabelMap H φ d N hN A B hb hker)] :
    H.IsDrinfeldBasisOver N (𝟙 (Spec (CommRingCat.of R)))
      (G.cyclicImageFirst H φ A) (G.cyclicDegreeImageSecond H d φ B) := by
  letI := G.cyclicDegreeTargetTorsionLabelMap_isIso_of_coverage H d N φ A B hb hN hker I κ e he
  apply H.isDrinfeldBasisOver_of_labeledKernelIso _ _
    (asIso (G.cyclicDegreeTargetTorsionLabelMap H φ d N hN A B hb hker))
  intro i
  exact G.cyclicDegreeTargetTorsionLabelMap_component H φ d N hN A B hb hker i

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeTargetTorsionLabelMap_isIso_of_coverage
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeTarget_isDrinfeldBasis_of_coverage
