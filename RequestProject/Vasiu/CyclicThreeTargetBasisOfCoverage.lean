import RequestProject.Vasiu.CyclicThreeTargetTorsionLabelDisjoint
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
variable (N : ℕ) [NeZero N] [Etale (G.torsion (3*N)).hom] [Etale (H.torsion N).hom]
variable (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (hb : G.IsDrinfeldBasisOver (3*N) (𝟙 (Spec (CommRingCat.of R))) A B)
variable (hN : 2 ≤ 3*N)
variable (hker : ((schemeHomOverToOverHom A)^N) ≫ φ = 1)
variable (e : (∐ fun _ : Fin 3 => (Spec (CommRingCat.of R))) ≅ pullback φ.left H.one)
variable (he : ∀ i : Fin 3, Sigma.ι (fun _ : Fin 3 => (Spec (CommRingCat.of R))) i ≫ e.hom ≫
  pullback.fst φ.left H.one =
  G.toAnthropicRelativeGroupLaw.basisTupleOver (3*N) (𝟙 (Spec (CommRingCat.of R))) A B
    (DrinfeldIndex.pairEquiv ((N : ZMod (3*N)) * (i.val : ZMod (3*N)), 0)))

include e he in
 theorem cyclicTargetTorsionLabelMap_isIso_of_coverage
    [Surjective (G.cyclicTargetTorsionLabelMap H φ N hN A B hb hker)] :
    IsIso (G.cyclicTargetTorsionLabelMap H φ N hN A B hb hker) := by
  let hU := (G.cyclicImage_generators_torsion H φ N hN A B hb hker).1
  let hV := (G.cyclicImage_generators_torsion H φ N hN A B hb hker).2
  let l := H.torsionLabelLift N (G.cyclicImageFirst H φ A)
    (G.cyclicImageSecond H φ B) hU hV
  letI : ∀ i, IsOpenImmersion (l i) := fun i =>
    H.torsionLabelLift_isOpenImmersion N _ _ hU hV i
  letI : IsOpenImmersion (Sigma.desc l) :=
    isOpenImmersion_sigmaDesc _ _
      (G.cyclicTargetTorsionLabels_disjoint H N φ A B hb e he hU hV)
  letI : IsOpenImmersion (G.cyclicTargetTorsionLabelMap H φ N hN A B hb hker) := by
    change IsOpenImmersion (Sigma.desc l)
    infer_instance
  exact (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩

include e he in
 theorem cyclicTarget_isDrinfeldBasis_of_coverage [IsSeparated H.hom]
    [Surjective (G.cyclicTargetTorsionLabelMap H φ N hN A B hb hker)] :
    H.IsDrinfeldBasisOver N (𝟙 (Spec (CommRingCat.of R)))
      (G.cyclicImageFirst H φ A) (G.cyclicImageSecond H φ B) := by
  letI := G.cyclicTargetTorsionLabelMap_isIso_of_coverage H N φ A B hb hN hker e he
  apply H.isDrinfeldBasisOver_of_labeledKernelIso _ _
    (asIso (G.cyclicTargetTorsionLabelMap H φ N hN A B hb hker))
  intro i
  exact G.cyclicTargetTorsionLabelMap_component H φ N hN A B hb hker i

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicTargetTorsionLabelMap_isIso_of_coverage
#print axioms VasiuICM.CommGroupSchemeOver.cyclicTarget_isDrinfeldBasis_of_coverage
