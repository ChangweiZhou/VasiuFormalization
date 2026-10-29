import RequestProject.Vasiu.IntrinsicBaseChangeSectionCombinations
import RequestProject.Vasiu.IntrinsicTorsionBaseChangeCartesian
import RequestProject.Vasiu.IdentityTestGraphIdealComparison

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.CommGroupSchemeOver
variable {R B : Type u} [CommRing R] [CommRing B]
  (G : CommGroupSchemeOver (Spec (.of R))) [IsSeparated G.hom]
  (g : Spec (.of B) ⟶ Spec (.of R))

theorem baseChange_basisDivisor_identity (n : ℕ)
    (P Q : SchemeHomOver (𝟙 (Spec (.of B))) (G.baseChange g).hom) :
    (G.basisDivisorOver n g (G.baseChangeProjectSection g P)
      (G.baseChangeProjectSection g Q)).comap
        (pullback.fst (G.baseChange g).hom (𝟙 _)) =
      (G.baseChange g).basisDivisorOver n (𝟙 _) P Q := by
  letI : IsSeparated (G.baseChange g).hom := by
    change IsSeparated (pullback.snd G.hom g)
    infer_instance
  let a := (G.baseChange g).toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 _) P Q
  have ha : ∀ i, a i ≫ (G.baseChange g).hom = 𝟙 _ :=
    (G.baseChange g).toAnthropicRelativeGroupLaw.basisTupleOver_over n (𝟙 _) P Q
  have hgraph (i : Fin (n*n)) :
      graphOver G.hom (G.toAnthropicRelativeGroupLaw.basisTupleOver n g
        (G.baseChangeProjectSection g P) (G.baseChangeProjectSection g Q) i)
        (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n g
          (G.baseChangeProjectSection g P) (G.baseChangeProjectSection g Q) i) = a i := by
    apply pullback.hom_ext
    · rw [graphOver_fst]
      exact (G.baseChange_basisTuple_project g n P Q i).symm
    · rw [graphOver_snd]
      exact (ha i).symm
  have hdiv : G.basisDivisorOver n g (G.baseChangeProjectSection g P)
      (G.baseChangeProjectSection g Q) = ∏ i, (a i).ker := by
    change prodKerGraph _ _ _ = _
    rw [prodKerGraph_eq_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hgraph]
  rw [hdiv]
  exact DrinfeldCarrierTransport.identityTest_prodKerGraph (G.baseChange g).hom (n*n) a ha

theorem baseChange_torsionIdeal_identity (n : ℕ) :
    (G.torsionIdealOver n g).comap (pullback.fst (G.baseChange g).hom (𝟙 _)) =
      (G.baseChange g).torsionIdealOver n (𝟙 _) := by
  unfold torsionIdealOver
  rw [G.torsionIncl_ker_comap_baseChange g n]

theorem isDrinfeldBasisOver_actualBaseChange_iff (n : ℕ)
    (P Q : SchemeHomOver (𝟙 (Spec (.of B))) (G.baseChange g).hom) :
    (G.baseChange g).IsDrinfeldBasisOver n (𝟙 _) P Q ↔
      G.IsDrinfeldBasisOver n g (G.baseChangeProjectSection g P)
        (G.baseChangeProjectSection g Q) := by
  rw [(G.baseChange g).isDrinfeldBasisOver_iff,G.isDrinfeldBasisOver_iff,
    ← G.baseChange_basisDivisor_identity g n P Q,← G.baseChange_torsionIdeal_identity g n]
  exact (DrinfeldCarrierTransport.comap_injective_of_isIso
    (pullback.fst (G.baseChange g).hom (𝟙 _))).eq_iff
end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.baseChange_basisDivisor_identity
#print axioms VasiuICM.CommGroupSchemeOver.baseChange_torsionIdeal_identity
#print axioms VasiuICM.CommGroupSchemeOver.isDrinfeldBasisOver_actualBaseChange_iff
