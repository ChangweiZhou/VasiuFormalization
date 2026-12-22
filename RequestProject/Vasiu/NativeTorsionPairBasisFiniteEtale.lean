import RequestProject.Vasiu.NativeTorsionPairBasisIdeal
import RequestProject.Vasiu.NativeTorsionPairLocusDescent
import RequestProject.Vasiu.IdealSheafOpenCutIdentification

/-! The constructed native basis cut is the actual clopen labeled-isomorphism
locus. Thus its morphism to the original base is finite étale; no flatness or
étaleness field is supplied for this cut. -/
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

theorem torsionPairBasisIdeal_range_subset :
    Set.range (G.torsionPairBasisIdeal n).subschemeι ⊆
      Set.range (G.torsionPairBasisLocus n).ι := by
  rw [Scheme.Opens.range_ι]
  apply G.torsionPair_range_subset_basisLocus n (G.torsionPairBasisIdeal n).subschemeι
  apply (G.torsionPairBasisIdeal_comap_iff n _).mp
  simpa only [Category.id_comp] using!
    AnthropicBasisRepresentationAux.comap_comp_subschemeι_eq_bot
      (G.torsionPairBasisIdeal n) (𝟙 _)

theorem torsionPairBasisIdeal_comap_locus :
    (G.torsionPairBasisIdeal n).comap (G.torsionPairBasisLocus n).ι=⊥ :=
  (G.torsionPairBasisIdeal_comap_iff n _).mpr (G.torsionPairBasisLocus_basis n)

def torsionPairBasisIdealIsoLocus :
    (G.torsionPairBasisIdeal n).subscheme ≅ (G.torsionPairBasisLocus n).toScheme :=
  idealSheafOpenCutIso (G.torsionPairBasisIdeal n) (G.torsionPairBasisLocus n)
    (G.torsionPairBasisIdeal_range_subset n) (G.torsionPairBasisIdeal_comap_locus n)

theorem torsionPairBasisIdeal_isOpenImmersion :
    IsOpenImmersion (G.torsionPairBasisIdeal n).subschemeι :=
  idealSheafOpenCut_isOpenImmersion (G.torsionPairBasisIdeal n) (G.torsionPairBasisLocus n)
    (G.torsionPairBasisIdeal_range_subset n) (G.torsionPairBasisIdeal_comap_locus n)

theorem torsionPairBasisIdeal_finiteEtale :
    IsFinite ((G.torsionPairBasisIdeal n).subschemeι ≫ G.torsionPairBase n) ∧
    Etale ((G.torsionPairBasisIdeal n).subschemeι ≫ G.torsionPairBase n) := by
  letI : IsOpenImmersion (G.torsionPairBasisIdeal n).subschemeι :=
    G.torsionPairBasisIdeal_isOpenImmersion n
  letI : IsFinite (G.torsionPairBase n) := by
    dsimp only [torsionPairBase]
    infer_instance
  letI : Etale (G.torsionPairBase n) := by
    dsimp only [torsionPairBase]
    infer_instance
  exact ⟨inferInstance,inferInstance⟩

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.torsionPairBasisIdealIsoLocus
#print axioms VasiuICM.CommGroupSchemeOver.torsionPairBasisIdeal_finiteEtale
