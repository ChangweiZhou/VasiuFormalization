import RequestProject.Crystalline.IntrinsicDrinfeldBasisCoverCriterion
import RequestProject.Crystalline.EtaleSectionBasisBaseChange
import RequestProject.Crystalline.ClosedIdealOpenLocus

/-! # The genuine intrinsic basis scheme is finite étale

The exact basis ideal cuts out the constructed clopen disjoint-cover locus in
the actual torsion-pair scheme. This identifies the original closed representer
with that locus on every test scheme, without a rank or nonemptiness premise.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
variable [SmoothOfRelativeDimension 1 G.hom] (n : ℕ)
variable [IsFinite (G.torsion n).hom] [Etale (G.torsion n).hom]

/-- The actual clopen locus where the universal torsion combinations are a basis. -/
def intrinsicBasisLocus : (G.torsionPairCarrier n).Opens :=
  sectionBasisLocus (G.torsionPairKernelStruct n) (G.torsionPairKernelSection n)
    (G.torsionPairKernelSection_over n)

theorem intrinsicBasisLocus_isClopen :
    IsClopen (G.intrinsicBasisLocus n : Set (G.torsionPairCarrier n)) :=
  isClopen_sectionBasisLocus _ _ _

/-- The literal ideal and the constructed open have the same factorization criterion. -/
theorem torsionPairBasisIdeal_comap_eq_bot_iff_range {T : Scheme.{u}}
    (v : T ⟶ G.torsionPairCarrier n) :
    (G.torsionPairBasisIdeal n).comap v = ⊥ ↔
      Set.range v ⊆ (G.intrinsicBasisLocus n : Set (G.torsionPairCarrier n)) := by
  rw [G.torsionPairBasisIdeal_comap_eq_bot_iff_disjoint_cover n v]
  change _ ↔ Set.range v ⊆
    (sectionBasisLocus (G.torsionPairKernelStruct n) (G.torsionPairKernelSection n)
      (G.torsionPairKernelSection_over n) : Set (G.torsionPairCarrier n))
  rw [range_subset_sectionBasisLocus_iff_disjoint_cover]
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_comm

/-- Isomorphism over the original torsion-pair scheme, not a replacement functor. -/
def intrinsicBasisSchemeIsoLocus :
    G.intrinsicBasisScheme n ≅ (G.intrinsicBasisLocus n).toScheme :=
  subschemeIsoOpenOfComapIffRange (G.torsionPairBasisIdeal n) (G.intrinsicBasisLocus n)
    (G.torsionPairBasisIdeal_comap_eq_bot_iff_range n)

@[reassoc (attr := simp)] theorem intrinsicBasisSchemeIsoLocus_hom_incl :
    (G.intrinsicBasisSchemeIsoLocus n).hom ≫ (G.intrinsicBasisLocus n).ι =
      G.intrinsicBasisSchemeIncl n :=
  subschemeIsoOpenOfComapIffRange_hom_ι _ _ _

instance intrinsicBasisSchemeIncl_open : IsOpenImmersion (G.intrinsicBasisSchemeIncl n) :=
  isOpenImmersion_subschemeι_of_comap_iff_range (G.torsionPairBasisIdeal n)
    (G.intrinsicBasisLocus n) (G.torsionPairBasisIdeal_comap_eq_bot_iff_range n)

/-- The genuine full-level scheme is finite étale over the original coefficient base. -/
instance intrinsicBasisScheme_etale :
    Etale (G.intrinsicBasisSchemeIncl n ≫ G.torsionPairStruct n) := inferInstance

instance intrinsicBasisScheme_flat :
    Flat (G.intrinsicBasisSchemeIncl n ≫ G.torsionPairStruct n) := inferInstance

end VasiuICM.CommGroupSchemeOver
