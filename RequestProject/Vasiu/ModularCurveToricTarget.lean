import RequestProject.Concrete.AffineGroupDirectProduct
import RequestProject.Concrete.AffineGroupProduct
import RequestProject.Concrete.AffineGroupPoints
import RequestProject.Vasiu.ModularCurveAdjointDatum
import RequestProject.Vasiu.ModularCurveDerivedGroup

/-!
# A distinct modular toric target

This file constructs the first non-cover target candidate on the modular path:
`GL₂ × Gₘ`.  Its maps to the Hodge cover and represented adjoint group are the
actual first projection and its composite with `GL₂ → PGL₂`.  The real Hodge
map pairs the modular Hodge morphism with the trivial central-torus morphism.
-/

namespace VasiuICM
namespace ModularCurveToricTarget

noncomputable def group : AffineGroupHopf ℚ :=
  AffineGroupHopf.directProduct ModularCurveShimura.rationalGroup
    (AffineGroupHopf.multiplicativeGroup ℚ)

noncomputable def toCover :
    AffineGroupHopf.Hom group ModularCurveShimura.rationalGroup :=
  AffineGroupHopf.directProductFst _ _

noncomputable def toTorus :
    AffineGroupHopf.Hom group (AffineGroupHopf.multiplicativeGroup ℚ) :=
  AffineGroupHopf.directProductSnd _ _

noncomputable def toAdjoint :
    AffineGroupHopf.Hom group ModularCurveShimura.adjointGroup :=
  AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient toCover

noncomputable def realGroup : AffineGroupHopf ℝ :=
  AffineGroupHopf.directProduct ModularCurveShimura.realBaseChange
    (AffineGroupHopf.multiplicativeGroup ℝ)

noncomputable def trivialTorusH :
    AffineGroupHopf.Hom DeligneTorus.affineGroup
      (AffineGroupHopf.multiplicativeGroup ℝ) :=
  (Bialgebra.unitBialgHom ℝ DeligneTorus.affineGroup.Coord).comp
    (Bialgebra.counitBialgHom ℝ
      (AffineGroupHopf.multiplicativeGroup ℝ).Coord)

noncomputable def h :
    AffineGroupHopf.Hom DeligneTorus.affineGroup realGroup :=
  AffineGroupHopf.tensorLift ModularCurveShimura.h trivialTorusH

theorem h_projects_to_modular_h :
    AffineGroupHopf.Hom.comp
        (AffineGroupHopf.directProductFst ModularCurveShimura.realBaseChange
          (AffineGroupHopf.multiplicativeGroup ℝ)) h =
      ModularCurveShimura.h := by
  exact AffineGroupHopf.fst_comp_pair _ _ _ _

/-- The candidate is not the already-known cover in disguise: the projection
to `GL₂` has a nontrivial rational fibre supplied by the extra `Gₘ`. -/
theorem exists_distinct_points_same_cover_image :
    ∃ x y : group.Points ℚ,
      x ≠ y ∧
        AffineGroupHopf.Hom.pointsMap (A := ℚ) toCover x =
          AffineGroupHopf.Hom.pointsMap (A := ℚ) toCover y := by
  obtain ⟨t, ht⟩ := AffineGroupPoints.exists_ne_one_points_multiplicativeGroup
  let e := AffineGroupHopf.pointsDirectProductEquiv
    (G := ModularCurveShimura.rationalGroup)
    (H := AffineGroupHopf.multiplicativeGroup ℚ) (A := ℚ)
  let x : group.Points ℚ := e.symm (1, t)
  let y : group.Points ℚ := e.symm (1, 1)
  refine ⟨x, y, ?_, ?_⟩
  · intro hxy
    have heq := congrArg e hxy
    have htorus := congrArg Prod.snd heq
    exact ht (by simpa [x, y] using! htorus)
  · change (e x).1 = (e y).1
    simp [x, y, e]

noncomputable def determinant :
    AffineGroupHopf.Hom group (AffineGroupHopf.multiplicativeGroup ℚ) :=
  AffineGroupHopf.Hom.comp ModularCurveDerived.determinant toCover

/-- The two characters cutting out `SL₂ × {1}` inside `GL₂ × Gₘ`. -/
noncomputable def derivedCharacter :
    AffineGroupHopf.Hom group
      (AffineGroupHopf.directProduct (AffineGroupHopf.multiplicativeGroup ℚ)
        (AffineGroupHopf.multiplicativeGroup ℚ)) :=
  AffineGroupHopf.tensorLift determinant toTorus

/-- The actual common-derived-group candidate `SL₂ × {1}`. -/
noncomputable def derived : group.ClosedSubgroup :=
  AffineGroupHopf.Hom.kernel derivedCharacter

/-! ## The derived image and its actual identification with modular `SL₂` -/

/-- The closed immersion `SL₂ × {1} → GL₂ × Gₘ`.  On coordinate
algebras it is the tensor product of the quotient map defining modular `SL₂`
with evaluation of the extra torus at its identity. -/
noncomputable def coverDerivedEmbedding :
    AffineGroupHopf.Hom ModularCurveDerived.specialLinear.toAffineGroup group :=
  AffineGroupHopf.tensorLift ModularCurveDerived.specialLinear.inclusion
    ((Bialgebra.unitBialgHom ℚ ModularCurveDerived.specialLinear.toAffineGroup.Coord).comp
      (Bialgebra.counitBialgHom ℚ (AffineGroupHopf.multiplicativeGroup ℚ).Coord))

@[simp]
theorem coverDerivedEmbedding_tmul
    (a : ModularCurveShimura.rationalGroup.Coord)
    (b : (AffineGroupHopf.multiplicativeGroup ℚ).Coord) :
    coverDerivedEmbedding (a ⊗ₜ[ℚ] b) =
      ModularCurveDerived.specialLinear.inclusion a *
        algebraMap ℚ ModularCurveDerived.specialLinear.toAffineGroup.Coord
          (Coalgebra.counit (R := ℚ) b) := by
  rfl

/-- The coordinate map of `SL₂ × {1} → GL₂ × Gₘ` is surjective,
so the displayed morphism is an actual closed immersion. -/
theorem coverDerivedEmbedding_surjective :
    Function.Surjective coverDerivedEmbedding := by
  intro q
  obtain ⟨a, rfl⟩ :=
    ModularCurveDerived.specialLinear.ideal.mkAlgHom_surjective q
  refine ⟨a ⊗ₜ[ℚ]
    (1 : (AffineGroupHopf.multiplicativeGroup ℚ).Coord), ?_⟩
  rw [coverDerivedEmbedding_tmul]
  rw [Bialgebra.counit_one, map_one, mul_one]
  exact AffineGroupHopf.ClosedSubgroup.inclusion_apply
    ModularCurveDerived.specialLinear a

/-- The actual target derived subgroup, constructed as the scheme-theoretic
image of the known modular `SL₂` under `s ↦ (s,1)`. -/
noncomputable def derivedImage : group.ClosedSubgroup :=
  ⟨HopfIdeal.kerOfSurjective coverDerivedEmbedding
    coverDerivedEmbedding_surjective⟩

/-- The modular cover derived group is canonically identified with the actual
derived image in the distinct toric target. -/
noncomputable def coverDerivedIdentification :
    AffineGroupHopf.Hom ModularCurveDerived.specialLinear.toAffineGroup
      derivedImage.toAffineGroup :=
  HopfIdeal.quotientKerBialgHom coverDerivedEmbedding
    coverDerivedEmbedding_surjective

theorem coverDerivedIdentification_isIso :
    coverDerivedIdentification.IsIsomorphism := by
  exact (HopfIdeal.quotientKerOfSurjectiveBialgEquiv
    coverDerivedEmbedding coverDerivedEmbedding_surjective).bijective

/-- The canonical identification is the factorization of the actual closed
immersion through its scheme-theoretic image. -/
theorem coverDerivedIdentification_commutes :
    AffineGroupHopf.Hom.comp derivedImage.inclusion coverDerivedIdentification =
      coverDerivedEmbedding := by
  ext a
  rfl

/-! ## The actual `SL₂ → PGL₂` derived isogeny -/

/-- The standard modular derived map `SL₂ → PGL₂`, factored through
the internally fixed whole adjoint derived subgroup.  This is the actual map
on which the classical type-`A₁` central-isogeny theorem is used. -/
noncomputable def standardCoverDerivedToAdjoint :
    AffineGroupHopf.Hom ModularCurveDerived.specialLinear.toAffineGroup
      (AffineGroupHopf.ClosedSubgroup.whole
        ModularCurveShimura.adjointGroup).toAffineGroup :=
  (AffineGroupHopf.ClosedSubgroup.whole
      ModularCurveShimura.adjointGroup).factorMap
    (AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient
      ModularCurveDerived.specialLinear.inclusion)
    (by
      intro a ha
      change a = 0 at ha
      rw [ha, map_zero])

/-- The same map written in the order used by the preabelian transfer carrier:
first embed `SL₂` as `SL₂ × {1}` in the distinct target, then project to
the represented adjoint group. -/
noncomputable def targetCoverDerivedToAdjoint :
    AffineGroupHopf.Hom ModularCurveDerived.specialLinear.toAffineGroup
      (AffineGroupHopf.ClosedSubgroup.whole
        ModularCurveShimura.adjointGroup).toAffineGroup :=
  (AffineGroupHopf.ClosedSubgroup.whole
      ModularCurveShimura.adjointGroup).factorMap
    (AffineGroupHopf.Hom.comp toAdjoint coverDerivedEmbedding)
    (by
      intro a ha
      change a = 0 at ha
      rw [ha, map_zero])

/-- Projection of the constructed closed immersion `s ↦ (s,1)` is the
original inclusion `SL₂ → GL₂`. -/
theorem toCover_comp_coverDerivedEmbedding :
    AffineGroupHopf.Hom.comp toCover coverDerivedEmbedding =
      ModularCurveDerived.specialLinear.inclusion := by
  exact AffineGroupHopf.fst_comp_pair _ _ _ _

/-- The target-ordered derived map is the standard `SL₂ → PGL₂` map.
This is an equality of the constructed represented-group morphisms, not a
caller-provided commuting square. -/
theorem targetCoverDerivedToAdjoint_eq_standard :
    targetCoverDerivedToAdjoint = standardCoverDerivedToAdjoint := by
  apply AffineGroupHopf.Hom.ext
  intro x
  obtain ⟨a, rfl⟩ :=
    (AffineGroupHopf.ClosedSubgroup.whole
      ModularCurveShimura.adjointGroup).ideal.mkAlgHom_surjective x
  change (AffineGroupHopf.Hom.comp toAdjoint coverDerivedEmbedding) a =
    (AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient
      ModularCurveDerived.specialLinear.inclusion) a
  have hcomp : AffineGroupHopf.Hom.comp toAdjoint coverDerivedEmbedding =
      AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient
        ModularCurveDerived.specialLinear.inclusion := by
    unfold toAdjoint
    rw [AffineGroupHopf.Hom.comp_assoc, toCover_comp_coverDerivedEmbedding]
  exact congrArg (fun f => f a) hcomp

/-! ### What of the classical `SL₂ → PGL₂` input is now proved

The retained classical premise below is `IsCentralIsogeny`, which unfolds to
three conditions on the kernel — centrality, finiteness and flatness of its
coordinate algebra — together with fppf surjectivity of the coordinate map.
The first of the four is no longer classical: it is proved here, directly from
the already represented quotient machinery.  `centralIsogeny_of_kernel_finite`
records exactly which facts remain outstanding. -/

/-- **The kernel of the constructed `SL₂ → PGL₂` is central — proved.**

On `A`-points, a point of the kernel maps into the kernel of the represented
adjoint quotient `GL₂ → PGL₂` (the two maps agree by the closed-subgroup
universal property), and that kernel is already proved central in `GL₂`
(`GL2Adjoint.adjointQuotient_kernel_isCentral`, which uses that a matrix with
trivial adjoint action is a scalar).  Since `SL₂(A) → GL₂(A)` is injective, the
commutation descends.  No classical input is used. -/
theorem standardCoverDerivedToAdjoint_kernel_isCentral :
    (AffineGroupHopf.Hom.kernel standardCoverDerivedToAdjoint).IsCentral := by
  intro A _ _ h hh g
  have hfact := AffineGroupHopf.ClosedSubgroup.inclusion_comp_factorMap
    (AffineGroupHopf.ClosedSubgroup.whole ModularCurveShimura.adjointGroup)
    (AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient
      ModularCurveDerived.specialLinear.inclusion)
    (by intro a ha; change a = 0 at ha; rw [ha, map_zero])
  have hker : AffineGroupHopf.Hom.pointsMap (A := A)
      standardCoverDerivedToAdjoint h = 1 :=
    (AffineGroupHopf.Hom.mem_kernel_points_iff standardCoverDerivedToAdjoint h).mp hh
  have hmem : AffineGroupHopf.Hom.pointsMap (A := A)
      ModularCurveDerived.specialLinear.inclusion h ∈
        (AffineGroupHopf.Hom.kernel GL2Adjoint.adjointQuotient).points A := by
    rw [AffineGroupHopf.Hom.mem_kernel_points_iff]
    have hcomp : AffineGroupHopf.Hom.pointsMap (A := A)
        (AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient
          ModularCurveDerived.specialLinear.inclusion) h = 1 := by
      rw [← hfact]
      change AffineGroupHopf.Hom.pointsMap (A := A)
        (AffineGroupHopf.Hom.comp
          (AffineGroupHopf.ClosedSubgroup.whole
            ModularCurveShimura.adjointGroup).inclusion
          standardCoverDerivedToAdjoint) h = 1
      rw [AffineGroupHopf.Hom.pointsMap_comp]
      simp [hker]
    rw [AffineGroupHopf.Hom.pointsMap_comp] at hcomp
    exact hcomp
  apply AffineGroupHopf.ClosedSubgroup.inclusion_pointsMap_injective
    ModularCurveDerived.specialLinear A
  simp only [map_mul]
  exact GL2Adjoint.adjointQuotient_kernel_isCentral A _ hmem _

/-- **SGA 3, Exposé XXII, Proposition 4.2.10 and Remark 4.2.11(a),**
specialized to the standard type-`A₁` root-datum isogeny: the constructed
`SL₂ → PGL₂` morphism is a central isogeny.

This narrow source input is indexed by the already constructed represented
groups and actual morphism.  It contains no target integral model, Shimura
model, normalization, or transfer conclusion. -/
def SGA3StandardSL2AdjointCentralIsogeny : Prop :=
  AffineGroupHopf.Hom.IsCentralIsogeny standardCoverDerivedToAdjoint

/-- The exact central-isogeny supplier consumed by
`CorrectedPreabelianTransferData.coverDerivedToBase_isCentralIsogeny` on the
modular toric-target path.  The only retained input is the preceding exact
classical theorem on the semantically prior standard map. -/
theorem targetCoverDerivedToAdjoint_isCentralIsogeny
    (h : SGA3StandardSL2AdjointCentralIsogeny) :
    AffineGroupHopf.Hom.IsCentralIsogeny targetCoverDerivedToAdjoint := by
  rw [targetCoverDerivedToAdjoint_eq_standard]
  exact h

/-- **The two clauses of the retained `SL₂ → PGL₂` premise beyond centrality and
flatness.**

Centrality of the kernel is proved above, and flatness of the kernel's
coordinate algebra is automatic because `ℚ` is a field, so the premise
`SGA3StandardSL2AdjointCentralIsogeny` follows from precisely two further
facts, neither of which is available in the pinned library.  Both are now
addressed downstream: clause 1 is *proved* in
`RequestProject/Vasiu/ModularCurveSL2KernelCoordFinite.lean`
(`kernelCoord_moduleFinite`), and the finite-presentation half of clause 2 is
*proved* in `RequestProject/Vasiu/ModularCurveSL2FiniteOverAdjoint.lean`
(`coordRingHom_finitePresentation`), so that by
`ModularCurveSL2FiniteOverAdjoint.centralIsogeny_of_faithfullyFlat` the premise
reduced to faithful flatness of `O(PGL₂) → O(SL₂)`.  That last clause is now
also *proved*, in
`RequestProject/Vasiu/ModularCurveSL2FaithfullyFlat.lean`
(`coordRingHom_faithfullyFlat`), so `SGA3StandardSL2AdjointCentralIsogeny`
itself is a theorem
(`ModularCurveSL2FaithfullyFlat.standardSL2AdjointCentralIsogeny`) and is no
longer supplied by any caller.

1. `Module.Finite ℚ` of the coordinate algebra of the constructed kernel — the
   statement that the scheme-theoretic kernel is `μ₂`, i.e. that the ideal
   generated by the image of the augmentation ideal of `PGL₂` in `O(SL₂)` has
   quotient `ℚ[a]/(a²-1)`.  The corresponding *point-level* identification of
   the kernel with `μ₂` is proved in
   `RequestProject/Vasiu/ModularCurveSL2KernelMu2.lean`
   (`mem_kernel_points_iff_mu2`), but that does not by itself give the
   coordinate-algebra presentation;
2. `IsFppfSurjective standardCoverDerivedToAdjoint`, i.e. faithful flatness and
   finite presentation of the coordinate map `O(PGL₂) → O(SL₂)`.  The analogous
   statement for `GL₂ → PGL₂` was proved in this development by an explicit
   two-chart Laurent computation, and is not transportable to `SL₂` (the map
   `O(GL₂) → O(SL₂)` is surjective, not flat, so it cannot be descended
   along); the `SL₂` statement is proved separately in
   `RequestProject/Vasiu/ModularCurveSL2FaithfullyFlat.lean`, by the `μ₂`
   parity dual basis of `O(SL₂)` over the adjoint image. -/
theorem centralIsogeny_of_kernel_finite
    (hfin : Module.Finite ℚ
      (AffineGroupHopf.Hom.kernel standardCoverDerivedToAdjoint).toAffineGroup.Coord)
    (hfppf : standardCoverDerivedToAdjoint.IsFppfSurjective) :
    SGA3StandardSL2AdjointCentralIsogeny :=
  ⟨⟨standardCoverDerivedToAdjoint_kernel_isCentral, hfin, inferInstance⟩, hfppf⟩

end ModularCurveToricTarget
end VasiuICM
