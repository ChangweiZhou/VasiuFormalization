import RequestProject.Vasiu.ActualHodgeMethodI

/-!
# R3 Actual Hodge Method I regression

This fixture isolates the carrier-level R3 edge: the actual Messing extension,
its abelian universal-vector-extension witness, its intrinsic vector kernel,
and the universal-object identification of the Dieudonné carrier.  It does
not assert Frobenius, filtration, connection, or crystalline comparison.
-/

namespace VasiuICM

open CategoryTheory AlgebraicGeometry Limits

universe v

theorem actual_hodge_method_r3_keeps_universal_extension
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) :
    Va3.Dieudonne.Messing.IsUniversalMessingVectorExtension H.messingExtension :=
  H.universalMessing

theorem actual_hodge_method_r3_exposes_vector_kernel
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) :
    IsVectorGroupLocally
      (Va3.Dieudonne.Messing.universalVectorKernel H.abelianScheme
        H.universalVectorExtensionExists) :=
  H.universalVectorKernel_is_vectorGroup

/-- The production Messing total space has the flat and locally finitely
presented geometry needed before descending smoothness of its vector-group
torsor projection. -/
theorem actual_hodge_method_r3_totalSpace_flat_lfp
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) :
    Flat H.messingExtension.E.hom ∧
      LocallyOfFinitePresentation H.messingExtension.E.hom :=
  H.messingTotalSpace_flat_and_locallyOfFinitePresentation

/-- Smoothness of the production Messing torsor projection is a theorem. -/
theorem actual_hodge_method_r3_projection_smooth
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) :
    Smooth H.messingExtension.proj.left :=
  H.universalVectorProjection_smooth

/-- Smooth infinitesimal lifting closes the full Lie sequence of the
production Messing extension; tangent surjectivity is no longer an external
R3 premise. -/
theorem actual_hodge_method_r3_lie_sequence_exact
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) :
    Va3.Dieudonne.Messing.LieOfExtensionExactStatement H.messingExtension :=
  H.messingLieSequence_exact

/-- Hence the production Messing total space is smooth without an additional
projection-smoothness input. -/
theorem actual_hodge_method_r3_totalSpace_smooth
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) :
    Smooth H.messingExtension.E.hom :=
  H.messingTotalSpace_smooth

theorem actual_hodge_method_r3_identifies_dieudonne_carriers
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) :
    Nonempty
      (H.dMessing ≃ₗ[I.data.basePrime.localRing]
        Va3.Dieudonne.Messing.dMessingAbelianUVE H.abelianScheme
          H.universalVectorExtensionExists) :=
  H.dMessing_identifies_with_abelianUVE_carrier

/-- The production Messing Dieudonné carrier is finite free; this no longer
depends on the tangent-surjectivity boundary used by the stronger statement
that `Lie(E)` itself is free. -/
theorem actual_hodge_method_r3_dMessing_is_freeFinite
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) :
    Va3.Dieudonne.Messing.DMessingFreeFiniteStatement H.messingExtension :=
  H.dMessing_freeFinite

/-- The intrinsic Lie algebra of the production Messing extension is also
finite free from the existing geometric data. -/
theorem actual_hodge_method_r3_lieMessing_is_freeFinite
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) :
    letI : Module (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          H.messingExtension.E) := Va3.Lie.LieTangent.instModule
    Module.Free (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          H.messingExtension.E) ∧
      Module.Finite (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          H.messingExtension.E) :=
  H.lieMessing_freeFinite

theorem actual_hodge_method_r3_stage_base_change_is_actual_pullback
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I)
    {T : Scheme} (g : T ⟶
      Spec (CommRingCat.of I.data.basePrime.localRing)) (n : ℕ) :
    Nonempty
      (((H.baseChangedPDivisibleGroup g).stage n).carrier ≅
        Limits.pullback ((H.pDivisibleGroup.stage n).hom) g) :=
  ⟨H.baseChangedPDivisibleGroup_stageIso g n⟩

theorem actual_hodge_method_r3_exposes_actual_lie_base_change_map
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I)
    {R' : CommRingCat}
    (phi : CommRingCat.of I.data.basePrime.localRing ⟶ R') :
    letI : Module (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent
          (CommRingCat.of I.data.basePrime.localRing)
          (Va3.Dieudonne.Messing.universalVectorExtension
            H.abelianScheme H.universalVectorExtensionExists).E) :=
      Va3.Lie.LieTangent.instModule
    Nonempty
      (Va3.Lie.LieTangent
          (CommRingCat.of I.data.basePrime.localRing)
          (Va3.Dieudonne.Messing.universalVectorExtension
            H.abelianScheme H.universalVectorExtensionExists).E
        →ₛₗ[CommRingCat.Hom.hom phi]
      Va3.Lie.LieTangent R'
        (((Va3.Dieudonne.Messing.universalVectorExtension
            H.abelianScheme H.universalVectorExtensionExists).E).baseChange
          (Spec.map phi))) := by
  exact ⟨Va3.Lie.lieTangentBaseChange phi
    (Va3.Dieudonne.Messing.universalVectorExtension
      H.abelianScheme H.universalVectorExtensionExists).E⟩

theorem actual_hodge_method_r3_dMessing_base_change_of_named_inputs
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I)
    {R' : CommRingCat} [IsLocalRing R']
    (phi : CommRingCat.of I.data.basePrime.localRing ⟶ R')
    (h' : Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists
      (H.abelianScheme.baseChange (Spec.map phi)))
    (hE : Va3.Dieudonne.Messing.UniversalVectorExtensionBaseChangeStatement
      phi H.abelianScheme H.universalVectorExtensionExists h') :
    letI : Algebra I.data.basePrime.localRing R' :=
      (CommRingCat.Hom.hom phi).toAlgebra
    Nonempty
      (TensorProduct I.data.basePrime.localRing R'
        (Va3.Dieudonne.Messing.dMessingAbelianUVE H.abelianScheme
          H.universalVectorExtensionExists)
        ≃ₗ[R']
        Va3.Dieudonne.Messing.dMessingAbelianUVE
          (H.abelianScheme.baseChange (Spec.map phi)) h') := by
  exact H.dMessing_baseChange_of_universalComparison phi h' hE

end VasiuICM
