import RequestProject.Vasiu.TargetMSpine
import RequestProject.Crystalline.MessingDieudonneCarrier
import RequestProject.Crystalline.AbelianPDivisibleGroup
import RequestProject.Crystalline.AbelianBaseChange
import RequestProject.Crystalline.AbelianUniversalVectorExtension
import RequestProject.Crystalline.AbelianExtVecH1ProjectiveModule
import RequestProject.Crystalline.AbelianConstancyProperFieldBase
import RequestProject.Crystalline.LieTangentAffineComparison
import RequestProject.Crystalline.LieChartBaseChange
import RequestProject.Crystalline.VectorGroupFlatCover
import RequestProject.Crystalline.VectorExtensionUnderlyingTorsor

/-!
# Actual Hodge Method I carrier at the Target-M base

This is the R3 carrier seam.  It connects an actual abelian scheme over the
actual local base carried by `TargetMSpine` to an actual Messing vector
extension and its intrinsic Dieudonné carrier.  It deliberately does not
pretend that Frobenius, filtration, connection, or crystalline comparison are
already available.
-/

namespace VasiuICM

open CategoryTheory AlgebraicGeometry
open scoped MonObj

noncomputable section

universe v

structure ActualHodgeMethodICarrier
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}} {E : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} D.toBoundary}
    (I : ActualTargetMSpineInput p hp D E B) where
  abelianScheme :
    AbelianSchemeCore (Spec (CommRingCat.of I.data.basePrime.localRing))
  /-- The sharp `[p]` isogeny input needed to form the actual Barsotti--Tate
  tower; it is not inferred from the abelian-scheme carrier. -/
  isogenyTheorem : abelianScheme.IsogenyTheorem p
  messingExtension :
    Va3.Dieudonne.Messing.MessingVectorExtension abelianScheme.toCommGroupSchemeOver
  /-- Universality of the Messing extension, the source's actual `E(A)`. -/
  universalMessing :
    Va3.Dieudonne.Messing.IsUniversalMessingVectorExtension messingExtension

namespace ActualHodgeMethodICarrier

variable {p : ℕ} {hp : p.Prime}
  {D : ActualShimuraDatum.{v}} {E : GoodEmbeddingBoundary.{v}}
  {B : ModelGeometryBoundary.{v} D.toBoundary}
  {I : ActualTargetMSpineInput p hp D E B}

/-- The actual source-facing Dieudonné carrier `Lie(E)^∨`. -/
abbrev dMessing (H : ActualHodgeMethodICarrier I) : Type _ :=
  Va3.Dieudonne.Messing.dMessing H.messingExtension

/-! The carrier's supplied universal extension is also the actual abelian
universal-vector-extension existence witness.  This is a repackaging of the
same source object, not a second existence assumption. -/
noncomputable def universalVectorExtensionExists
    (H : ActualHodgeMethodICarrier I) :
    Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists
      H.abelianScheme :=
  ⟨H.messingExtension, H.universalMessing⟩

theorem universalVectorKernel_is_vectorGroup
    (H : ActualHodgeMethodICarrier I) :
    IsVectorGroupLocally
      (Va3.Dieudonne.Messing.universalVectorKernel H.abelianScheme
        H.universalVectorExtensionExists) :=
  Va3.Dieudonne.Messing.isVectorGroupLocally_universalVectorKernel
    H.abelianScheme H.universalVectorExtensionExists

/-- The actual universal-extension kernel is smooth over the Target-M base.
This follows from its source-correct finite locally free vector-group
structure, without choosing a global basis. -/
theorem universalVectorKernel_smooth
    (H : ActualHodgeMethodICarrier I) :
    Smooth H.messingExtension.ker.hom :=
  H.messingExtension.ker_smooth

/-- After pullback along the actual fppf projection, the universal vector
extension is a smooth morphism.  This is the torsor-local calculation on the
production object used immediately below to deduce smoothness of the
projection itself by fppf descent. -/
theorem universalVectorProjection_smooth_after_selfPullback
    (H : ActualHodgeMethodICarrier I) :
    Smooth (Limits.pullback.snd H.messingExtension.proj
      H.messingExtension.proj).left :=
  H.messingExtension.smooth_selfPullback_snd

/-- The actual Messing torsor projection is smooth.  Its self-pullback is the
projection from the product with the smooth vector kernel, and smoothness
descends along the fppf torsor cover itself. -/
theorem universalVectorProjection_smooth
    (H : ActualHodgeMethodICarrier I) :
    Smooth H.messingExtension.proj.left :=
  H.messingExtension.proj_smooth

/-- **The Lie sequence of the production Messing extension is short exact.**
The actual torsor projection is smooth, so every tangent vector of the
abelian quotient lifts through it over the dual numbers.  Together with the
categorical kernel property this gives

`0 → Lie(ker E) → Lie(E) → Lie(A) → 0`

with no caller-supplied tangent-surjectivity premise. -/
theorem messingLieSequence_exact
    (H : ActualHodgeMethodICarrier I) :
    Va3.Dieudonne.Messing.LieOfExtensionExactStatement H.messingExtension :=
  Va3.Dieudonne.Messing.lieOfExtensionExact H.messingExtension

/-- **The production Hodge short exact sequence on the intrinsic Messing
carrier.**  Dualizing the exact Lie sequence gives

`0 → ω_A → D_Messing(A) → Lie(ker E(A))ᵛ → 0`.

Projectivity of `Lie(A)` is obtained from a smooth affine identity chart of
the actual abelian scheme, so no Lie-exactness or projectivity hypothesis is
left to the caller. -/
theorem intrinsicDualLieSequence
    (H : ActualHodgeMethodICarrier I) :
    letI : Module (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          H.abelianScheme.toCommGroupSchemeOver) := Va3.Lie.LieTangent.instModule
    letI : Module (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          H.messingExtension.E) := Va3.Lie.LieTangent.instModule
    letI : Module (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          H.messingExtension.ker) := Va3.Lie.LieTangent.instModule
    ∃ (inj : Va3.Lie.omegaTangent
          (CommRingCat.of I.data.basePrime.localRing)
          H.abelianScheme.toCommGroupSchemeOver →ₗ[I.data.basePrime.localRing]
        H.dMessing)
      (pr : H.dMessing →ₗ[I.data.basePrime.localRing]
        Module.Dual I.data.basePrime.localRing
          (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
            H.messingExtension.ker)),
      Function.Injective inj ∧ Function.Exact inj pr ∧ Function.Surjective pr := by
  letI : Module (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.abelianScheme.toCommGroupSchemeOver) := Va3.Lie.LieTangent.instModule
  letI : Module (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.E) := Va3.Lie.LieTangent.instModule
  letI : Module (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.ker) := Va3.Lie.LieTangent.instModule
  letI : Module.Projective (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.abelianScheme.toCommGroupSchemeOver) := by
    obtain ⟨U, hUaff, hUone⟩ :=
      Va3.Lie.LieTangent.exists_affineOpen_identitySection
        (R := CommRingCat.of I.data.basePrime.localRing)
        (G := H.abelianScheme.toCommGroupSchemeOver)
    exact Va3.Lie.AffineIdentityChart.lieTangent_projective U hUone hUaff
  obtain ⟨hinj, hexact, hsurj⟩ :=
    Va3.Dieudonne.Messing.dual_shortExact_of_lieExact
      H.messingExtension H.messingLieSequence_exact
  exact ⟨(Va3.Lie.lieTangentMap H.messingExtension.proj).dualMap,
    (Va3.Lie.lieTangentMap H.messingExtension.incl).dualMap,
    hinj, hexact, hsurj⟩

/-- The production Messing total space is smooth over the Target-M base. -/
theorem messingTotalSpace_smooth
    (H : ActualHodgeMethodICarrier I) :
    Smooth H.messingExtension.E.hom := by
  letI : Smooth H.messingExtension.proj.left := H.universalVectorProjection_smooth
  exact H.messingExtension.totalSpace_smooth

/-- An affine identity chart of the actual total space has canonical Lie
dualization under every scalar extension.  Hence no additional
finite-free/dual-commutation hypothesis remains between smoothness descent
and the geometric conormal comparison. -/
theorem exists_messingIdentityChart_lieDual_baseChange
    (H : ActualHodgeMethodICarrier I)
    (T : Type) [CommRing T] [Algebra I.data.basePrime.localRing T] :
    ∃ U : H.messingExtension.E.carrier.Opens,
      IsAffineOpen U ∧
        ∃ hUone : H.messingExtension.E.one ⁻¹ᵁ U = ⊤,
          IsBaseChange T
            (Va3.Lie.AugmentedAlgebra.lieAlgBaseChangeToDualTensor T
              (Va3.Lie.AffineIdentityChart.coordAug
                (R := CommRingCat.of I.data.basePrime.localRing)
                (G := H.messingExtension.E) U hUone)) := by
  letI : Smooth H.messingExtension.proj.left := H.universalVectorProjection_smooth
  letI : Smooth H.messingExtension.E.hom := H.messingTotalSpace_smooth
  obtain ⟨U, hUaff, hUone⟩ :=
    Va3.Lie.LieTangent.exists_affineOpen_identitySection
      (R := CommRingCat.of I.data.basePrime.localRing)
      (G := H.messingExtension.E)
  refine ⟨U, hUaff, hUone, ?_⟩
  exact Va3.Lie.AffineIdentityChart.lieAlgBaseChangeToDualTensor_isBaseChange
    U hUone hUaff T

/-- The conormal module at the identity of every affine identity chart of the
production Messing total space commutes with arbitrary scalar extension of
the Target-M base.  This needs no smoothness input at all, so it is available
before the torsor smoothness descent. -/
theorem exists_messingIdentityChart_omega_baseChange
    (H : ActualHodgeMethodICarrier I)
    (T : Type) [CommRing T] [Algebra I.data.basePrime.localRing T] :
    ∃ U : H.messingExtension.E.carrier.Opens,
      IsAffineOpen U ∧
        ∃ hUone : H.messingExtension.E.one ⁻¹ᵁ U = ⊤,
          IsBaseChange T
            (Va3.Lie.AugmentedAlgebra.omegaBaseChangeMap
              (Va3.Lie.AffineIdentityChart.coordAug
                (R := CommRingCat.of I.data.basePrime.localRing)
                (G := H.messingExtension.E) U hUone) T) := by
  obtain ⟨U, hUaff, hUone⟩ :=
    Va3.Lie.LieTangent.exists_affineOpen_identitySection
      (R := CommRingCat.of I.data.basePrime.localRing)
      (G := H.messingExtension.E)
  exact ⟨U, hUaff, hUone,
    Va3.Lie.AffineIdentityChart.omegaBaseChangeMap_isBaseChange U hUone T⟩

/-- An affine identity chart of the actual total space has **full** Lie base change,
not merely the dualization half: the canonical comparison exhibits the Lie
algebra of the scalar-extended chart as `T ⊗ Lie(chart)`. -/
theorem exists_messingIdentityChart_lie_baseChange
    (H : ActualHodgeMethodICarrier I)
    (T : Type) [CommRing T] [Algebra I.data.basePrime.localRing T] :
    ∃ U : H.messingExtension.E.carrier.Opens,
      IsAffineOpen U ∧
        ∃ hUone : H.messingExtension.E.one ⁻¹ᵁ U = ⊤,
          IsBaseChange T
            (Va3.Lie.AugmentedAlgebra.lieAlgBaseChangeMap
              (Va3.Lie.AffineIdentityChart.coordAug
                (R := CommRingCat.of I.data.basePrime.localRing)
                (G := H.messingExtension.E) U hUone) T) := by
  letI : Smooth H.messingExtension.proj.left := H.universalVectorProjection_smooth
  letI : Smooth H.messingExtension.E.hom := H.messingTotalSpace_smooth
  obtain ⟨U, hUaff, hUone⟩ :=
    Va3.Lie.LieTangent.exists_affineOpen_identitySection
      (R := CommRingCat.of I.data.basePrime.localRing)
      (G := H.messingExtension.E)
  refine ⟨U, hUaff, hUone, ?_⟩
  exact Va3.Lie.AffineIdentityChart.lieAlgBaseChangeMap_isBaseChange
    U hUone hUaff T

/-- **Geometric Lie base change on the production Messing total space.**
After smoothness descent, an affine identity chart `U` of the actual total
space has a base-changed identity chart `U'` in `E_{R'}`, and the coordinate
Lie algebra of `U'` is the scalar extension of that of `U`.  Combined with
`exists_messingIdentityChart_lie_baseChange` this is the full chart-level form
of Messing's `Lie` base-change theorem on the production object; only the
comparison with the intrinsic dual-number description remains. -/
theorem exists_messingIdentityChart_geometric_lie_baseChange
    (H : ActualHodgeMethodICarrier I)
    {R' : CommRingCat}
    (phi : CommRingCat.of I.data.basePrime.localRing ⟶ R') :
    letI : Algebra I.data.basePrime.localRing R' :=
      (CommRingCat.Hom.hom phi).toAlgebra
    ∃ U : H.messingExtension.E.carrier.Opens,
      IsAffineOpen U ∧
        ∃ hUone : H.messingExtension.E.one ⁻¹ᵁ U = ⊤,
          Nonempty
            (TensorProduct I.data.basePrime.localRing R'
                (Va3.Lie.AffineIdentityChart.coordAug
                  (R := CommRingCat.of I.data.basePrime.localRing)
                  (G := H.messingExtension.E) U hUone).lieAlg
              ≃ₗ[R']
              (Va3.Lie.AffineIdentityChart.bcCoordAug phi
                H.messingExtension.E U hUone).lieAlg) := by
  letI : Algebra I.data.basePrime.localRing R' :=
    (CommRingCat.Hom.hom phi).toAlgebra
  letI : Smooth H.messingExtension.proj.left := H.universalVectorProjection_smooth
  letI : Smooth H.messingExtension.E.hom := H.messingTotalSpace_smooth
  obtain ⟨U, hUaff, hUone⟩ :=
    Va3.Lie.LieTangent.exists_affineOpen_identitySection
      (R := CommRingCat.of I.data.basePrime.localRing)
      (G := H.messingExtension.E)
  exact ⟨U, hUaff, hUone,
    ⟨Va3.Lie.AffineIdentityChart.bcLieEquiv phi H.messingExtension.E U hUaff
      hUone⟩⟩

/-- **The intrinsic Lie base-change theorem on the production Messing total
space.**  Formerly the isolated boundary
`Va3.Lie.LieTangentIsBaseChangeStatement`, now discharged for the actual
object: after the torsor smoothness descent, `Lie(E)` commutes with every
base change of the Target-M local base to a local ring. -/
theorem messingLieTangent_isBaseChange
    (H : ActualHodgeMethodICarrier I)
    {R' : CommRingCat} [IsLocalRing R']
    (phi : CommRingCat.of I.data.basePrime.localRing ⟶ R') :
    Va3.Lie.LieTangentIsBaseChangeStatement phi H.messingExtension.E := by
  letI : Smooth H.messingExtension.proj.left := H.universalVectorProjection_smooth
  letI : Smooth H.messingExtension.E.hom := H.messingTotalSpace_smooth
  exact Va3.Lie.AffineIdentityChart.lieTangentIsBaseChange phi
    H.messingExtension.E

/-- **`D_Messing` commutes with base change on the production carrier**, with
the intrinsic Lie base-change and finite-freeness inputs discharged.  The only
remaining input is Messing's universal-extension comparison. -/
theorem dMessing_baseChange_of_universalComparison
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
  exact Va3.Dieudonne.Messing.dMessingAbelianUVE_baseChange_of_smooth phi
    H.abelianScheme H.universalVectorExtensionExists h' hE

/-- **Production `D_Messing` base change from the actual target Ext¹
representation theorem.**

The coherent-cohomological input is stated directly on the scalar extension
of the source universal extension: pushing that extension out along maps from
its base-changed kernel classifies every target vector extension uniquely.
This one representability theorem constructs the target UVE and its comparison
with the source UVE; no independently chosen target identity class, and hence
no separate class-equality assumption, remains. -/
theorem dMessing_baseChange_of_h1ProjectiveRepresentation
    (H : ActualHodgeMethodICarrier I)
    {R' : CommRingCat} [IsLocalRing R'] [IsDomain R'] [IsIntegrallyClosed R']
    (phi : CommRingCat.of I.data.basePrime.localRing ⟶ R') :
    letI : Algebra I.data.basePrime.localRing R' :=
      (CommRingCat.Hom.hom phi).toAlgebra
    ∀ (D₁ : Va3.Dieudonne.Messing.RelativeH1ProjectiveModuleDatum
        H.abelianScheme.toCommGroupSchemeOver)
      (H' : Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree
        (H.abelianScheme.toCommGroupSchemeOver.baseChange
          (VasiuICM.ModuleVectorGroup.specAlg
            (CommRingCat.of I.data.basePrime.localRing) R')))
      (hrep : Va3.Dieudonne.Messing.ExtVecRepresentationLocallyFree H'
        (D₁.universalExtensionByBaseChangedK (R' := R'))),
      let hΓ' :=
        VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
          (H.abelianScheme.baseChange (Spec.map phi))
      let h' :=
        D₁.abelianSchemeUniversalVectorExtensionExistsFromBaseChangedExtRepresentation
          H' hrep
            (Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop
              hΓ')
      Nonempty
        (TensorProduct I.data.basePrime.localRing R'
          (Va3.Dieudonne.Messing.dMessingAbelianUVE H.abelianScheme
            H.universalVectorExtensionExists)
          ≃ₗ[R']
          Va3.Dieudonne.Messing.dMessingAbelianUVE
            (H.abelianScheme.baseChange
              (VasiuICM.ModuleVectorGroup.specAlg
                (CommRingCat.of I.data.basePrime.localRing) R')) h') := by
  letI : Algebra I.data.basePrime.localRing R' :=
    (CommRingCat.Hom.hom phi).toAlgebra
  intro D₁ H' hrep
  have hAV :=
    Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop
      (VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
        H.abelianScheme)
  let hΓ' :=
    VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
      (H.abelianScheme.baseChange (Spec.map phi))
  have hAV' :=
    Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop hΓ'
  let h' :=
    D₁.abelianSchemeUniversalVectorExtensionExistsFromBaseChangedExtRepresentation
      H' hrep hAV'
  have hE := D₁.universalVectorExtensionBaseChange_of_h1ProjectiveModule_for
    hAV H.universalVectorExtensionExists h'
      (Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree'
        H' hrep hAV')
  simpa only [VasiuICM.ModuleVectorGroup.specAlg] using!
    H.dMessing_baseChange_of_universalComparison phi h' hE

/-- **Production `D_Messing` base change from the relative-`H¹` universal-class
equation.**

For the actual Hodge carrier, a finite-projective relative-`H¹`
classification over the source and a target classification over a
normal local domain `R'` construct the target UVE witness and discharge the
universal-extension comparison.  Both rigidity inputs are theorems.  The
source is the actual localization of the reflex number field, while the target
is normal by hypothesis; proper flat `H⁰` descent from their field-valued
generic fibres gives `Gamma(A,O_A) = R` and `Gamma(A',O_A') = R'`.

Thus the caller supplies no all-open `f_* O_A = O_S` premise, no global-section
comparison, no conclusion-shaped Hom vanishing, no target existence proof,
and no UVE comparison.  Nor is full naturality for every endomorphism required:
the exact source theorem consumed here is only that scalar extension carries
the source universal identity class to the target universal identity class. -/
theorem dMessing_baseChange_of_h1ProjectiveClass
    (H : ActualHodgeMethodICarrier I)
    {R' : CommRingCat} [IsLocalRing R'] [IsDomain R'] [IsIntegrallyClosed R']
    (phi : CommRingCat.of I.data.basePrime.localRing ⟶ R') :
    letI : Algebra I.data.basePrime.localRing R' :=
      (CommRingCat.Hom.hom phi).toAlgebra
    ∀ (D₁ : Va3.Dieudonne.Messing.RelativeH1ProjectiveModuleDatum
        H.abelianScheme.toCommGroupSchemeOver)
      (H' : Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree
        (H.abelianScheme.toCommGroupSchemeOver.baseChange
          (VasiuICM.ModuleVectorGroup.specAlg
            (CommRingCat.of I.data.basePrime.localRing) R')))
      (Θ' : Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF
        (H.abelianScheme.toCommGroupSchemeOver.baseChange
          (VasiuICM.ModuleVectorGroup.specAlg
            (CommRingCat.of I.data.basePrime.localRing) R')) H'
        (D₁.baseChangedK (R' := R')))
      (_hclass : Va3.Dieudonne.Messing.extClassLF
          (D₁.universalExtensionByBaseChangedK (R' := R')) =
        Θ'.universalClass),
      let hΓ' :=
        VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
          (H.abelianScheme.baseChange (Spec.map phi))
      let h' :=
        D₁.abelianSchemeUniversalVectorExtensionExistsFromBaseChangedRepresentation
          H' Θ'
            (Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop
              hΓ')
      Nonempty
        (TensorProduct I.data.basePrime.localRing R'
          (Va3.Dieudonne.Messing.dMessingAbelianUVE H.abelianScheme
            H.universalVectorExtensionExists)
          ≃ₗ[R']
          Va3.Dieudonne.Messing.dMessingAbelianUVE
            (H.abelianScheme.baseChange
              (VasiuICM.ModuleVectorGroup.specAlg
                (CommRingCat.of I.data.basePrime.localRing) R')) h') := by
  letI : Algebra I.data.basePrime.localRing R' :=
    (CommRingCat.Hom.hom phi).toAlgebra
  intro D₁ H' Θ' _hclass
  have hAV :=
    Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop
      (VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
        H.abelianScheme)
  let hΓ' :=
    VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
      (H.abelianScheme.baseChange (Spec.map phi))
  have hAV' :=
    Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop hΓ'
  let h' :=
    D₁.abelianSchemeUniversalVectorExtensionExistsFromBaseChangedRepresentation
      H' Θ' hAV'
  have hbc := D₁.isUniversal_universalExtensionBaseChange_of_extClass_eq
    H' Θ' hAV' _hclass
  have hE := D₁.universalVectorExtensionBaseChange_of_h1ProjectiveModule_for
    hAV H.universalVectorExtensionExists h' hbc
  simpa only [VasiuICM.ModuleVectorGroup.specAlg] using!
    H.dMessing_baseChange_of_universalComparison phi h' hE

/-- **Production `D_Messing` base change from the projective universal
kernel and the target identity-class equation.**

The source Ext¹ representation is constructed, not assumed: the carried
Messing extension is already universal, so once its kernel is identified with
`V(N)` and source pushouts exist, universality and the short five lemma give
the natural classification of all vector extensions.  The remaining
cohomological input is entirely on the scalar-extended side: its natural
classification and the equality of the actual base-changed universal class
with the target identity class. -/
theorem dMessing_baseChange_of_projectiveKernelClass
    (H : ActualHodgeMethodICarrier I)
    {R' : CommRingCat} [IsLocalRing R'] [IsDomain R'] [IsIntegrallyClosed R']
    (phi : CommRingCat.of I.data.basePrime.localRing ⟶ R') :
    letI : Algebra I.data.basePrime.localRing R' :=
      (CommRingCat.Hom.hom phi).toAlgebra
    ∀ (pushouts :
        Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree
          H.abelianScheme.toCommGroupSchemeOver)
      (N : Type) [AddCommGroup N] [Module I.data.basePrime.localRing N]
      [Module.Finite I.data.basePrime.localRing N]
      [Module.Projective I.data.basePrime.localRing N]
      (kerIso : GroupSchemeIsoOver
        (Va3.Dieudonne.Messing.universalVectorKernel H.abelianScheme
          H.universalVectorExtensionExists)
        (VasiuICM.moduleVectorGroup
          (CommRingCat.of I.data.basePrime.localRing) N)),
      let D₁ :=
        Va3.Dieudonne.Messing.relativeH1ProjectiveModuleDatumOfUniversalExtension
          H.abelianScheme H.universalVectorExtensionExists pushouts N kerIso
      ∀ (H' : Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree
          (H.abelianScheme.toCommGroupSchemeOver.baseChange
            (VasiuICM.ModuleVectorGroup.specAlg
              (CommRingCat.of I.data.basePrime.localRing) R')))
        (Θ' : Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF
          (H.abelianScheme.toCommGroupSchemeOver.baseChange
            (VasiuICM.ModuleVectorGroup.specAlg
              (CommRingCat.of I.data.basePrime.localRing) R')) H'
          (D₁.baseChangedK (R' := R')))
        (_hclass : Va3.Dieudonne.Messing.extClassLF
            (D₁.universalExtensionByBaseChangedK (R' := R')) =
          Θ'.universalClass),
        let hΓ' :=
          VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
            (H.abelianScheme.baseChange (Spec.map phi))
        let h' :=
          D₁.abelianSchemeUniversalVectorExtensionExistsFromBaseChangedRepresentation
            H' Θ'
              (Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop
                hΓ')
        Nonempty
          (TensorProduct I.data.basePrime.localRing R'
            (Va3.Dieudonne.Messing.dMessingAbelianUVE H.abelianScheme
              H.universalVectorExtensionExists)
            ≃ₗ[R']
            Va3.Dieudonne.Messing.dMessingAbelianUVE
              (H.abelianScheme.baseChange
                (VasiuICM.ModuleVectorGroup.specAlg
                  (CommRingCat.of I.data.basePrime.localRing) R')) h') := by
  letI : Algebra I.data.basePrime.localRing R' :=
    (CommRingCat.Hom.hom phi).toAlgebra
  intro pushouts N _ _ _ _ kerIso
  let D₁ :=
    Va3.Dieudonne.Messing.relativeH1ProjectiveModuleDatumOfUniversalExtension
      H.abelianScheme H.universalVectorExtensionExists pushouts N kerIso
  dsimp only
  intro H' Θ' _hclass
  exact H.dMessing_baseChange_of_h1ProjectiveClass phi D₁ H' Θ' _hclass

/-- **Production `D_Messing` base change over the actual local source from
pushouts and the target identity-class theorem.**

The explicit source module and kernel isomorphism in
`dMessing_baseChange_of_projectiveKernelClass` are theorems over the actual
local ring.  Indeed, the universal kernel is locally vectorial; over the
spectrum of a local ring it is globally `𝔸(n)`, hence `V(R^n)`.  The source
finite-projective Ext¹ classification is therefore constructed from source
pushouts alone.

The only remaining cohomological inputs are on the scalar-extended target:
pushouts, its natural Ext¹ classification, and the equality between the actual
base-changed universal class and the target identity class. -/
theorem dMessing_baseChange_of_localKernelClass
    (H : ActualHodgeMethodICarrier I)
    {R' : CommRingCat} [IsLocalRing R'] [IsDomain R'] [IsIntegrallyClosed R']
    (phi : CommRingCat.of I.data.basePrime.localRing ⟶ R') :
    letI : Algebra I.data.basePrime.localRing R' :=
      (CommRingCat.Hom.hom phi).toAlgebra
    ∀ (pushouts :
        Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree
          H.abelianScheme.toCommGroupSchemeOver),
      let D₁ :=
        Va3.Dieudonne.Messing.relativeH1ProjectiveModuleDatumOfUniversalExtensionLocal
          H.abelianScheme H.universalVectorExtensionExists pushouts
      ∀ (H' : Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree
          (H.abelianScheme.toCommGroupSchemeOver.baseChange
            (VasiuICM.ModuleVectorGroup.specAlg
              (CommRingCat.of I.data.basePrime.localRing) R')))
        (Θ' : Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF
          (H.abelianScheme.toCommGroupSchemeOver.baseChange
            (VasiuICM.ModuleVectorGroup.specAlg
              (CommRingCat.of I.data.basePrime.localRing) R')) H'
          (D₁.baseChangedK (R' := R')))
        (_hclass : Va3.Dieudonne.Messing.extClassLF
            (D₁.universalExtensionByBaseChangedK (R' := R')) =
          Θ'.universalClass),
        let hΓ' :=
          VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
            (H.abelianScheme.baseChange (Spec.map phi))
        let h' :=
          D₁.abelianSchemeUniversalVectorExtensionExistsFromBaseChangedRepresentation
            H' Θ'
              (Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop
                hΓ')
        Nonempty
          (TensorProduct I.data.basePrime.localRing R'
            (Va3.Dieudonne.Messing.dMessingAbelianUVE H.abelianScheme
              H.universalVectorExtensionExists)
            ≃ₗ[R']
            Va3.Dieudonne.Messing.dMessingAbelianUVE
              (H.abelianScheme.baseChange
                (VasiuICM.ModuleVectorGroup.specAlg
                  (CommRingCat.of I.data.basePrime.localRing) R')) h') := by
  letI : Algebra I.data.basePrime.localRing R' :=
    (CommRingCat.Hom.hom phi).toAlgebra
  intro pushouts
  let D₁ :=
    Va3.Dieudonne.Messing.relativeH1ProjectiveModuleDatumOfUniversalExtensionLocal
      H.abelianScheme H.universalVectorExtensionExists pushouts
  dsimp only
  intro H' Θ' _hclass
  exact H.dMessing_baseChange_of_h1ProjectiveClass phi D₁ H' Θ' _hclass

/-- **The strongest local-source production theorem for the R3 coherent
base-change edge.**

Source pushouts construct the finite free relative-`H¹` datum and its actual
universal extension.  The sole target cohomological assertion is that this
specific extension, after scalar extension, represents target `Ext¹`.
Everything else in `D_Messing` base change is proved internally. -/
theorem dMessing_baseChange_of_localKernelRepresentation
    (H : ActualHodgeMethodICarrier I)
    {R' : CommRingCat} [IsLocalRing R'] [IsDomain R'] [IsIntegrallyClosed R']
    (phi : CommRingCat.of I.data.basePrime.localRing ⟶ R') :
    letI : Algebra I.data.basePrime.localRing R' :=
      (CommRingCat.Hom.hom phi).toAlgebra
    ∀ (pushouts :
        Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree
          H.abelianScheme.toCommGroupSchemeOver),
      let D₁ :=
        Va3.Dieudonne.Messing.relativeH1ProjectiveModuleDatumOfUniversalExtensionLocal
          H.abelianScheme H.universalVectorExtensionExists pushouts
      ∀ (H' : Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree
          (H.abelianScheme.toCommGroupSchemeOver.baseChange
            (VasiuICM.ModuleVectorGroup.specAlg
              (CommRingCat.of I.data.basePrime.localRing) R')))
        (hrep : Va3.Dieudonne.Messing.ExtVecRepresentationLocallyFree H'
          (D₁.universalExtensionByBaseChangedK (R' := R'))),
        let hΓ' :=
          VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
            (H.abelianScheme.baseChange (Spec.map phi))
        let h' :=
          D₁.abelianSchemeUniversalVectorExtensionExistsFromBaseChangedExtRepresentation
            H' hrep
              (Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop
                hΓ')
        Nonempty
          (TensorProduct I.data.basePrime.localRing R'
            (Va3.Dieudonne.Messing.dMessingAbelianUVE H.abelianScheme
              H.universalVectorExtensionExists)
            ≃ₗ[R']
            Va3.Dieudonne.Messing.dMessingAbelianUVE
              (H.abelianScheme.baseChange
                (VasiuICM.ModuleVectorGroup.specAlg
                  (CommRingCat.of I.data.basePrime.localRing) R')) h') := by
  letI : Algebra I.data.basePrime.localRing R' :=
    (CommRingCat.Hom.hom phi).toAlgebra
  intro pushouts
  let D₁ :=
    Va3.Dieudonne.Messing.relativeH1ProjectiveModuleDatumOfUniversalExtensionLocal
      H.abelianScheme H.universalVectorExtensionExists pushouts
  dsimp only
  intro H' hrep
  exact H.dMessing_baseChange_of_h1ProjectiveRepresentation phi D₁ H' hrep

/-- **The direct production theorem for R3 coherent base change.**

Over the local Target-M source ring, the kernel of the carried universal
extension is globally a vector group; after scalar extension it is therefore
still a locally free vector group.  Let `U'` be that actual scalar-extended
extension, with its actual base-changed kernel.  If pushouts of this one `U'`
classify target vector extensions, then `U'` remains universal and
`D_Messing` commutes with base change.

No source pushout theorem, source relative-`H¹` representation, projective
kernel presentation, target-wide pushout operation, or contracted-product
quotient for an unrelated extension is assumed. -/
theorem dMessing_baseChange_of_fixedBaseChangeRepresentation
    (H : ActualHodgeMethodICarrier I)
    {R' : CommRingCat} [IsLocalRing R'] [IsDomain R'] [IsIntegrallyClosed R']
    (phi : CommRingCat.of I.data.basePrime.localRing ⟶ R') :
    letI : Algebra I.data.basePrime.localRing R' :=
      (CommRingCat.Hom.hom phi).toAlgebra
    let X := Va3.Dieudonne.Messing.universalVectorExtension
      H.abelianScheme H.universalVectorExtensionExists
    let hker : IsVectorGroupLocally (X.ker.baseChange (Spec.map phi)) :=
      (Va3.Dieudonne.Messing.isVectorGroupLocally_universalVectorKernel
        H.abelianScheme H.universalVectorExtensionExists).isVectorGroup_of_isLocalRing.baseChange
          (Spec.map phi) |>.isVectorGroupLocally
    let K' : Va3.Dieudonne.Messing.LocallyFreeVectorGroup (Spec R') :=
      ⟨X.ker.baseChange (Spec.map phi), hker⟩
    let U' : Va3.Dieudonne.Messing.VectorExtensionByGroup
        (H.abelianScheme.toCommGroupSchemeOver.baseChange (Spec.map phi)) K' :=
      ⟨X.baseChange (Spec.map phi) hker, GroupSchemeIsoOver.refl _⟩
    ∀ (hrep : Va3.Dieudonne.Messing.ExtVecRepresentationFromExtension U'),
      let hΓ' :=
        VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
          (H.abelianScheme.baseChange (Spec.map phi))
      let h' : Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists
          (H.abelianScheme.baseChange (Spec.map phi)) :=
        ⟨U'.toMessingVectorExtension,
          Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationFromExtension
            hrep
              (Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop
                hΓ')⟩
      Nonempty
        (TensorProduct I.data.basePrime.localRing R'
          (Va3.Dieudonne.Messing.dMessingAbelianUVE H.abelianScheme
            H.universalVectorExtensionExists)
          ≃ₗ[R']
          Va3.Dieudonne.Messing.dMessingAbelianUVE
            (H.abelianScheme.baseChange (Spec.map phi)) h') := by
  letI : Algebra I.data.basePrime.localRing R' :=
    (CommRingCat.Hom.hom phi).toAlgebra
  let X := Va3.Dieudonne.Messing.universalVectorExtension
    H.abelianScheme H.universalVectorExtensionExists
  let hker : IsVectorGroupLocally (X.ker.baseChange (Spec.map phi)) :=
    (Va3.Dieudonne.Messing.isVectorGroupLocally_universalVectorKernel
      H.abelianScheme H.universalVectorExtensionExists).isVectorGroup_of_isLocalRing.baseChange
        (Spec.map phi) |>.isVectorGroupLocally
  let K' : Va3.Dieudonne.Messing.LocallyFreeVectorGroup (Spec R') :=
    ⟨X.ker.baseChange (Spec.map phi), hker⟩
  let U' : Va3.Dieudonne.Messing.VectorExtensionByGroup
      (H.abelianScheme.toCommGroupSchemeOver.baseChange (Spec.map phi)) K' :=
    ⟨X.baseChange (Spec.map phi) hker, GroupSchemeIsoOver.refl _⟩
  dsimp only
  intro hrep
  let hΓ' :=
    VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
      (H.abelianScheme.baseChange (Spec.map phi))
  have hAV' :=
    Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop hΓ'
  have hbc :=
    Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationFromExtension
      hrep hAV'
  let h' : Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists
      (H.abelianScheme.baseChange (Spec.map phi)) :=
    ⟨U'.toMessingVectorExtension, hbc⟩
  have hE :=
    Va3.Dieudonne.Messing.universalVectorExtensionBaseChange_of_isUniversal_baseChange
      phi H.abelianScheme H.universalVectorExtensionExists h' hker hbc
  exact H.dMessing_baseChange_of_universalComparison phi h' hE

/-- **Production `D_Messing` base change to a field from a projective
universal kernel and the universal-class equation.**

This is the field specialization of the normal-domain theorem above.  The
source representation is recovered from the carried universal extension; the
remaining cohomological input is the target classification and identity-class
equation, not a full naturality square. -/
theorem dMessing_baseChange_to_field_of_projectiveKernelClass
    (H : ActualHodgeMethodICarrier I)
    {K : Type} [Field K]
    (phi : CommRingCat.of I.data.basePrime.localRing ⟶ CommRingCat.of K) :
    letI : Algebra I.data.basePrime.localRing K :=
      (CommRingCat.Hom.hom phi).toAlgebra
    ∀ (pushouts :
        Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree
          H.abelianScheme.toCommGroupSchemeOver)
      (N : Type) [AddCommGroup N] [Module I.data.basePrime.localRing N]
      [Module.Finite I.data.basePrime.localRing N]
      [Module.Projective I.data.basePrime.localRing N]
      (kerIso : GroupSchemeIsoOver
        (Va3.Dieudonne.Messing.universalVectorKernel H.abelianScheme
          H.universalVectorExtensionExists)
        (VasiuICM.moduleVectorGroup
          (CommRingCat.of I.data.basePrime.localRing) N)),
      let D₁ :=
        Va3.Dieudonne.Messing.relativeH1ProjectiveModuleDatumOfUniversalExtension
          H.abelianScheme H.universalVectorExtensionExists pushouts N kerIso
      ∀ (H' : Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree
          (H.abelianScheme.toCommGroupSchemeOver.baseChange
            (VasiuICM.ModuleVectorGroup.specAlg
              (CommRingCat.of I.data.basePrime.localRing) (CommRingCat.of K))))
        (Θ' : Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF
          (H.abelianScheme.toCommGroupSchemeOver.baseChange
            (VasiuICM.ModuleVectorGroup.specAlg
              (CommRingCat.of I.data.basePrime.localRing) (CommRingCat.of K))) H'
          (D₁.baseChangedK (R' := CommRingCat.of K)))
        (_hclass : Va3.Dieudonne.Messing.extClassLF
            (D₁.universalExtensionByBaseChangedK (R' := CommRingCat.of K)) =
          Θ'.universalClass),
      let hΓ' :=
        VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
          (H.abelianScheme.baseChange (Spec.map phi))
      let h' :=
        D₁.abelianSchemeUniversalVectorExtensionExistsFromBaseChangedRepresentation
          H' Θ'
            (Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop
              hΓ')
      Nonempty
        (TensorProduct I.data.basePrime.localRing K
          (Va3.Dieudonne.Messing.dMessingAbelianUVE H.abelianScheme
            H.universalVectorExtensionExists)
          ≃ₗ[K]
          Va3.Dieudonne.Messing.dMessingAbelianUVE
            (H.abelianScheme.baseChange (Spec.map phi)) h') := by
  letI : Algebra I.data.basePrime.localRing K :=
    (CommRingCat.Hom.hom phi).toAlgebra
  intro pushouts N _ _ _ _ kerIso
  let D₁ :=
    Va3.Dieudonne.Messing.relativeH1ProjectiveModuleDatumOfUniversalExtension
      H.abelianScheme H.universalVectorExtensionExists pushouts N kerIso
  dsimp only
  intro H' Θ' _hclass
  let hΓ' :=
    VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
      (H.abelianScheme.baseChange (Spec.map phi))
  simpa only [VasiuICM.ModuleVectorGroup.specAlg, hΓ'] using!
    H.dMessing_baseChange_of_projectiveKernelClass phi pushouts N kerIso H' Θ' _hclass

/-- **Field-valued production `D_Messing` base change from source pushouts and
the target identity-class theorem.**

This is the field specialization of
`dMessing_baseChange_of_localKernelClass`.  The representing finite free
source module and the isomorphism of the actual universal kernel with its
module vector group are both constructed internally from local vectoriality. -/
theorem dMessing_baseChange_to_field_of_localKernelClass
    (H : ActualHodgeMethodICarrier I)
    {K : Type} [Field K]
    (phi : CommRingCat.of I.data.basePrime.localRing ⟶ CommRingCat.of K) :
    letI : Algebra I.data.basePrime.localRing K :=
      (CommRingCat.Hom.hom phi).toAlgebra
    ∀ (pushouts :
        Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree
          H.abelianScheme.toCommGroupSchemeOver),
      let D₁ :=
        Va3.Dieudonne.Messing.relativeH1ProjectiveModuleDatumOfUniversalExtensionLocal
          H.abelianScheme H.universalVectorExtensionExists pushouts
      ∀ (H' : Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree
          (H.abelianScheme.toCommGroupSchemeOver.baseChange
            (VasiuICM.ModuleVectorGroup.specAlg
              (CommRingCat.of I.data.basePrime.localRing) (CommRingCat.of K))))
        (Θ' : Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF
          (H.abelianScheme.toCommGroupSchemeOver.baseChange
            (VasiuICM.ModuleVectorGroup.specAlg
              (CommRingCat.of I.data.basePrime.localRing) (CommRingCat.of K))) H'
          (D₁.baseChangedK (R' := CommRingCat.of K)))
        (_hclass : Va3.Dieudonne.Messing.extClassLF
            (D₁.universalExtensionByBaseChangedK (R' := CommRingCat.of K)) =
          Θ'.universalClass),
      let hΓ' :=
        VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
          (H.abelianScheme.baseChange (Spec.map phi))
      let h' :=
        D₁.abelianSchemeUniversalVectorExtensionExistsFromBaseChangedRepresentation
          H' Θ'
            (Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop
              hΓ')
      Nonempty
        (TensorProduct I.data.basePrime.localRing K
          (Va3.Dieudonne.Messing.dMessingAbelianUVE H.abelianScheme
            H.universalVectorExtensionExists)
          ≃ₗ[K]
          Va3.Dieudonne.Messing.dMessingAbelianUVE
            (H.abelianScheme.baseChange (Spec.map phi)) h') := by
  letI : Algebra I.data.basePrime.localRing K :=
    (CommRingCat.Hom.hom phi).toAlgebra
  intro pushouts
  let D₁ :=
    Va3.Dieudonne.Messing.relativeH1ProjectiveModuleDatumOfUniversalExtensionLocal
      H.abelianScheme H.universalVectorExtensionExists pushouts
  dsimp only
  intro H' Θ' _hclass
  let hΓ' :=
    VasiuICM.AbelianSchemeCore.isIso_appTop_over_integrallyClosedDomain
      (H.abelianScheme.baseChange (Spec.map phi))
  simpa only [VasiuICM.ModuleVectorGroup.specAlg, hΓ'] using!
    H.dMessing_baseChange_of_localKernelClass phi pushouts H' Θ' _hclass

/-- The total space of the production Messing extension is flat and locally
of finite presentation over the Target-M base. -/
theorem messingTotalSpace_flat_and_locallyOfFinitePresentation
    (H : ActualHodgeMethodICarrier I) :
    Flat H.messingExtension.E.hom ∧
      LocallyOfFinitePresentation H.messingExtension.E.hom :=
  H.messingExtension.totalSpace_flat_and_locallyOfFinitePresentation

theorem dMessing_identifies_with_abelianUVE_carrier
    (H : ActualHodgeMethodICarrier I) :
    Nonempty
      (H.dMessing ≃ₗ[I.data.basePrime.localRing]
        Va3.Dieudonne.Messing.dMessingAbelianUVE H.abelianScheme
          H.universalVectorExtensionExists) :=
  Va3.Dieudonne.Messing.dMessing_unique H.universalMessing
    (Va3.Dieudonne.Messing.isUniversal_universalVectorExtension
      H.abelianScheme H.universalVectorExtensionExists)

/-- The actual `p`-divisible group attached to the abelian scheme by its
isogeny theorem. -/
abbrev pDivisibleGroup (H : ActualHodgeMethodICarrier I) :
    PDivisibleGroup (Spec (CommRingCat.of I.data.basePrime.localRing)) p :=
  H.abelianScheme.pDivisibleGroup_of_isogeny p H.isogenyTheorem

@[simp] theorem pDivisibleGroup_stage (H : ActualHodgeMethodICarrier I) (n : ℕ) :
    (H.pDivisibleGroup.stage n) = H.abelianScheme.torsion (p ^ n) := rfl

/-- The actual abelian scheme after changing the local base. -/
noncomputable def baseChangedAbelianScheme
    (H : ActualHodgeMethodICarrier I)
    {T : Scheme} (g : T ⟶ Spec (CommRingCat.of I.data.basePrime.localRing)) :
    AbelianSchemeCore T :=
  H.abelianScheme.baseChange g

/-- The actual `p`-divisible group after changing the local base. -/
noncomputable def baseChangedPDivisibleGroup
    (H : ActualHodgeMethodICarrier I)
    {T : Scheme} (g : T ⟶ Spec (CommRingCat.of I.data.basePrime.localRing)) :
    PDivisibleGroup T p :=
  H.abelianScheme.pDivisibleGroup_baseChange g p H.isogenyTheorem

/-- Its stages are actually the base changes of the original torsion stages. -/
noncomputable def baseChangedPDivisibleGroup_stageIso
    (H : ActualHodgeMethodICarrier I)
    {T : Scheme} (g : T ⟶ Spec (CommRingCat.of I.data.basePrime.localRing))
    (n : ℕ) :
    ((H.baseChangedPDivisibleGroup g).stage n).carrier ≅
      Limits.pullback ((H.pDivisibleGroup.stage n).hom) g :=
  H.abelianScheme.pDivisibleGroup_baseChange_stageIso g p H.isogenyTheorem n

instance dMessing_module (H : ActualHodgeMethodICarrier I) :
    Module I.data.basePrime.localRing H.dMessing := inferInstance

theorem messingExtension_is_universal (H : ActualHodgeMethodICarrier I) :
    Va3.Dieudonne.Messing.IsUniversalMessingVectorExtension H.messingExtension :=
  H.universalMessing

theorem dMessing_invariant_under_universal_extension
    (H : ActualHodgeMethodICarrier I)
    (Y : Va3.Dieudonne.Messing.MessingVectorExtension
      H.abelianScheme.toCommGroupSchemeOver)
    (hY : Va3.Dieudonne.Messing.IsUniversalMessingVectorExtension Y) :
    Nonempty
      (Va3.Dieudonne.Messing.dMessing H.messingExtension ≃ₗ[
        I.data.basePrime.localRing] Va3.Dieudonne.Messing.dMessing Y) :=
  Va3.Dieudonne.Messing.dMessing_unique H.universalMessing hY

/-- A based dual-number point of the actual Messing extension is automatically
infinitesimally additive.  This is the local-base theorem: one affine open
contains the full identity section, and nilpotent thickenings have the same
underlying topological space as the base.  No projection or kernel hypothesis
is needed. -/
theorem lift_isInfinitesimallyAdditive
    (H : ActualHodgeMethodICarrier I)
    {w : Va3.Lie.dPt (CommRingCat.of I.data.basePrime.localRing) ⟶
      H.messingExtension.E.overObj}
    (hw : Va3.Lie.IsTangentVector w) :
    Va3.Lie.IsInfinitesimallyAdditive w :=
  Va3.Lie.isInfinitesimallyAdditive_of_isLocalRing hw

/-- Any based scheme-theoretic lift of an abelian tangent vector is already a
preimage under the intrinsic tangent map.  Thus tangent surjectivity has been
reduced to existence of the lift; no separate group-law compatibility remains. -/
theorem lieTangentMap_preimage_of_based_lift
    (H : ActualHodgeMethodICarrier I)
    (v : Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
      H.abelianScheme.toCommGroupSchemeOver)
    (w : Va3.Lie.dPt (CommRingCat.of I.data.basePrime.localRing) ⟶
      H.messingExtension.E.overObj)
    (hw : Va3.Lie.IsTangentVector w)
    (hproj : w ≫ H.messingExtension.proj = v.hom) :
    ∃ u : Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.E,
      Va3.Lie.lieTangentMap H.messingExtension.proj u = v := by
  let u := Va3.Lie.LieTangent.mk w hw
    (H.lift_isInfinitesimallyAdditive hw)
  refine ⟨u, Va3.Lie.LieTangent.ext ?_⟩
  exact hproj

/-- At the actual Target-M local base, Vasiu's finite-free assertion for the
Messing carrier is equivalent to finite generation: freeness follows from the
dual carrier's automatic torsion-freeness and the PID property of the
localized ring of integers. -/
theorem dMessing_freeFinite_iff_finite (H : ActualHodgeMethodICarrier I) :
    Va3.Dieudonne.Messing.DMessingFreeFiniteStatement H.messingExtension ↔
      Module.Finite I.data.basePrime.localRing H.dMessing :=
  Va3.Dieudonne.Messing.dMessingFreeFiniteStatement_iff_finite
    H.messingExtension

/-- Consequently, on the actual Target-M base it is enough to prove finite
generation of the Lie algebra of the universal vector extension. No separate
freeness hypothesis on either `Lie(E)` or `D_Messing` is needed for Vasiu's
finite-free carrier assertion. -/
theorem dMessing_freeFinite_of_lie_finite
    (H : ActualHodgeMethodICarrier I)
    (hLieFinite :
      letI : Module (CommRingCat.of I.data.basePrime.localRing)
          (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
            H.messingExtension.E) := Va3.Lie.LieTangent.instModule
      Module.Finite (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          H.messingExtension.E)) :
    Va3.Dieudonne.Messing.DMessingFreeFiniteStatement H.messingExtension := by
  letI : Module (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.E) := Va3.Lie.LieTangent.instModule
  letI : Module.Finite (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.E) := hLieFinite
  apply H.dMessing_freeFinite_iff_finite.mpr
  exact Va3.Dieudonne.Messing.dMessing_finite_of_lie_finite
    H.messingExtension

/-- The actual Messing carrier is finite free without a tangent-surjectivity
hypothesis.  The projection `E → A` is locally of finite presentation and
the abelian scheme is smooth, hence `E` is locally of finite presentation over
the Target-M DVR.  On an affine identity chart its augmentation ideal is
finitely generated in the noetherian coordinate ring, so `I/I²`, its dual
`Lie(E)`, and finally `D_Messing = Lie(E)^⋁` are finite.  Freeness of the
last dual is the already-proved PID argument. -/
theorem dMessing_freeFinite
    (H : ActualHodgeMethodICarrier I) :
    Va3.Dieudonne.Messing.DMessingFreeFiniteStatement H.messingExtension := by
  letI : LocallyOfFinitePresentation H.messingExtension.E.hom :=
    H.messingExtension.totalSpace_locallyOfFinitePresentation
  obtain ⟨U, hUaff, hUone⟩ :=
    Va3.Lie.LieTangent.exists_affineOpen_identitySection
      (R := CommRingCat.of I.data.basePrime.localRing)
      (G := H.messingExtension.E)
  letI : Module (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.E) := Va3.Lie.LieTangent.instModule
  letI : Module.Finite (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.E) :=
    Va3.Lie.AffineIdentityChart.lieTangent_finite_of_lfp
      U hUone hUaff
  exact H.dMessing_freeFinite_of_lie_finite inferInstance

/-- The intrinsic Lie algebra of the actual Messing extension is itself
finite free over the Target-M DVR, without tangent-surjectivity.  Finiteness
comes from local finite presentation on an affine identity chart; the same
chart identifies the module with a dual, hence makes it torsion-free over the
domain, and the PID theorem upgrades finite torsion-free modules to free
modules. -/
theorem messingLie_freeFinite
    (H : ActualHodgeMethodICarrier I)
    (Y : Va3.Dieudonne.Messing.MessingVectorExtension
      H.abelianScheme.toCommGroupSchemeOver) :
    letI : Module (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          Y.E) := Va3.Lie.LieTangent.instModule
    Module.Free (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          Y.E) ∧
      Module.Finite (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          Y.E) := by
  letI : LocallyOfFinitePresentation Y.E.hom :=
    Y.totalSpace_locallyOfFinitePresentation
  obtain ⟨U, hUaff, hUone⟩ :=
    Va3.Lie.LieTangent.exists_affineOpen_identitySection
      (R := CommRingCat.of I.data.basePrime.localRing)
      (G := Y.E)
  letI : Module (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        Y.E) := Va3.Lie.LieTangent.instModule
  letI : Module.Finite (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        Y.E) :=
    Va3.Lie.AffineIdentityChart.lieTangent_finite_of_lfp
      U hUone hUaff
  letI : Module.IsTorsionFree (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        Y.E) :=
    Va3.Lie.AffineIdentityChart.lieTangent_isTorsionFree
      U hUone hUaff
  exact ⟨Module.free_of_finite_type_torsion_free', inferInstance⟩

/-- Specialization of `messingLie_freeFinite` to the extension carried by
the actual Hodge-method input. -/
theorem lieMessing_freeFinite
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
  H.messingLie_freeFinite H.messingExtension

/-- Both finite-free assertions in the R3 carrier now hold from its existing
geometric data; tangent-surjectivity is needed only for exactness of the Lie
sequence, not for finiteness or freeness. -/
theorem lieAndDMessing_freeFinite
    (H : ActualHodgeMethodICarrier I) :
    letI : Module (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          H.messingExtension.E) := Va3.Lie.LieTangent.instModule
    (Module.Free (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          H.messingExtension.E) ∧
      Module.Finite (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          H.messingExtension.E)) ∧
      Va3.Dieudonne.Messing.DMessingFreeFiniteStatement H.messingExtension :=
  ⟨H.lieMessing_freeFinite, H.dMessing_freeFinite⟩

/-- On the actual Target-M PID base, surjectivity of Messing's tangent
projection implies finite freeness of both `Lie(E)` and `D_Messing`.
Finite projectivity of the abelian quotient's tangent module is now derived
from a smooth affine identity chart, while the kernel is affine and smooth
from its locally free vector-group structure.  All middle exactness clauses
are supplied by the kernel universal property. -/
theorem lieAndDMessing_freeFinite_of_lieSurjective
    (H : ActualHodgeMethodICarrier I)
    (hSurj :
      letI : Module (CommRingCat.of I.data.basePrime.localRing)
          (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
            H.messingExtension.E) := Va3.Lie.LieTangent.instModule
      letI : Module (CommRingCat.of I.data.basePrime.localRing)
          (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
            H.abelianScheme.toCommGroupSchemeOver) := Va3.Lie.LieTangent.instModule
      Function.Surjective (Va3.Lie.lieTangentMap H.messingExtension.proj)) :
    letI : Module (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          H.messingExtension.E) := Va3.Lie.LieTangent.instModule
    (Module.Free (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          H.messingExtension.E) ∧
      Module.Finite (CommRingCat.of I.data.basePrime.localRing)
        (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
          H.messingExtension.E)) ∧
      Va3.Dieudonne.Messing.DMessingFreeFiniteStatement H.messingExtension := by
  letI : Module (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.ker) := Va3.Lie.LieTangent.instModule
  letI : Module (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.abelianScheme.toCommGroupSchemeOver) := Va3.Lie.LieTangent.instModule
  letI : Module (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.E) := Va3.Lie.LieTangent.instModule
  letI : IsAffineHom H.messingExtension.ker.hom :=
    H.messingExtension.ker_isVectorGroupLocally.isAffineHom_hom
  letI : IsAffine H.messingExtension.ker.carrier :=
    isAffine_of_isAffineHom H.messingExtension.ker.hom
  letI : Smooth H.messingExtension.ker.hom := H.messingExtension.ker_smooth
  letI : Module.Finite (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.ker) :=
    Va3.Lie.lieTangent_finite_of_affine_smooth H.messingExtension.ker
  letI : Module.Projective (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.ker) :=
    Va3.Lie.lieTangent_projective_of_affine_smooth H.messingExtension.ker
  letI : Module.Finite (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.abelianScheme.toCommGroupSchemeOver) := by
    obtain ⟨U, hUaff, hUone⟩ :=
      Va3.Lie.LieTangent.exists_affineOpen_identitySection
        (R := CommRingCat.of I.data.basePrime.localRing)
        (G := H.abelianScheme.toCommGroupSchemeOver)
    exact Va3.Lie.AffineIdentityChart.lieTangent_finite U hUone hUaff
  letI : Module.Projective (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.abelianScheme.toCommGroupSchemeOver) := by
    obtain ⟨U, hUaff, hUone⟩ :=
      Va3.Lie.LieTangent.exists_affineOpen_identitySection
        (R := CommRingCat.of I.data.basePrime.localRing)
        (G := H.abelianScheme.toCommGroupSchemeOver)
    exact Va3.Lie.AffineIdentityChart.lieTangent_projective U hUone hUaff
  have hExact : Va3.Dieudonne.Messing.LieOfExtensionExactStatement
      H.messingExtension :=
    Va3.Dieudonne.Messing.lieOfExtensionExact_of_surjective
      H.messingExtension hSurj
  obtain ⟨hFinite, hProjective⟩ :=
    Va3.Dieudonne.Messing.lieTangent_finite_projective_of_lieExact
      H.messingExtension hExact
  letI : Module.Finite (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.E) := hFinite
  letI : Module.Projective (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.E) := hProjective
  letI : Module.IsTorsionFree (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.E) := inferInstance
  have hFree : Module.Free (CommRingCat.of I.data.basePrime.localRing)
      (Va3.Lie.LieTangent (CommRingCat.of I.data.basePrime.localRing)
        H.messingExtension.E) := Module.free_of_finite_type_torsion_free'
  exact ⟨⟨hFree, hFinite⟩, H.dMessing_freeFinite_of_lie_finite hFinite⟩

end ActualHodgeMethodICarrier

end
end VasiuICM
