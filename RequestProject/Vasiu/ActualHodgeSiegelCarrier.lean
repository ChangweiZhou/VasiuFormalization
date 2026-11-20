import RequestProject.Vasiu.ActualShimuraDatum
import RequestProject.Concrete.GeneralLinearHopf
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Actual Hodge/Siegel carrier (R1B seam)

This module promotes the already-corrected Hodge-cover fields into a named
spine-facing carrier.  It is deliberately a projection, not a second semantic
interface: every field is extracted from an actual represented group, actual
symplectic embedding, actual lattice, and actual integral model.
-/

namespace VasiuICM

universe v

open scoped TensorProduct

structure ActualCorrectedHodgeCover (p : ℕ) (hp : p.Prime)
    (S : ShimuraDatumBoundary.{v}) (D : ActualShimuraDatum.{v})
    (L : GoodEmbeddingBoundary.{v}) where
  source : CorrectedGoodHodgeCoverSourceData.{v} p hp S L
  boundary_consistent : S = D.boundary
  datum_consistent : HEq source.adjointDatum D.datum
  group_consistent : source.adjointGroup = D.group

namespace ActualCorrectedHodgeCover

noncomputable def ofCorrected
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {L : GoodEmbeddingBoundary.{v}}
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L) :
    ActualCorrectedHodgeCover p hp S (ActualShimuraDatum.ofCorrected C) L where
  source := C
  boundary_consistent := rfl
  datum_consistent := HEq.rfl
  group_consistent := rfl

theorem source_datum
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {D : ActualShimuraDatum.{v}}
    {L : GoodEmbeddingBoundary.{v}}
    (C : ActualCorrectedHodgeCover p hp S D L) :
    HEq C.source.adjointDatum D.datum :=
  C.datum_consistent

theorem source_boundary
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {D : ActualShimuraDatum.{v}}
    {L : GoodEmbeddingBoundary.{v}}
    (C : ActualCorrectedHodgeCover p hp S D L) :
    S = D.boundary :=
  C.boundary_consistent

theorem source_group
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {D : ActualShimuraDatum.{v}}
    {L : GoodEmbeddingBoundary.{v}}
    (C : ActualCorrectedHodgeCover p hp S D L) :
    C.source.adjointGroup = D.group :=
  C.group_consistent

end ActualCorrectedHodgeCover

structure ActualHodgeSiegelCarrier (p : ℕ) (hp : p.Prime)
    (S : ShimuraDatumBoundary.{v}) (L : GoodEmbeddingBoundary.{v}) where
  group : AffineGroupHopf.{0, v} ℚ
  datum : S.Datum
  embedding : SymplecticEmbeddingContext.{v} p hp (group.Points ℚ)
  lattice : GoodLatticeSourceContext.{v} p hp (group.Points ℚ)
  integralModel : IntegralModelAtP.{v} p hp group
  goodLattice : L.IsGoodLatticeWithRespectTo lattice
  goodEmbedding : L.IsGoodEmbeddingWithRespectTo embedding

namespace ActualHodgeSiegelCarrier

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {L : GoodEmbeddingBoundary.{v}}

noncomputable def ofCorrected
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L) :
    ActualHodgeSiegelCarrier p hp S L where
  group := C.coverGroup
  datum := C.coverDatum
  embedding := C.goodLatticeContext.embedding
  lattice := C.goodLatticeContext
  integralModel := C.coverIntegralModel
  goodLattice := C.goodLatticeAtP
  goodEmbedding := C.goodEmbeddingAtP

/-- Project the Hodge/Siegel carrier from a consistency-checked cover.

The consistency fields are deliberately consumed by the cover constructor;
this projection cannot silently substitute a different group or datum. -/
noncomputable def ofActualCover
    (C : ActualCorrectedHodgeCover p hp S D L) :
    ActualHodgeSiegelCarrier p hp S L :=
  ofCorrected C.source

@[simp] theorem ofActualCover_group
    (C : ActualCorrectedHodgeCover p hp S D L) :
    (ofActualCover C).group = C.source.coverGroup := rfl

@[simp] theorem ofActualCover_datum
    (C : ActualCorrectedHodgeCover p hp S D L) :
    (ofActualCover C).datum = C.source.coverDatum := rfl

theorem embedding_injective
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L) :
    Function.Injective (C.goodLatticeContext.embedding.f :
      C.coverGroup.Points ℚ →* _ ) :=
  C.goodLatticeContext.embedding.f_injective

theorem lattice_perfect
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L) :
    C.goodLatticeContext.InducesPerfectFormOnLattice :=
  C.goodLatticeAtP.1

/-- The actual good Hodge lattice has finite coordinates over `ℤ_(p)`.  This
is the Hodge-side basis needed before comparing its integral linear ambient
with the quotient-indexed AE.3 `GL_Index`. -/
noncomputable def latticeFinBasis
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L) :
    Module.Basis
      (Fin (Module.finrank (IntLocalizedAt p hp) C.goodLatticeContext.lattice))
      (IntLocalizedAt p hp) C.goodLatticeContext.lattice :=
  C.goodLatticeContext.lattice_isLattice.finBasis
    C.goodLatticeContext.embedding.space C.goodLatticeContext.lattice

/-- The same lattice basis gives rational coordinates on the Hodge
symplectic space. -/
noncomputable def latticeRationalBasis
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L) :
    Module.Basis
      (Fin (Module.finrank (IntLocalizedAt p hp) C.goodLatticeContext.lattice))
      ℚ C.goodLatticeContext.embedding.space.W :=
  C.goodLatticeContext.lattice_isLattice.rationalBasis
    C.goodLatticeContext.embedding.space C.goodLatticeContext.lattice

/-- The finite coordinate rank of the Hodge lattice equals the rational
dimension of its symplectic representation. -/
theorem latticeFinrank_eq_spaceFinrank
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L) :
    Module.finrank (IntLocalizedAt p hp) C.goodLatticeContext.lattice =
      Module.finrank ℚ C.goodLatticeContext.embedding.space.W :=
  C.goodLatticeContext.lattice_isLattice.finrank_eq
    C.goodLatticeContext.embedding.space C.goodLatticeContext.lattice

/-- The represented general-linear group attached to the actual Hodge lattice
in the universe used by the production R2A bridge.  The remaining source
mathematics is an integral action of the Hodge model on this lattice and its
identification with AE.3's chosen coordinate module. -/
noncomputable def latticeIntegralLinearAmbient
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{0}}
    {L : GoodEmbeddingBoundary.{0}}
    (C : CorrectedGoodHodgeCoverSourceData.{0} p hp S L) :
    AffineGroupHopf.{0, 0} (IntLocalizedAt p hp) :=
  GeneralLinearCoordinate.affineGroup
    (Fin (Module.finrank (IntLocalizedAt p hp) C.goodLatticeContext.lattice))
    (IntLocalizedAt p hp)

end ActualHodgeSiegelCarrier

structure ActualWeilRestrictionCarrier where
  baseGroup : AffineGroupHopf.{0, v} ℚ
  extension : Type
  [commRingExtension : CommRing extension]
  [algebraExtension : Algebra ℚ extension]
  sourceGroup : AffineGroupHopf.{0, v} extension
  pointsAdjunction : ∀ (B : Type) [CommRing B] [Algebra ℚ B],
    baseGroup.Points B ≃* sourceGroup.Points (extension ⊗[ℚ] B)

namespace ActualWeilRestrictionCarrier

/-- Build the named carrier from the narrow, actual point-adjunction witness.
No group, coordinate algebra, or comparison map is invented here: all three
are the objects and equivalences supplied by `IsWeilRestrictionOf`. -/
noncomputable def ofWitness
    {A : Type} [CommRing A] [Algebra ℚ A] [Module.Finite ℚ A]
    (H : AffineGroupHopf.{0, v} A) (RH : AffineGroupHopf.{0, v} ℚ)
    (W : IsWeilRestrictionOf A H RH) : ActualWeilRestrictionCarrier.{v} where
  baseGroup := RH
  extension := A
  sourceGroup := H
  pointsAdjunction := W.pointsEquiv

/-! ### Split finite-algebra coefficient calculation -/

/-- The coefficient algebra for the split quadratic algebra `ℚ × ℚ` splits
after tensoring with any `ℚ`-algebra.  This is an actual algebra equivalence,
not a point-level proxy; it is the coefficient calculation used by the next
split Weil-restriction constructor. -/
noncomputable def splitTensorEquiv (B : Type) [CommRing B] [Algebra ℚ B] :
    ((ℚ × ℚ) ⊗[ℚ] B) ≃ₐ[ℚ] (B × B) := by
  exact
    (Algebra.TensorProduct.comm ℚ (ℚ × ℚ) B).trans
      ((Algebra.TensorProduct.prodRight ℚ ℚ B ℚ ℚ).trans
        ((Algebra.TensorProduct.rid ℚ ℚ B).prodCongr
          (Algebra.TensorProduct.rid ℚ ℚ B)))

@[simp] theorem splitTensorEquiv_tmul_fst
    (B : Type) [CommRing B] [Algebra ℚ B] (a : ℚ × ℚ) (b : B) :
    (splitTensorEquiv B (a ⊗ₜ[ℚ] b)).1 = a.1 • b := by
  rfl

@[simp] theorem splitTensorEquiv_tmul_snd
    (B : Type) [CommRing B] [Algebra ℚ B] (a : ℚ × ℚ) (b : B) :
    (splitTensorEquiv B (a ⊗ₜ[ℚ] b)).2 = a.2 • b := by
  rfl

private def subsingletonMulEquiv {M N : Type*} [Group M] [Group N]
    [Subsingleton M] [Subsingleton N] : M ≃* N where
  toFun _ := 1
  invFun _ := 1
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _

instance trivial_points_subsingleton {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] : Subsingleton ((AffineGroupHopf.trivial k).Points A) :=
  ⟨fun f g => by
    apply AlgHom.ext
    intro r
    exact (f.commutes r).trans (g.commutes r).symm⟩

/-- Restriction along the identity extension is available for every actual
affine group.  The tensor coefficient algebra is identified with the target
algebra by the actual tensor-product left unitor, and points are transported
by `Points.mapAlg`. -/
noncomputable def ofIdentity
    (H : AffineGroupHopf.{0, v} ℚ) : ActualWeilRestrictionCarrier.{v} where
  baseGroup := H
  extension := ℚ
  sourceGroup := H
  pointsAdjunction := fun B _ _ =>
    { toFun := AffineGroupHopf.Points.mapAlg H
        (Algebra.TensorProduct.lid ℚ B).symm.toAlgHom
      invFun := AffineGroupHopf.Points.mapAlg H
        (Algebra.TensorProduct.lid ℚ B).toAlgHom
      left_inv := by
        intro f
        apply AffineGroupHopf.Points.ext
        intro x
        simp [AffineGroupHopf.Points.mapAlg_apply]
      right_inv := by
        intro f
        apply AffineGroupHopf.Points.ext
        intro x
        simp [AffineGroupHopf.Points.mapAlg_apply]
      map_mul' := by
        intro f g
        exact (AffineGroupHopf.Points.mapAlg H
          (Algebra.TensorProduct.lid ℚ B).symm.toAlgHom).map_mul f g }

noncomputable def ofCorrected
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {L : GoodEmbeddingBoundary.{v}}
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L) :
    ActualWeilRestrictionCarrier.{v} :=
  ofWitness C.simpleAdjointGroupOverF C.adjointGroup C.isWeilRestriction

noncomputable def rational_points_equiv
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {L : GoodEmbeddingBoundary.{v}}
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L)
    (B : Type) [CommRing B] [Algebra ℚ B] :
    C.adjointGroup.Points B ≃*
      C.simpleAdjointGroupOverF.Points (C.totallyRealField.carrier ⊗[ℚ] B) :=
  C.isWeilRestriction.pointsEquiv B

end ActualWeilRestrictionCarrier

end VasiuICM
