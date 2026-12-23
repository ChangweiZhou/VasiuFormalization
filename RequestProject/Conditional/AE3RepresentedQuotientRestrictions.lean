import RequestProject.Conditional.AE3QuotientBialgBaseChange

/-!
# The constructed quotient-indexed chart restrictions

The scalar extensions of the two constructed chart restrictions are bialgebra
homomorphisms between the actual local and overlap Hopf algebras, and they
preserve comultiplication and counit.  Extracted from the comultiplication
range file so that the diagram-level results build separately.
-/

namespace VasiuICM

universe u v w u₂ w₂

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1000000

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

namespace AffineGroupHopf.ClosedSubgroup

/- Lean 4.31: the kernel can no longer check this pointwise agreement by `rfl`
at the concrete overlap groups in reasonable time, so it is proved once here for
abstract data and then applied. -/
theorem transport_trans_cast_apply_v431 {R : Type u} [CommRing R]
    {G : AffineGroupHopf.{u, v} R} {G' : AffineGroupHopf.{u, w} R}
    (H : G.ClosedSubgroup) (e : G.Coord ≃ₐc[R] G'.Coord)
    {L : G'.ClosedSubgroup} (h : H.transport e = L)
    (x : H.toAffineGroup.Coord) :
    ((transportQuotientEquiv e H).trans
        (AlgEquiv.cast (A := fun J : G'.ClosedSubgroup => J.toAffineGroup.Coord) h)) x =
      ((transportQuotientBialgEquiv H e).trans (castBialgEquiv h)) x := rfl

end AffineGroupHopf.ClosedSubgroup

namespace AE3RepresentedComponentPiClosure

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i, HasHopfClosure O π hπ R₀ R M₀ G Chart I i)

private noncomputable abbrev quotientComponents :=
  toComponentClosureData O π hπ R₀ R M₀ G Chart I h

private noncomputable abbrev quotientOverlapAmbient (i j : Chart) :=
  commonAmbientData O π hπ R₀ R M₀ G Chart I h i j

/- The scalar extension of the constructed left restriction is a bialgebra
homomorphism between the actual local and overlap Hopf algebras. -/
noncomputable def quotientRestrictLeftBialgHom (i j : Chart) :
    letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
    ((quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).baseChange
      (OverlapRing R Chart I i j)).Coord →ₐc[OverlapRing R Chart I i j]
        (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord := by
  let D := quotientComponents O π hπ R₀ R M₀ G Chart I h
  let A := quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientBialgEquiv
    (LeftPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
    A.leftEquiv
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionBialgHom
    (D.HLocal i) (OverlapRing R Chart I i j) e

@[simp]
theorem quotientRestrictLeftBialgHom_one_tmul (i j : Chart)
    (a : (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord) :
    letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
    quotientRestrictLeftBialgHom O π hπ R₀ R M₀ G Chart I h i j
        ((1 : OverlapRing R Chart I i j) ⊗ₜ[componentBase I.ideal i] a) =
      quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j a := by
  let D := quotientComponents O π hπ R₀ R M₀ G Chart I h
  let A := quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  apply AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionBialgHom_one_tmul

/- Restricting a represented global `GL` coordinate through the left component
closure gives the corresponding coordinate in the common overlap ambient
quotient. -/
theorem quotientRestrictLeftData_mk_coordinateMap_entry (i j : Chart)
    (p q : G.Index) :
    letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
    quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j
        ((closedSubgroup O π hπ R₀ R M₀ G Chart I i (h i)).ideal.mkAlgHom
          (GeneralLinearCoordinate.coordinateMap G.Index R
            (componentBase I.ideal i)
            (GeneralLinearCoordinate.entry G.Index R p q))) =
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
        (quotientComponents O π hπ R₀ R M₀ G Chart I h)
        (quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j)).ideal.mkAlgHom
        (GeneralLinearCoordinate.entry G.Index (OverlapRing R Chart I i j) p q) := by
  let D := quotientComponents O π hπ R₀ R M₀ G Chart I h
  let A := quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  change AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom
      (D.HLocal i) (OverlapRing R Chart I i j)
      (AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv A.leftEquiv
        (LeftPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j))
      ((D.HLocal i).ideal.mkAlgHom
        (GeneralLinearCoordinate.coordinateMap G.Index R
          (componentBase I.ideal i)
          (GeneralLinearCoordinate.entry G.Index R p q))) =
    (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).ideal.mkAlgHom
      (GeneralLinearCoordinate.entry G.Index (OverlapRing R Chart I i j) p q)
  rw [GeneralLinearCoordinate.coordinateMap_entry,
    AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_mkAlgHom]
  change AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv A.leftEquiv
      (LeftPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
      ((LeftPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j).ideal.mkAlgHom
        ((1 : OverlapRing R Chart I i j) ⊗ₜ[componentBase I.ideal i]
          GeneralLinearCoordinate.entry G.Index (componentBase I.ideal i) p q)) =
    (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).ideal.mkAlgHom
      (GeneralLinearCoordinate.entry G.Index (OverlapRing R Chart I i j) p q)
  rw [AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv_mkAlgHom]
  change (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).ideal.mkAlgHom
      ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv G.Index
          (componentBase I.ideal i) (OverlapRing R Chart I i j))
        ((1 : OverlapRing R Chart I i j) ⊗ₜ[componentBase I.ideal i]
          GeneralLinearCoordinate.entry G.Index (componentBase I.ideal i) p q)) =
    (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).ideal.mkAlgHom
      (GeneralLinearCoordinate.entry G.Index (OverlapRing R Chart I i j) p q)
  rw [GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul]
  simp

/- The constructed left chart restriction preserves comultiplication in the
native overlap tensor square. -/
theorem quotientRestrictLeft_comul (i j : Chart)
    (a : (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord) :
    letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
    (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j).tensorMap
        (componentToOverlapLeft I.ideal i j).toRingHom
        (Coalgebra.comul (R := componentBase I.ideal i) a) =
      Coalgebra.comul (R := OverlapRing R Chart I i j)
        (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j a) := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  exact ScalarExtensionAlgHom.tensorMap_comul_of_baseChange_bialgHom
    (componentToOverlapLeft I.ideal i j).toRingHom
    (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j)
    (quotientRestrictLeftBialgHom O π hπ R₀ R M₀ G Chart I h i j)
    (quotientRestrictLeftBialgHom_one_tmul
      O π hπ R₀ R M₀ G Chart I h i j) a

/- Counit compatibility of the constructed left restriction. -/
theorem quotientRestrictLeft_counit (i j : Chart)
    (a : (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord) :
    letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
    Coalgebra.counit (R := OverlapRing R Chart I i j)
        (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j a) =
      algebraMap (componentBase I.ideal i) (OverlapRing R Chart I i j)
        (Coalgebra.counit (R := componentBase I.ideal i) a) := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  exact ScalarExtensionAlgHom.counit_of_baseChange_bialgHom
    (componentToOverlapLeft I.ideal i j).toRingHom
    (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j)
    (quotientRestrictLeftBialgHom O π hπ R₀ R M₀ G Chart I h i j)
    (quotientRestrictLeftBialgHom_one_tmul
      O π hπ R₀ R M₀ G Chart I h i j) a

/- Antipode compatibility of the constructed left restriction. -/
theorem quotientRestrictLeft_antipode (i j : Chart)
    (a : (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord) :
    letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
    quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j
        (HopfAlgebra.antipode (componentBase I.ideal i) a) =
      HopfAlgebra.antipode (OverlapRing R Chart I i j)
        (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j a) := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  exact ScalarExtensionAlgHom.antipode_of_baseChange_bialgHom
    (componentToOverlapLeft I.ideal i j).toRingHom
    (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j)
    (quotientRestrictLeftBialgHom O π hπ R₀ R M₀ G Chart I h i j)
    (quotientRestrictLeftBialgHom_one_tmul
      O π hπ R₀ R M₀ G Chart I h i j) a

/- The scalar extension of the right restriction is a bialgebra homomorphism;
the proved full-overlap equality supplies the final bialgebra cast into the
chosen left overlap group. -/
noncomputable def quotientRestrictRightBialgHom (i j : Chart)
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j) :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
    ((quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).baseChange
      (OverlapRing R Chart I i j)).Coord →ₐc[OverlapRing R Chart I i j]
        (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord := by
  let D := quotientComponents O π hπ R₀ R M₀ G Chart I h
  let A := quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientBialgEquiv
    (RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
    A.rightEquiv
  have heq :
      LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A =
        RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A :=
    representedFullOverlapEquality O π hπ R₀ R M₀ G Chart I h i j E
  let cast :
      (RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord
        ≃ₐc[OverlapRing R Chart I i j]
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord :=
    AffineGroupHopf.ClosedSubgroup.castBialgEquiv heq.symm
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionBialgHom
    (D.HLocal j) (OverlapRing R Chart I i j) (e.trans cast)

/- The source-ordered reduced-overlap path gives the same bialgebra
homomorphism after the named nilpotent-thickening theorem has supplied the
full equality of the two constructed overlap groups. -/
noncomputable def quotientRestrictRightBialgHomOfReduced (i j : Chart)
    (reduced : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
        G.toSourceData
        (quotientComponents O π hπ R₀ R M₀ G Chart I h)
        (quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j)) :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
    ((quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).baseChange
      (OverlapRing R Chart I i j)).Coord →ₐc[OverlapRing R Chart I i j]
        (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord := by
  let D := quotientComponents O π hπ R₀ R M₀ G Chart I h
  let A := quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientBialgEquiv
    (RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
    A.rightEquiv
  have heq :
      LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A =
        RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A :=
    representedFullOverlapEquality_ofReduced O π hπ R₀ R M₀ G Chart I h
      i j reduced thickening
  let cast :
      (RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord
        ≃ₐc[OverlapRing R Chart I i j]
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord :=
    AffineGroupHopf.ClosedSubgroup.castBialgEquiv heq.symm
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionBialgHom
    (D.HLocal j) (OverlapRing R Chart I i j) (e.trans cast)

/- The scalar extension of the right restriction evaluates to the constructed
right restriction datum.  The proof goes through the generic bridge lemma so
that neither construction has to be unfolded at this diagram; unfolding them
here is what previously made kernel type checking intractable. -/
@[simp]
theorem quotientRestrictRightBialgHom_one_tmul (i j : Chart)
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (a : (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord) :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
    quotientRestrictRightBialgHom O π hπ R₀ R M₀ G Chart I h i j E
        ((1 : OverlapRing R Chart I i j) ⊗ₜ[componentBase I.ideal j] a) =
      quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j E a := by
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  let D := quotientComponents O π hπ R₀ R M₀ G Chart I h
  let A := quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  let eb := AffineGroupHopf.ClosedSubgroup.transportQuotientBialgEquiv
    (RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
    A.rightEquiv
  have heq :
      LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A =
        RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A :=
    representedFullOverlapEquality O π hπ R₀ R M₀ G Chart I h i j E
  let castb :
      (RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord
        ≃ₐc[OverlapRing R Chart I i j]
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord :=
    AffineGroupHopf.ClosedSubgroup.castBialgEquiv heq.symm
  let ea := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.rightEquiv
    (RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
  let casta :
      (RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord
        ≃ₐ[OverlapRing R Chart I i j]
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord :=
    AlgEquiv.cast (A := fun K : A.Ambient.ClosedSubgroup => K.toAffineGroup.Coord)
      heq.symm
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionBialgHom_one_tmul_eq_hom
    (D.HLocal j) (OverlapRing R Chart I i j) (eb.trans castb) (ea.trans casta)
    (fun x => AffineGroupHopf.ClosedSubgroup.transport_trans_cast_apply_v431
      _ _ heq.symm x) a

/- The reduced-overlap bialgebra restriction evaluates to the right
restriction datum constructed from reduced equality plus nilpotent
thickening. -/
@[simp]
theorem quotientRestrictRightBialgHomOfReduced_one_tmul (i j : Chart)
    (reduced : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
        G.toSourceData
        (quotientComponents O π hπ R₀ R M₀ G Chart I h)
        (quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j))
    (a : (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord) :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
    quotientRestrictRightBialgHomOfReduced O π hπ R₀ R M₀ G Chart I h
        i j reduced thickening
        ((1 : OverlapRing R Chart I i j) ⊗ₜ[componentBase I.ideal j] a) =
      quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
        i j reduced thickening a := by
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  let D := quotientComponents O π hπ R₀ R M₀ G Chart I h
  let A := quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  let eb := AffineGroupHopf.ClosedSubgroup.transportQuotientBialgEquiv
    (RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
    A.rightEquiv
  have heq :
      LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A =
        RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A :=
    representedFullOverlapEquality_ofReduced O π hπ R₀ R M₀ G Chart I h
      i j reduced thickening
  let castb :
      (RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord
        ≃ₐc[OverlapRing R Chart I i j]
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord :=
    AffineGroupHopf.ClosedSubgroup.castBialgEquiv heq.symm
  let ea := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.rightEquiv
    (RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
  let casta :
      (RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord
        ≃ₐ[OverlapRing R Chart I i j]
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord :=
    AlgEquiv.cast (A := fun K : A.Ambient.ClosedSubgroup => K.toAffineGroup.Coord)
      heq.symm
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionBialgHom_one_tmul_eq_hom
    (D.HLocal j) (OverlapRing R Chart I i j) (eb.trans castb) (ea.trans casta)
    (fun x => AffineGroupHopf.ClosedSubgroup.transport_trans_cast_apply_v431
      _ _ heq.symm x) a

/- Restricting a represented global `GL` coordinate through the right component
closure and the reduced-overlap comparison gives the same coordinate in the
chosen left overlap ambient quotient. -/
theorem quotientRestrictRightDataOfReduced_mk_coordinateMap_entry (i j : Chart)
    (reduced : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
        G.toSourceData
        (quotientComponents O π hπ R₀ R M₀ G Chart I h)
        (quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j))
    (p q : G.Index) :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
    quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
        i j reduced thickening
        ((closedSubgroup O π hπ R₀ R M₀ G Chart I j (h j)).ideal.mkAlgHom
          (GeneralLinearCoordinate.coordinateMap G.Index R
            (componentBase I.ideal j)
            (GeneralLinearCoordinate.entry G.Index R p q))) =
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
        (quotientComponents O π hπ R₀ R M₀ G Chart I h)
        (quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j)).ideal.mkAlgHom
        (GeneralLinearCoordinate.entry G.Index (OverlapRing R Chart I i j) p q) := by
  let D := quotientComponents O π hπ R₀ R M₀ G Chart I h
  let A := quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  have heq :
      LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A =
        RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A :=
    representedFullOverlapEquality_ofReduced O π hπ R₀ R M₀ G Chart I h
      i j reduced thickening
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.rightEquiv
    (RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
  let cast :
      (RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord
        ≃ₐ[OverlapRing R Chart I i j]
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord :=
    AlgEquiv.cast (A := fun K : A.Ambient.ClosedSubgroup => K.toAffineGroup.Coord)
      heq.symm
  change AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom
      (D.HLocal j) (OverlapRing R Chart I i j) (e.trans cast)
      ((D.HLocal j).ideal.mkAlgHom
        (GeneralLinearCoordinate.coordinateMap G.Index R
          (componentBase I.ideal j)
          (GeneralLinearCoordinate.entry G.Index R p q))) =
    (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).ideal.mkAlgHom
      (GeneralLinearCoordinate.entry G.Index (OverlapRing R Chart I i j) p q)
  rw [GeneralLinearCoordinate.coordinateMap_entry,
    AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_mkAlgHom]
  change (e.trans cast)
      ((RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j).ideal.mkAlgHom
        ((1 : OverlapRing R Chart I i j) ⊗ₜ[componentBase I.ideal j]
          GeneralLinearCoordinate.entry G.Index (componentBase I.ideal j) p q)) =
    (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).ideal.mkAlgHom
      (GeneralLinearCoordinate.entry G.Index (OverlapRing R Chart I i j) p q)
  rw [AlgEquiv.trans_apply, AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv_mkAlgHom]
  change cast
      ((RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).ideal.mkAlgHom
        ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv G.Index
          (componentBase I.ideal j) (OverlapRing R Chart I i j))
          ((1 : OverlapRing R Chart I i j) ⊗ₜ[componentBase I.ideal j]
            GeneralLinearCoordinate.entry G.Index (componentBase I.ideal j) p q))) =
    (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).ideal.mkAlgHom
      (GeneralLinearCoordinate.entry G.Index (OverlapRing R Chart I i j) p q)
  rw [GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul]
  rw [AffineGroupHopf.ClosedSubgroup.castQuotientCoord_mkAlgHom]
  rw [GeneralLinearCoordinate.coordinateMap_entry]
  simp

/- Native tensor-square comultiplication compatibility on the right chart. -/
theorem quotientRestrictRight_comul (i j : Chart)
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (a : (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord) :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
    (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j E).tensorMap
        (componentToOverlapRight I.ideal i j).toRingHom
        (Coalgebra.comul (R := componentBase I.ideal j) a) =
      Coalgebra.comul (R := OverlapRing R Chart I i j)
        (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j E a) := by
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  exact ScalarExtensionAlgHom.tensorMap_comul_of_baseChange_bialgHom
    (componentToOverlapRight I.ideal i j).toRingHom
    (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j E)
    (quotientRestrictRightBialgHom O π hπ R₀ R M₀ G Chart I h i j E)
    (quotientRestrictRightBialgHom_one_tmul
      O π hπ R₀ R M₀ G Chart I h i j E) a

/- Native tensor-square comultiplication compatibility on the source-ordered
reduced-overlap path. -/
theorem quotientRestrictRightOfReduced_comul (i j : Chart)
    (reduced : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
        G.toSourceData
        (quotientComponents O π hπ R₀ R M₀ G Chart I h)
        (quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j))
    (a : (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord) :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
    (quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
        i j reduced thickening).tensorMap
        (componentToOverlapRight I.ideal i j).toRingHom
        (Coalgebra.comul (R := componentBase I.ideal j) a) =
      Coalgebra.comul (R := OverlapRing R Chart I i j)
        (quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
          i j reduced thickening a) := by
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  exact ScalarExtensionAlgHom.tensorMap_comul_of_baseChange_bialgHom
    (componentToOverlapRight I.ideal i j).toRingHom
    (quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
      i j reduced thickening)
    (quotientRestrictRightBialgHomOfReduced O π hπ R₀ R M₀ G Chart I h
      i j reduced thickening)
    (quotientRestrictRightBialgHomOfReduced_one_tmul
      O π hπ R₀ R M₀ G Chart I h i j reduced thickening) a

/- Counit compatibility on the right chart. -/
theorem quotientRestrictRight_counit (i j : Chart)
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (a : (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord) :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
    Coalgebra.counit (R := OverlapRing R Chart I i j)
        (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j E a) =
      algebraMap (componentBase I.ideal j) (OverlapRing R Chart I i j)
        (Coalgebra.counit (R := componentBase I.ideal j) a) := by
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  exact ScalarExtensionAlgHom.counit_of_baseChange_bialgHom
    (componentToOverlapRight I.ideal i j).toRingHom
    (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j E)
    (quotientRestrictRightBialgHom O π hπ R₀ R M₀ G Chart I h i j E)
    (quotientRestrictRightBialgHom_one_tmul
      O π hπ R₀ R M₀ G Chart I h i j E) a

/- Counit compatibility on the source-ordered reduced-overlap path. -/
theorem quotientRestrictRightOfReduced_counit (i j : Chart)
    (reduced : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
        G.toSourceData
        (quotientComponents O π hπ R₀ R M₀ G Chart I h)
        (quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j))
    (a : (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord) :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
    Coalgebra.counit (R := OverlapRing R Chart I i j)
        (quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
          i j reduced thickening a) =
      algebraMap (componentBase I.ideal j) (OverlapRing R Chart I i j)
        (Coalgebra.counit (R := componentBase I.ideal j) a) := by
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  exact ScalarExtensionAlgHom.counit_of_baseChange_bialgHom
    (componentToOverlapRight I.ideal i j).toRingHom
    (quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
      i j reduced thickening)
    (quotientRestrictRightBialgHomOfReduced O π hπ R₀ R M₀ G Chart I h
      i j reduced thickening)
    (quotientRestrictRightBialgHomOfReduced_one_tmul
      O π hπ R₀ R M₀ G Chart I h i j reduced thickening) a

/- Antipode compatibility on the right chart. -/
theorem quotientRestrictRight_antipode (i j : Chart)
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (a : (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord) :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
    quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j E
        (HopfAlgebra.antipode (componentBase I.ideal j) a) =
      HopfAlgebra.antipode (OverlapRing R Chart I i j)
        (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j E a) := by
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  exact ScalarExtensionAlgHom.antipode_of_baseChange_bialgHom
    (componentToOverlapRight I.ideal i j).toRingHom
    (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j E)
    (quotientRestrictRightBialgHom O π hπ R₀ R M₀ G Chart I h i j E)
    (quotientRestrictRightBialgHom_one_tmul
      O π hπ R₀ R M₀ G Chart I h i j E) a

/- Antipode compatibility on the source-ordered reduced-overlap path. -/
theorem quotientRestrictRightOfReduced_antipode (i j : Chart)
    (reduced : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
        G.toSourceData
        (quotientComponents O π hπ R₀ R M₀ G Chart I h)
        (quotientOverlapAmbient O π hπ R₀ R M₀ G Chart I h i j))
    (a : (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord) :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
    quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
        i j reduced thickening
        (HopfAlgebra.antipode (componentBase I.ideal j) a) =
      HopfAlgebra.antipode (OverlapRing R Chart I i j)
        (quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
          i j reduced thickening a) := by
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  exact ScalarExtensionAlgHom.antipode_of_baseChange_bialgHom
    (componentToOverlapRight I.ideal i j).toRingHom
    (quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
      i j reduced thickening)
    (quotientRestrictRightBialgHomOfReduced O π hπ R₀ R M₀ G Chart I h
      i j reduced thickening)
    (quotientRestrictRightBialgHomOfReduced_one_tmul
      O π hπ R₀ R M₀ G Chart I h i j reduced thickening) a

end AE3RepresentedComponentPiClosure

end VasiuICM
