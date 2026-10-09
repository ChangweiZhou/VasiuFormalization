import RequestProject.Crystalline.IntrinsicDrinfeldBasisRepresentation
import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! # The actual closed basis scheme in the torsion-pair scheme

This exposes the already constructed ideal equalizer on the literal intrinsic
torsion-pair carrier. Its factorization property holds for arbitrary test
schemes, and will identify it with the clopen section-basis locus.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

abbrev torsionPairCarrier (n : ℕ) : Scheme.{u} :=
  pullback (G.torsion n).hom (G.torsion n).hom

def torsionPairStruct (n : ℕ) : G.torsionPairCarrier n ⟶ Spec (CommRingCat.of R) :=
  pullback.fst (G.torsion n).hom (G.torsion n).hom ≫ (G.torsion n).hom

def torsionPairLeft (n : ℕ) : SchemeHomOver (G.torsionPairStruct n) G.hom :=
  ⟨pullback.fst (G.torsion n).hom (G.torsion n).hom ≫ G.torsionIncl n, by
    rw [Category.assoc, G.torsionIncl_comp_hom]
    rfl⟩

def torsionPairRight (n : ℕ) : SchemeHomOver (G.torsionPairStruct n) G.hom :=
  ⟨pullback.snd (G.torsion n).hom (G.torsion n).hom ≫ G.torsionIncl n, by
    rw [Category.assoc, G.torsionIncl_comp_hom]
    exact pullback.condition.symm⟩

instance torsionPairStruct_finite (n : ℕ) [IsFinite (G.torsion n).hom] :
    IsFinite (G.torsionPairStruct n) := by
  dsimp only [torsionPairStruct]
  infer_instance

instance torsionPairStruct_etale (n : ℕ) [Etale (G.torsion n).hom] :
    Etale (G.torsionPairStruct n) := by
  dsimp only [torsionPairStruct]
  infer_instance

variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable (n : ℕ) [IsFinite (G.torsion n).hom] [Etale (G.torsion n).hom]

theorem exists_torsionPairBasisIdeal :
    ∃ J : (G.torsionPairCarrier n).IdealSheafData,
      ∀ {T : Scheme.{u}} (v : T ⟶ G.torsionPairCarrier n), J.comap v = ⊥ ↔
        G.IsDrinfeldBasisOver n (v ≫ G.torsionPairStruct n)
          (schemeHomOverComp v rfl (G.torsionPairLeft n))
          (schemeHomOverComp v rfl (G.torsionPairRight n)) := by
  haveI : IsFinite (G.toAnthropicRelativeGroupLaw.schemeKerStr n) :=
    (G.toAnthropicRelativeGroupLaw_schemeKerStr_property (@IsFinite) n).mpr inferInstance
  haveI : Flat (G.toAnthropicRelativeGroupLaw.schemeKerStr n) :=
    (G.toAnthropicRelativeGroupLaw_schemeKerStr_property (@Flat) n).mpr inferInstance
  haveI : LocallyOfFinitePresentation (G.toAnthropicRelativeGroupLaw.schemeKerStr n) :=
    (G.toAnthropicRelativeGroupLaw_schemeKerStr_property (@LocallyOfFinitePresentation) n).mpr
      inferInstance
  exact G.toAnthropicRelativeGroupLaw.exists_idealSheafData_comap_eq_bot_iff_isDrinfeldBasisOver
    n (G.torsionPairStruct n) (G.torsionPairLeft n) (G.torsionPairRight n)

def torsionPairBasisIdeal : (G.torsionPairCarrier n).IdealSheafData :=
  Classical.choose (G.exists_torsionPairBasisIdeal n)

theorem torsionPairBasisIdeal_comap_eq_bot_iff {T : Scheme.{u}}
    (v : T ⟶ G.torsionPairCarrier n) :
    (G.torsionPairBasisIdeal n).comap v = ⊥ ↔
      G.IsDrinfeldBasisOver n (v ≫ G.torsionPairStruct n)
        (schemeHomOverComp v rfl (G.torsionPairLeft n))
        (schemeHomOverComp v rfl (G.torsionPairRight n)) :=
  Classical.choose_spec (G.exists_torsionPairBasisIdeal n) v

abbrev intrinsicBasisScheme : Scheme.{u} := (G.torsionPairBasisIdeal n).subscheme

def intrinsicBasisSchemeIncl : G.intrinsicBasisScheme n ⟶ G.torsionPairCarrier n :=
  (G.torsionPairBasisIdeal n).subschemeι

instance intrinsicBasisSchemeIncl_closed : IsClosedImmersion (G.intrinsicBasisSchemeIncl n) := by
  dsimp [intrinsicBasisSchemeIncl]
  infer_instance

instance intrinsicBasisScheme_finite :
    IsFinite (G.intrinsicBasisSchemeIncl n ≫ G.torsionPairStruct n) := inferInstance

instance intrinsicBasisScheme_affine : IsAffine (G.intrinsicBasisScheme n) :=
  isAffine_of_isAffineHom (G.intrinsicBasisSchemeIncl n ≫ G.torsionPairStruct n)

/-- The closed basis scheme classifies the actual divisor equality on every test scheme. -/
theorem intrinsicBasisScheme_factor_iff {T : Scheme.{u}} (v : T ⟶ G.torsionPairCarrier n) :
    (∃! w : T ⟶ G.intrinsicBasisScheme n, w ≫ G.intrinsicBasisSchemeIncl n = v) ↔
      G.IsDrinfeldBasisOver n (v ≫ G.torsionPairStruct n)
        (schemeHomOverComp v rfl (G.torsionPairLeft n))
        (schemeHomOverComp v rfl (G.torsionPairRight n)) := by
  rw [← G.torsionPairBasisIdeal_comap_eq_bot_iff n v]
  constructor
  · rintro ⟨w, hw, _⟩
    rw [← hw]
    exact AnthropicBasisRepresentationAux.comap_comp_subschemeι_eq_bot _ w
  · intro hv
    obtain ⟨w, hw⟩ := AnthropicBasisRepresentationAux.exists_fac_of_comap_eq_bot _ v hv
    exact ⟨w, hw, fun w' hw' => (cancel_mono (G.intrinsicBasisSchemeIncl n)).mp
      (hw'.trans hw.symm)⟩

end VasiuICM.CommGroupSchemeOver
