import RequestProject.Vasiu.StandardModularIntegralModels
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Actual p-adic levels for fixed standard modular models

For a fixed standard integral model over `Z_(p)`, this module constructs the
canonical scalar maps to `Z_p` and `Q_p`, maps integral points through the
actual generic-fibre comparison, proves that map injective, and defines its
range as the literal subgroup `G(Z_p) <= G(Q_p)`.

This replaces the wrong ambient type of the legacy
`IntegralModelAtP.rationalIntegralLevel`, which is a subgroup of `G(Q)`.
Compactness and the away-from-`p` finite-adelic factor are later edges.
-/

namespace VasiuICM

/-- Prime-to-`p` integers are units in the `p`-adic integers. -/
theorem isUnit_padicIntCast_of_mem_intPrimeCompl
    (p : ℕ) [Fact p.Prime] (y : intPrimeCompl p (Fact.out)) :
    IsUnit ((algebraMap ℤ ℤ_[p]) (y : ℤ)) := by
  rw [PadicInt.isUnit_iff]
  apply le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
  change ¬ ‖((y : ℤ) : ℤ_[p])‖ < 1
  rw [PadicInt.norm_intCast_lt_one_iff]
  exact y.2

/-- The canonical localization map `Z_(p) -> Z_p`. -/
noncomputable def intLocalizedAtToPadicInt
    (p : ℕ) [Fact p.Prime] :
    IntLocalizedAt p (Fact.out) →+* ℤ_[p] := by
  exact IsLocalization.lift
    (isUnit_padicIntCast_of_mem_intPrimeCompl p)

/-- The canonical map `Z_(p) -> Q_p`, obtained through `Q`. -/
noncomputable def intLocalizedAtToPadic
    (p : ℕ) [Fact p.Prime] :
    IntLocalizedAt p (Fact.out) →+* ℚ_[p] := by
  exact (algebraMap ℚ ℚ_[p]).comp (intLocalizedAtToRat p (Fact.out))

/-- The two canonical routes `Z_(p) -> Q_p`, through `Z_p` and through `Q`,
agree. -/
theorem padicInt_inclusion_comp_intLocalizedAtToPadicInt
    (p : ℕ) [Fact p.Prime] :
    (algebraMap ℤ_[p] ℚ_[p]).comp
        (intLocalizedAtToPadicInt p) =
      intLocalizedAtToPadic p := by
  apply IsLocalization.ringHom_ext (intPrimeCompl p (Fact.out))
  ext z
  simp [intLocalizedAtToPadicInt, intLocalizedAtToPadic,
    intLocalizedAtToRat]

namespace FixedStandardIntegralModelAtP

section

variable (p : ℕ) [Fact p.Prime]

noncomputable local instance intLocalizedAtPadicIntAlgebra :
    Algebra (IntLocalizedAt p (Fact.out)) ℤ_[p] :=
  RingHom.toAlgebra (intLocalizedAtToPadicInt p)

noncomputable local instance intLocalizedAtPadicAlgebra :
    Algebra (IntLocalizedAt p (Fact.out)) ℚ_[p] :=
  RingHom.toAlgebra (intLocalizedAtToPadic p)

local instance intLocalizedAtPadicIntPadicTower :
    IsScalarTower (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p] :=
  IsScalarTower.of_algebraMap_eq'
    (padicInt_inclusion_comp_intLocalizedAtToPadicInt p).symm

local instance intLocalizedAtRatPadicTower :
    IsScalarTower (IntLocalizedAt p (Fact.out)) ℚ ℚ_[p] :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- Integral `p`-adic points map to the rational group's `Q_p`-points through
the actual generic-fibre comparison. -/
noncomputable def padicIntegralPointsMap {G : AffineGroupHopf ℚ}
    (M : FixedStandardIntegralModelAtP p (Fact.out) G) :
    M.model.Points ℤ_[p] →* G.Points ℚ_[p] :=
  (AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
      M.genericFibreComparison).comp
    ((AffineGroupHopf.pointsBaseChangeEquiv M.model ℚ ℚ_[p]).symm.toMonoidHom.comp
      (AffineGroupHopf.Points.mapAlg M.model
        (IsScalarTower.toAlgHom (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p])))

/-- Extension of scalars from `Z_p` to `Q_p` is injective on represented
points. -/
theorem padicInt_pointsMap_injective
    (H : AffineGroupHopf (IntLocalizedAt p (Fact.out))) :
    Function.Injective
      (AffineGroupHopf.Points.mapAlg H
        (IsScalarTower.toAlgHom (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p])) := by
  intro f g hfg
  apply AffineGroupHopf.Points.ext
  intro x
  apply PadicInt.ext
  exact congrArg (fun q : H.Points ℚ_[p] => q x) hfg

/-- The actual map `G(Z_p) -> G(Q_p)` is injective. -/
theorem padicIntegralPointsMap_injective {G : AffineGroupHopf ℚ}
    (M : FixedStandardIntegralModelAtP p (Fact.out) G) :
    Function.Injective (padicIntegralPointsMap p M) :=
  (M.genericFibreComparison_isIsomorphism.pointsMulEquiv ℚ_[p]).injective.comp
    ((AffineGroupHopf.pointsBaseChangeEquiv M.model ℚ ℚ_[p]).symm.injective.comp
      (padicInt_pointsMap_injective p M.model))

/-- Integral-point extension is natural along a morphism of fixed models whose
generic fibre is the specified rational morphism. -/
theorem padicIntegralPointsMap_naturality
    {G H : AffineGroupHopf ℚ}
    (MG : FixedStandardIntegralModelAtP p (Fact.out) G)
    (MH : FixedStandardIntegralModelAtP p (Fact.out) H)
    (fZ : AffineGroupHopf.Hom MG.model MH.model)
    (fQ : AffineGroupHopf.Hom G H)
    (compatibility :
      AffineGroupHopf.Hom.comp MH.genericFibreComparison (fZ.baseChange ℚ) =
        AffineGroupHopf.Hom.comp fQ MG.genericFibreComparison)
    (x : MG.model.Points ℤ_[p]) :
    MH.padicIntegralPointsMap p
        (AffineGroupHopf.Hom.pointsMap (A := ℤ_[p]) fZ x) =
      AffineGroupHopf.Hom.pointsMap (A := ℚ_[p]) fQ
        (MG.padicIntegralPointsMap p x) := by
  have hbase :
      (AffineGroupHopf.pointsBaseChangeEquiv MH.model ℚ ℚ_[p]).symm
          (AffineGroupHopf.Points.mapAlg MH.model
            (IsScalarTower.toAlgHom
              (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p])
            (AffineGroupHopf.Hom.pointsMap (A := ℤ_[p]) fZ x)) =
        AffineGroupHopf.Hom.pointsMap (A := ℚ_[p]) (fZ.baseChange ℚ)
          ((AffineGroupHopf.pointsBaseChangeEquiv MG.model ℚ ℚ_[p]).symm
            (AffineGroupHopf.Points.mapAlg MG.model
              (IsScalarTower.toAlgHom
                (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p]) x)) := by
    apply (AffineGroupHopf.pointsBaseChangeEquiv MH.model ℚ ℚ_[p]).injective
    rw [MulEquiv.apply_symm_apply,
      AffineGroupHopf.pointsBaseChangeEquiv_naturality,
      MulEquiv.apply_symm_apply]
    apply AffineGroupHopf.Points.ext
    intro b
    rfl
  change
    AffineGroupHopf.Hom.pointsMap (A := ℚ_[p]) MH.genericFibreComparison
        ((AffineGroupHopf.pointsBaseChangeEquiv MH.model ℚ ℚ_[p]).symm
          (AffineGroupHopf.Points.mapAlg MH.model
            (IsScalarTower.toAlgHom
              (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p])
            (AffineGroupHopf.Hom.pointsMap (A := ℤ_[p]) fZ x))) =
      AffineGroupHopf.Hom.pointsMap (A := ℚ_[p]) fQ
        (AffineGroupHopf.Hom.pointsMap (A := ℚ_[p]) MG.genericFibreComparison
          ((AffineGroupHopf.pointsBaseChangeEquiv MG.model ℚ ℚ_[p]).symm
            (AffineGroupHopf.Points.mapAlg MG.model
              (IsScalarTower.toAlgHom
                (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p]) x)))
  rw [hbase]
  apply AffineGroupHopf.Points.ext
  intro a
  have hcompat := congrArg
    (fun q => AffineGroupHopf.Hom.pointsMap (A := ℚ_[p]) q
      ((AffineGroupHopf.pointsBaseChangeEquiv MG.model ℚ ℚ_[p]).symm
        (AffineGroupHopf.Points.mapAlg MG.model
          (IsScalarTower.toAlgHom
            (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p]) x))) compatibility
  simpa [AffineGroupHopf.Hom.pointsMap_comp,
    AffineGroupHopf.Hom.pointsMap_apply,
    AffineGroupHopf.Points.mapAlg_apply] using congrArg (fun z => z a) hcompat

/-- The actual p-adic integral level `G(Z_p) <= G(Q_p)` attached to a fixed
standard integral model. -/
noncomputable def padicIntegralLevel {G : AffineGroupHopf ℚ}
    (M : FixedStandardIntegralModelAtP p (Fact.out) G) :
    Subgroup (G.Points ℚ_[p]) :=
  (padicIntegralPointsMap p M).range

/-- An integral morphism between fixed standard models carries the actual
`p`-adic integral level into the target level when its generic fibre is the
specified rational morphism. -/
theorem map_padicIntegralLevel_le
    {G H : AffineGroupHopf ℚ}
    (MG : FixedStandardIntegralModelAtP p (Fact.out) G)
    (MH : FixedStandardIntegralModelAtP p (Fact.out) H)
    (fZ : AffineGroupHopf.Hom MG.model MH.model)
    (fQ : AffineGroupHopf.Hom G H)
    (compatibility :
      AffineGroupHopf.Hom.comp MH.genericFibreComparison (fZ.baseChange ℚ) =
        AffineGroupHopf.Hom.comp fQ MG.genericFibreComparison) :
    (MG.padicIntegralLevel p).map
        (AffineGroupHopf.Hom.pointsMap (A := ℚ_[p]) fQ) ≤
      MH.padicIntegralLevel p := by
  have pointsMap_padicIntegralPointsMap
      (x : MG.model.Points ℤ_[p]) :
      MH.padicIntegralPointsMap p
          (AffineGroupHopf.Hom.pointsMap (A := ℤ_[p]) fZ x) =
        AffineGroupHopf.Hom.pointsMap (A := ℚ_[p]) fQ
          (MG.padicIntegralPointsMap p x) := by
    have hbase :
        (AffineGroupHopf.pointsBaseChangeEquiv MH.model ℚ ℚ_[p]).symm
            (AffineGroupHopf.Points.mapAlg MH.model
              (IsScalarTower.toAlgHom (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p])
              (AffineGroupHopf.Hom.pointsMap (A := ℤ_[p]) fZ x)) =
          AffineGroupHopf.Hom.pointsMap (A := ℚ_[p]) (fZ.baseChange ℚ)
            ((AffineGroupHopf.pointsBaseChangeEquiv MG.model ℚ ℚ_[p]).symm
              (AffineGroupHopf.Points.mapAlg MG.model
                (IsScalarTower.toAlgHom
                  (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p]) x)) := by
      apply (AffineGroupHopf.pointsBaseChangeEquiv MH.model ℚ ℚ_[p]).injective
      rw [MulEquiv.apply_symm_apply,
        AffineGroupHopf.pointsBaseChangeEquiv_naturality,
        MulEquiv.apply_symm_apply]
      apply AffineGroupHopf.Points.ext
      intro b
      rfl
    change
      AffineGroupHopf.Hom.pointsMap (A := ℚ_[p]) MH.genericFibreComparison
          ((AffineGroupHopf.pointsBaseChangeEquiv MH.model ℚ ℚ_[p]).symm
            (AffineGroupHopf.Points.mapAlg MH.model
              (IsScalarTower.toAlgHom
                (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p])
              (AffineGroupHopf.Hom.pointsMap (A := ℤ_[p]) fZ x))) =
        AffineGroupHopf.Hom.pointsMap (A := ℚ_[p]) fQ
          (AffineGroupHopf.Hom.pointsMap (A := ℚ_[p]) MG.genericFibreComparison
            ((AffineGroupHopf.pointsBaseChangeEquiv MG.model ℚ ℚ_[p]).symm
              (AffineGroupHopf.Points.mapAlg MG.model
                (IsScalarTower.toAlgHom
                  (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p]) x)))
    rw [hbase]
    apply AffineGroupHopf.Points.ext
    intro a
    have hcompat := congrArg
      (fun q => AffineGroupHopf.Hom.pointsMap (A := ℚ_[p]) q
        ((AffineGroupHopf.pointsBaseChangeEquiv MG.model ℚ ℚ_[p]).symm
          (AffineGroupHopf.Points.mapAlg MG.model
            (IsScalarTower.toAlgHom
              (IntLocalizedAt p (Fact.out)) ℤ_[p] ℚ_[p]) x))) compatibility
    simpa [AffineGroupHopf.Hom.pointsMap_comp,
      AffineGroupHopf.Hom.pointsMap_apply,
      AffineGroupHopf.Points.mapAlg_apply] using congrArg (fun z => z a) hcompat
  rintro g ⟨x, hx, rfl⟩
  obtain ⟨xZ, rfl⟩ := hx
  refine ⟨AffineGroupHopf.Hom.pointsMap (A := ℤ_[p]) fZ xZ, ?_⟩
  exact pointsMap_padicIntegralPointsMap xZ

end
end FixedStandardIntegralModelAtP
end VasiuICM
