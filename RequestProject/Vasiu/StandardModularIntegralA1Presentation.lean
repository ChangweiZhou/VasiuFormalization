import RequestProject.Vasiu.StandardModularIntegralA1
import RequestProject.Vasiu.StandardModularGroupModels

set_option backward.isDefEq.respectTransparency false

namespace VasiuICM
namespace StandardModularIntegralA1Presentation

open scoped TensorProduct

universe u

variable (R : Type u) [CommRing R] [IsDomain R]

noncomputable abbrev GL2 : AffineGroupHopf R :=
  GeneralLinearCoordinate.affineGroup (Fin 2) R

/-!
# The integral split rank-one presentation of standard `GL₂`

This is the source-facing integral prerequisite for the missing SGA 3 bridge.
Every field below is a statement about the represented `GL₂` over the actual
domain `R`: the torus and root maps are the represented matrix maps, their
closedness is surjectivity on coordinate rings, and generation is the proved
principal-cell calculation.  The rank-one component is the actual coroot and
the actual algebra-valued Chevalley identities from
`StandardModularIntegralA1`.

This package is intentionally not a reductivity predicate and does not contain
the conclusion of the missing bridge as a field.
-/

structure Presentation where
  flat : Module.Flat R (GL2 R).Coord
  torus : AffineGroupHopf.Hom (splitTorus R 2) (GL2 R)
  torus_surjective :
    Function.Surjective
      (torus : (GL2 R).Coord → (splitTorus R 2).Coord)
  upperRoot :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R) (GL2 R)
  lowerRoot :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R) (GL2 R)
  upperRoot_surjective :
    Function.Surjective (upperRoot : (GL2 R).Coord → Polynomial R)
  lowerRoot_surjective :
    Function.Surjective (lowerRoot : (GL2 R).Coord → Polynomial R)
  upperRoot_weight :
    AffineGroupHopf.torusConjugationMap torus upperRoot =
      AffineGroupHopf.rootWeightMap GL2SplitReductive.upperWeight upperRoot
  lowerRoot_weight :
    AffineGroupHopf.torusConjugationMap torus lowerRoot =
      AffineGroupHopf.rootWeightMap GL2SplitReductive.lowerWeight lowerRoot
  generated : ∀ H : (GL2 R).ClosedSubgroup,
    (∀ a ∈ H.ideal.toIdeal, torus a = 0) →
    (∀ a ∈ H.ideal.toIdeal, upperRoot a = 0) →
    (∀ a ∈ H.ideal.toIdeal, lowerRoot a = 0) →
    H.ideal.toIdeal = ⊥
  rankOne : StandardModularIntegralA1.Datum R

/-- The actual integral presentation of the standard represented `GL₂`. -/
noncomputable def standard : Presentation R where
  flat := StandardModularModelIdentification.generalLinearTwo_flat R
  torus := GL2SplitReductive.diagonalTorus
  torus_surjective := GL2SplitReductive.diagonalTorus_surjective
  upperRoot := GL2SplitReductive.upperRoot
  lowerRoot := GL2SplitReductive.lowerRoot
  upperRoot_surjective := GL2SplitReductive.upperRoot_surjective
  lowerRoot_surjective := GL2SplitReductive.lowerRoot_surjective
  upperRoot_weight := GL2SplitReductive.upperRoot_weight
  lowerRoot_weight := GL2SplitReductive.lowerRoot_weight
  generated := GL2SplitReductive.generated_by_diagonal_and_roots
  rankOne := StandardModularIntegralA1.standardDatum R

section BaseChange

variable (S : Type u) [CommRing S] [IsDomain S] [Algebra R S]

noncomputable local instance fieldGL2Hopf :
    HopfAlgebra S (GeneralLinearCoordinate.Coordinate (Fin 2) S) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) S

omit [IsDomain R] [IsDomain S] in
/-- Mathlib Dec 2026 helper (clean instances for `exact`). -/
theorem additiveGroupBaseChange_one_tmul_one :
    additiveGroupBaseChangeEquiv R S ((1 : S) ⊗ₜ[R] (1 : Polynomial R)) = 1 := by
  rw [← Algebra.TensorProduct.one_def, map_one]

omit [IsDomain R] [IsDomain S] in
/-- Mathlib Dec 2026 helper (clean instances for `exact`). -/
theorem additiveGroupBaseChange_one_tmul_zero :
    additiveGroupBaseChangeEquiv R S ((1 : S) ⊗ₜ[R] (0 : Polynomial R)) = 0 := by
  rw [TensorProduct.tmul_zero, map_zero]

omit [IsDomain R] [IsDomain S] in
/-- Mathlib Dec 2026 helper (clean instances for `exact`). -/
theorem additiveGroupBaseChange_zero :
    additiveGroupBaseChangeEquiv R S (0 : S ⊗[R] Polynomial R) = 0 :=
  map_zero _

/-! The two opposite root maps commute with the canonical represented scalar
extension equivalences.  These equalities are proved on the actual matrix
coordinate generators, so they can be used to transport the integral
presentation to exact field fibres. -/
theorem upperRoot_baseChange_to_standard :
    AffineGroupHopf.Hom.comp
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) R S).symm.toBialgHom
        (AffineGroupHopf.Hom.comp
          (AffineGroupHopf.Hom.baseChange S
            (GL2SplitReductive.upperRoot (R := R)))
          (additiveGroupBaseChangeEquiv R S).toBialgHom) =
      GL2SplitReductive.upperRoot (R := S) := by
  apply BialgHom.coe_toAlgHom_injective
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  simp only [AffineGroupHopf.Hom.comp, BialgHom.comp_toAlgHom,
    AlgHom.comp_apply]
  change (additiveGroupBaseChangeEquiv R S)
      (AffineGroupHopf.Hom.baseChange S
        (GL2SplitReductive.upperRoot (R := R))
        ((GeneralLinearCoordinate.coordinateBaseChangeEquiv
          (Fin 2) R S).symm
          (GeneralLinearCoordinate.entry (Fin 2) S i j))) = _
  rw [GeneralLinearCoordinate.coordinateBaseChangeEquiv_symm_entry,
    AffineGroupHopf.Hom.baseChange_tmul,
    GL2SplitReductive.upperRoot_entry]
  change _ = GL2SplitReductive.upperRoot (R := S)
    (GeneralLinearCoordinate.entry (Fin 2) S i j)
  rw [GL2SplitReductive.upperRoot_entry]
  fin_cases i <;> fin_cases j
  all_goals simp
  all_goals first
    | exact additiveGroupBaseChange_one_tmul_one (R := R) (S := S)
    | exact additiveGroupBaseChangeEquiv_one_tmul_X R S
    | exact additiveGroupBaseChange_one_tmul_zero (R := R) (S := S)
    | exact additiveGroupBaseChange_zero (R := R) (S := S)
    | exact (Algebra.TensorProduct.one_def (R := R) (A := S) (B := Polynomial R)).symm

theorem lowerRoot_baseChange_to_standard :
    AffineGroupHopf.Hom.comp
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) R S).symm.toBialgHom
        (AffineGroupHopf.Hom.comp
          (AffineGroupHopf.Hom.baseChange S
            (GL2SplitReductive.lowerRoot (R := R)))
          (additiveGroupBaseChangeEquiv R S).toBialgHom) =
      GL2SplitReductive.lowerRoot (R := S) := by
  apply BialgHom.coe_toAlgHom_injective
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  simp only [AffineGroupHopf.Hom.comp, BialgHom.comp_toAlgHom,
    AlgHom.comp_apply]
  change (additiveGroupBaseChangeEquiv R S)
      (AffineGroupHopf.Hom.baseChange S
        (GL2SplitReductive.lowerRoot (R := R))
        ((GeneralLinearCoordinate.coordinateBaseChangeEquiv
          (Fin 2) R S).symm
          (GeneralLinearCoordinate.entry (Fin 2) S i j))) = _
  rw [GeneralLinearCoordinate.coordinateBaseChangeEquiv_symm_entry,
    AffineGroupHopf.Hom.baseChange_tmul,
    GL2SplitReductive.lowerRoot_entry]
  change _ = GL2SplitReductive.lowerRoot (R := S)
    (GeneralLinearCoordinate.entry (Fin 2) S i j)
  rw [GL2SplitReductive.lowerRoot_entry]
  fin_cases i <;> fin_cases j
  all_goals simp
  all_goals first
    | exact additiveGroupBaseChange_one_tmul_one (R := R) (S := S)
    | exact additiveGroupBaseChangeEquiv_one_tmul_X R S
    | exact additiveGroupBaseChange_one_tmul_zero (R := R) (S := S)
    | exact additiveGroupBaseChange_zero (R := R) (S := S)
    | exact (Algebra.TensorProduct.one_def (R := R) (A := S) (B := Polynomial R)).symm

theorem splitTorusBaseChange_zero_one :
    splitTorusBaseChangeEquiv R S 0
        ((1 : S) ⊗ₜ[R] (1 : R)) = (1 : S) := by
  change (Bialgebra.TensorProduct.rid R S S)
      ((1 : S) ⊗ₜ[R] (1 : R)) = _
  change (1 : R) • (1 : S) = _
  simp

theorem splitTorusBaseChange_one_T (n : ℤ) :
    splitTorusBaseChangeEquiv R S 1
        ((1 : S) ⊗ₜ[R]
          ((LaurentPolynomial.T n : LaurentPolynomial R) ⊗ₜ[R] (1 : R))) =
      (LaurentPolynomial.T n : LaurentPolynomial S) ⊗ₜ[S] (1 : S) := by
  change (tensorBialgEquivCongr (laurentBaseChangeBialgEquiv R S)
      (splitTorusBaseChangeEquiv R S 0))
    ((tensorBaseChangeBialgEquiv R S (LaurentPolynomial R)
      (splitTorus R 0).Coord)
      ((1 : S) ⊗ₜ[R]
        ((LaurentPolynomial.T n : LaurentPolynomial R) ⊗ₜ[R] (1 : R)))) = _
  have hinner := tensorBaseChangeBialgEquiv_tmul R S
    (LaurentPolynomial R) (splitTorus R 0).Coord
    (1 : S) (LaurentPolynomial.T n : LaurentPolynomial R) (1 : R)
  calc
    _ = (tensorBialgEquivCongr (laurentBaseChangeBialgEquiv R S)
        (splitTorusBaseChangeEquiv R S 0))
        (((1 : S) ⊗ₜ[R] (LaurentPolynomial.T n : LaurentPolynomial R)) ⊗ₜ[S]
          ((1 : S) ⊗ₜ[R] (1 : R))) := by
      exact congrArg (fun z =>
        (tensorBialgEquivCongr (laurentBaseChangeBialgEquiv R S)
          (splitTorusBaseChangeEquiv R S 0)) z) hinner
    _ = (LaurentPolynomial.T n : LaurentPolynomial S) ⊗ₜ[S]
        splitTorusBaseChangeEquiv R S 0
          ((1 : S) ⊗ₜ[R] (1 : R)) := by
      rw [tensorBialgEquivCongr_tmul,
        laurentBaseChangeBialgEquiv_one_tmul_T]
    _ = _ := by rw [splitTorusBaseChange_zero_one]

theorem splitTorusBaseChange_two_first :
    splitTorusBaseChangeEquiv R S 2
        ((1 : S) ⊗ₜ[R]
          ((LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R]
            ((LaurentPolynomial.T 0 : LaurentPolynomial R) ⊗ₜ[R] (1 : R)))) =
      (LaurentPolynomial.T 1 : LaurentPolynomial S) ⊗ₜ[S]
        ((LaurentPolynomial.T 0 : LaurentPolynomial S) ⊗ₜ[S] (1 : S)) := by
  change splitTorusBaseChangeEquiv R S 2
      ((1 : S) ⊗ₜ[R]
        ((LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R]
          ((LaurentPolynomial.T 0 : LaurentPolynomial R) ⊗ₜ[R] (1 : R)))) = _
  rw [splitTorusBaseChangeEquiv, BialgEquiv.trans_apply]
  have hinner := tensorBaseChangeBialgEquiv_tmul R S
    (LaurentPolynomial R) (splitTorus R 1).Coord
    (1 : S) (LaurentPolynomial.T 1 : LaurentPolynomial R)
    ((LaurentPolynomial.T 0 : LaurentPolynomial R) ⊗ₜ[R] (1 : R))
  have hsmall := splitTorusBaseChange_one_T (R := R) S 0
  calc
    _ = (tensorBialgEquivCongr (laurentBaseChangeBialgEquiv R S)
        (splitTorusBaseChangeEquiv R S 1))
        (((1 : S) ⊗ₜ[R] (LaurentPolynomial.T 1 : LaurentPolynomial R)) ⊗ₜ[S]
          ((1 : S) ⊗ₜ[R]
            ((LaurentPolynomial.T 0 : LaurentPolynomial R) ⊗ₜ[R] (1 : R)))) := by
      exact congrArg (fun z =>
        (tensorBialgEquivCongr (laurentBaseChangeBialgEquiv R S)
          (splitTorusBaseChangeEquiv R S 1)) z) hinner
    _ = (LaurentPolynomial.T 1 : LaurentPolynomial S) ⊗ₜ[S]
        splitTorusBaseChangeEquiv R S 1
          ((1 : S) ⊗ₜ[R]
            ((LaurentPolynomial.T 0 : LaurentPolynomial R) ⊗ₜ[R] (1 : R))) := by
      rw [tensorBialgEquivCongr_tmul,
        laurentBaseChangeBialgEquiv_one_tmul_T]
    _ = _ := by rw [hsmall]

theorem diagonalTorus_baseChange_to_standard :
    AffineGroupHopf.Hom.comp
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) R S).symm.toBialgHom
        (AffineGroupHopf.Hom.comp
          (AffineGroupHopf.Hom.baseChange S
            (GL2SplitReductive.diagonalTorus (R := R)))
          (splitTorusBaseChangeEquiv R S 2).toBialgHom) =
      GL2SplitReductive.diagonalTorus (R := S) := by
  apply BialgHom.coe_toAlgHom_injective
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  simp only [AffineGroupHopf.Hom.comp, BialgHom.comp_toAlgHom,
    AlgHom.comp_apply]
  change (splitTorusBaseChangeEquiv R S 2)
      (AffineGroupHopf.Hom.baseChange S
        (GL2SplitReductive.diagonalTorus (R := R))
        ((GeneralLinearCoordinate.coordinateBaseChangeEquiv
          (Fin 2) R S).symm
          (GeneralLinearCoordinate.entry (Fin 2) S i j))) = _
  rw [GeneralLinearCoordinate.coordinateBaseChangeEquiv_symm_entry,
    AffineGroupHopf.Hom.baseChange_tmul,
    GL2SplitReductive.diagonalTorus_entry]
  fin_cases i <;> fin_cases j
  · calc
      _ = torusCharacter S 2 GL2SplitReductive.firstWeight :=
        splitTorusBaseChange_two_first (R := R) S
      _ = _ := by
        symm
        exact GL2SplitReductive.diagonalTorus_entry (R := S) 0 0
  · simpa using! (GL2SplitReductive.diagonalTorus_entry (R := S) 0 1).symm
  · simpa using! (GL2SplitReductive.diagonalTorus_entry (R := S) 1 0).symm
  · change (splitTorusBaseChangeEquiv R S 2)
      ((1 : S) ⊗ₜ[R]
        ((LaurentPolynomial.T 0 : LaurentPolynomial R) ⊗ₜ[R]
          ((LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R] (1 : R)))) = _
    rw [splitTorusBaseChangeEquiv]
    change (tensorBialgEquivCongr (laurentBaseChangeBialgEquiv R S)
        (splitTorusBaseChangeEquiv R S 1))
      ((tensorBaseChangeBialgEquiv R S (LaurentPolynomial R)
        (splitTorus R 1).Coord)
        ((1 : S) ⊗ₜ[R]
          ((LaurentPolynomial.T 0 : LaurentPolynomial R) ⊗ₜ[R]
            ((LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R] (1 : R))))) = _
    have hinner₂ := tensorBaseChangeBialgEquiv_tmul R S
      (LaurentPolynomial R) (splitTorus R 1).Coord
      (1 : S) (LaurentPolynomial.T 0 : LaurentPolynomial R)
      ((LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R] (1 : R))
    calc
      _ = (tensorBialgEquivCongr (laurentBaseChangeBialgEquiv R S)
          (splitTorusBaseChangeEquiv R S 1))
          (((1 : S) ⊗ₜ[R] (LaurentPolynomial.T 0 : LaurentPolynomial R)) ⊗ₜ[S]
            ((1 : S) ⊗ₜ[R]
              ((LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R] (1 : R)))) := by
        exact congrArg (fun z =>
          (tensorBialgEquivCongr (laurentBaseChangeBialgEquiv R S)
            (splitTorusBaseChangeEquiv R S 1)) z) hinner₂
      _ = (LaurentPolynomial.T 0 : LaurentPolynomial S) ⊗ₜ[S]
          splitTorusBaseChangeEquiv R S 1
            ((1 : S) ⊗ₜ[R]
              ((LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R] (1 : R))) := by
        rw [tensorBialgEquivCongr_tmul,
          laurentBaseChangeBialgEquiv_one_tmul_T]
      _ = _ := by
        rw [splitTorusBaseChange_one_T]
        symm
        exact GL2SplitReductive.diagonalTorus_entry (R := S) 1 1

end BaseChange

end StandardModularIntegralA1Presentation
end VasiuICM
