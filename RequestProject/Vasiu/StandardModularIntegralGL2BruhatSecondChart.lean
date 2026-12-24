import RequestProject.Vasiu.StandardModularIntegralGL2BruhatCover
import RequestProject.Vasiu.StandardModularIntegralA1WeylAction

/-!
# The Weyl-translated second integral Bruhat chart of modular `GL₂`

The first integral big-cell theorem identifies the principal open `D(a)`,
where `a` is the upper-left universal matrix coordinate, with the represented
product `U⁻ × T² × U⁺`.  The two-open cover theorem shows that `D(a)`
and `D(c)`, where `c` is the lower-left coordinate, cover `GL₂`.

This module supplies the missing link between those results.  It constructs
pullback by left multiplication with the actual represented root-built Weyl
point

`xα(1) x-α(-1) xα(1) = [[0, 1], [-1, 0]]`,

proves its action on all four universal matrix entries, and packages that
pullback as a coordinate-algebra automorphism.  Since it sends `a` exactly to
`c`, it induces an equivalence from the localization at `a` to the
localization at `c`.  Inverting that equivalence and composing with the first
big-cell theorem gives the second Bruhat chart.

This is an actual Weyl translate at the represented integral group.  It is a
prerequisite for a future reductivity theorem and does not itself assert
reductivity, unramifiedness, or hyperspeciality.
-/

namespace VasiuICM
namespace StandardModularIntegralGL2BruhatSecondChart

open scoped TensorProduct

variable (R : Type) [CommRing R] [IsDomain R]

abbrev C := GeneralLinearCoordinate.Coordinate (Fin 2) R

noncomputable abbrev G :=
  GeneralLinearCoordinate.affineGroup (Fin 2) R

noncomputable local instance : HopfAlgebra R (C R) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) R

/-- Pullback along left multiplication by an actual represented base point.
On coordinate algebras this is comultiplication followed by evaluation of the
left tensor factor at the point. -/
noncomputable def leftTranslation (g : (G R).Points R) : C R →ₐ[R] C R :=
  (Algebra.TensorProduct.lift
      ((Algebra.ofId R (C R)).comp
        (AffineGroupHopf.Points.toAlgHom g))
      (AlgHom.id R (C R))
      (fun _ _ => Commute.all _ _)).comp
    (GeneralLinearCoordinate.comulAlgHom (Fin 2) R)

omit [IsDomain R] in
/-- The usual row-multiplication formula for pullback by a left translate. -/
theorem leftTranslation_entry (g : (G R).Points R) (i j : Fin 2) :
    leftTranslation R g (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      ∑ r, algebraMap R (C R)
          (g (GeneralLinearCoordinate.entry (Fin 2) R i r)) *
        GeneralLinearCoordinate.entry (Fin 2) R r j := by
  rw [leftTranslation, AlgHom.comp_apply]
  erw [GeneralLinearCoordinate.comulAlgHom_entry]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]
  rfl

/-- The base-valued actual Weyl point built from the two represented root
subgroups. -/
noncomputable def rootBuiltWeylBasePoint : (G R).Points R :=
  StandardModularIntegralA1WeylAction.rootBuiltWeylPoint R (A := R)

/-- Entry formula for the actual root-built Weyl point. -/
theorem rootBuiltWeylBasePoint_entry (i j : Fin 2) :
    rootBuiltWeylBasePoint R
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      !![(0 : R), 1; -1, 0] i j := by
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 2) R =>
      (M : Matrix (Fin 2) (Fin 2) R) i j)
    (StandardModularIntegralA1WeylAction.rootBuiltWeylPoint_matrix
      R (A := R))
  have hSimpa := h
  simp [rootBuiltWeylBasePoint,
    GeneralLinearCoordinate.affineGroupPointsMulEquiv,
    GeneralLinearCoordinate.affineGroupPointsEquiv,
    GeneralLinearCoordinate.pointsEquiv,
    GeneralLinearCoordinate.matrixUnitOfPoint_apply,
    StandardModularIntegralA1WeylAction.rootBuiltWeylPointMatrix_entries] at hSimpa ⊢
  exact hSimpa

/-- Entry formula for the inverse of the actual root-built Weyl point. -/
theorem rootBuiltWeylBasePoint_inv_entry (i j : Fin 2) :
    (rootBuiltWeylBasePoint R)⁻¹
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      !![(0 : R), -1; 1, 0] i j := by
  have hmatrix :
      GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R
          ((rootBuiltWeylBasePoint R)⁻¹) =
        StandardModularIntegralA1WeylAction.weylPointMatrixInv (A := R) := by
    rw [map_inv, rootBuiltWeylBasePoint,
      StandardModularIntegralA1WeylAction.rootBuiltWeylPoint_matrix,
      StandardModularIntegralA1WeylAction.rootBuiltWeylPointMatrix_inv]
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 2) R =>
      (M : Matrix (Fin 2) (Fin 2) R) i j)
    hmatrix
  have hSimpa := h
  simp [GeneralLinearCoordinate.affineGroupPointsMulEquiv,
    GeneralLinearCoordinate.affineGroupPointsEquiv,
    GeneralLinearCoordinate.pointsEquiv,
    GeneralLinearCoordinate.matrixUnitOfPoint_apply,
    StandardModularIntegralA1WeylAction.weylPointMatrixInv] at hSimpa ⊢
  exact hSimpa

/-- Pullback by left multiplication with the actual root-built Weyl point. -/
noncomputable def weylLeftTranslation : C R →ₐ[R] C R :=
  leftTranslation R (rootBuiltWeylBasePoint R)

/-- Pullback by left multiplication with the inverse Weyl point. -/
noncomputable def weylLeftTranslationInv : C R →ₐ[R] C R :=
  leftTranslation R ((rootBuiltWeylBasePoint R)⁻¹)

/-- The Weyl pullback acts on universal matrix entries by
`a ↦ c`, `b ↦ d`, `c ↦ -a`, and `d ↦ -b`. -/
theorem weylLeftTranslation_entry (i j : Fin 2) :
    weylLeftTranslation R (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = 0 then GeneralLinearCoordinate.entry (Fin 2) R 1 j
      else -GeneralLinearCoordinate.entry (Fin 2) R 0 j := by
  rw [weylLeftTranslation, leftTranslation_entry]
  rw [Fin.sum_univ_two,
    rootBuiltWeylBasePoint_entry, rootBuiltWeylBasePoint_entry]
  fin_cases i <;> simp

/-- The inverse Weyl pullback acts by
`a ↦ -c`, `b ↦ -d`, `c ↦ a`, and `d ↦ b`. -/
theorem weylLeftTranslationInv_entry (i j : Fin 2) :
    weylLeftTranslationInv R
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = 0 then -GeneralLinearCoordinate.entry (Fin 2) R 1 j
      else GeneralLinearCoordinate.entry (Fin 2) R 0 j := by
  rw [weylLeftTranslationInv, leftTranslation_entry]
  rw [Fin.sum_univ_two,
    rootBuiltWeylBasePoint_inv_entry, rootBuiltWeylBasePoint_inv_entry]
  fin_cases i <;> simp

theorem weylLeftTranslation_comp_inv :
    (weylLeftTranslation R).comp (weylLeftTranslationInv R) =
      AlgHom.id R (C R) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  rw [AlgHom.comp_apply, weylLeftTranslationInv_entry]
  fin_cases i <;> simp [weylLeftTranslation_entry]

theorem weylLeftTranslation_inv_comp :
    (weylLeftTranslationInv R).comp (weylLeftTranslation R) =
      AlgHom.id R (C R) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  rw [AlgHom.comp_apply, weylLeftTranslation_entry]
  fin_cases i <;> simp [weylLeftTranslationInv_entry]

/-- The coordinate-algebra automorphism induced by the actual root-built Weyl
translation. -/
noncomputable def weylLeftTranslationEquiv : C R ≃ₐ[R] C R :=
  AlgEquiv.ofAlgHom (weylLeftTranslation R) (weylLeftTranslationInv R)
    (weylLeftTranslation_comp_inv R) (weylLeftTranslation_inv_comp R)

/-- The Weyl translation sends the first big-cell coordinate exactly to the
lower-left coordinate defining the second chart. -/
theorem weylLeftTranslationEquiv_upperLeft :
    weylLeftTranslationEquiv R
        (StandardModularIntegralGL2BigCell.upperLeft R) =
      GeneralLinearCoordinate.entry (Fin 2) R 1 0 := by
  exact weylLeftTranslation_entry R 0 0

/-- On every algebra-valued point, precomposition with the coordinate
automorphism is literally left multiplication by the actual root-built Weyl
point. -/
theorem precomp_weylLeftTranslation_eq_rootBuiltWeyl_mul
    {A : Type} [CommRing A] [Algebra R A]
    (x : (G R).Points A) :
    AffineGroupHopf.Points.ofAlgHom
        ((AffineGroupHopf.Points.toAlgHom x).comp
          (weylLeftTranslation R)) =
      StandardModularIntegralA1WeylAction.rootBuiltWeylPoint
        R (A := A) * x := by
  apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) R).injective
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [map_mul,
    StandardModularIntegralA1WeylAction.rootBuiltWeylPoint_matrix]
  change x (weylLeftTranslation R
      (GeneralLinearCoordinate.entry (Fin 2) R i j)) = _
  rw [weylLeftTranslation_entry]
  fin_cases i
  · simp [StandardModularIntegralA1WeylAction.rootBuiltWeylPointMatrix_entries,
      Matrix.mul_apply, Fin.sum_univ_two,
      GeneralLinearCoordinate.affineGroupPointsMulEquiv,
      GeneralLinearCoordinate.affineGroupPointsEquiv,
      GeneralLinearCoordinate.pointsEquiv]
    rfl
  · simp [StandardModularIntegralA1WeylAction.rootBuiltWeylPointMatrix_entries,
      Matrix.mul_apply, Fin.sum_univ_two,
      GeneralLinearCoordinate.affineGroupPointsMulEquiv,
      GeneralLinearCoordinate.affineGroupPointsEquiv,
      GeneralLinearCoordinate.pointsEquiv]
    exact (AffineGroupHopf.Points.toAlgHom x).map_neg _

/-- The first and second principal localizations are identified by the actual
Weyl translation. -/
noncomputable def firstToSecondLocalizationEquiv :
    Localization.Away (StandardModularIntegralGL2BigCell.upperLeft R) ≃ₐ[R]
      Localization.Away
        (GeneralLinearCoordinate.entry (Fin 2) R 1 0) := by
  apply IsLocalization.algEquivOfAlgEquiv
    (M := Submonoid.powers
      (StandardModularIntegralGL2BigCell.upperLeft R))
    (T := Submonoid.powers
      (GeneralLinearCoordinate.entry (Fin 2) R 1 0))
    (Localization.Away (StandardModularIntegralGL2BigCell.upperLeft R))
    (Localization.Away
      (GeneralLinearCoordinate.entry (Fin 2) R 1 0))
    (weylLeftTranslationEquiv R)
  rw [Submonoid.map_powers, weylLeftTranslationEquiv_upperLeft]

/-- The induced localization equivalence restricts on the original
coordinate algebra to the Weyl translation. -/
@[simp] theorem firstToSecondLocalizationEquiv_algebraMap (x : C R) :
    firstToSecondLocalizationEquiv R
        (algebraMap (C R)
          (Localization.Away
            (StandardModularIntegralGL2BigCell.upperLeft R)) x) =
      algebraMap (C R)
        (Localization.Away
          (GeneralLinearCoordinate.entry (Fin 2) R 1 0))
        (weylLeftTranslationEquiv R x) := by
  exact IsLocalization.algEquivOfAlgEquiv_eq
    (S := Localization.Away
      (StandardModularIntegralGL2BigCell.upperLeft R))
    (Q := Localization.Away
      (GeneralLinearCoordinate.entry (Fin 2) R 1 0))
    (h := weylLeftTranslationEquiv R)
    (by rw [Submonoid.map_powers, weylLeftTranslationEquiv_upperLeft]) x

/-- Formula for the inverse localization transport on base coordinates. -/
@[simp] theorem secondToFirstLocalizationEquiv_algebraMap (x : C R) :
    (firstToSecondLocalizationEquiv R).symm
        (algebraMap (C R)
          (Localization.Away
            (GeneralLinearCoordinate.entry (Fin 2) R 1 0)) x) =
      algebraMap (C R)
        (Localization.Away
          (StandardModularIntegralGL2BigCell.upperLeft R))
        ((weylLeftTranslationEquiv R).symm x) := by
  apply (firstToSecondLocalizationEquiv R).injective
  rw [AlgEquiv.apply_symm_apply,
    firstToSecondLocalizationEquiv_algebraMap,
    AlgEquiv.apply_symm_apply]

-- Mathlib Dec 2026: instance search on polynomial rings needs Mathlib default transparency.
set_option backward.isDefEq.respectTransparency true in
/-- The second integral Bruhat chart `D(c)`, obtained by transporting the
proved `D(a)` big-cell equivalence through the actual Weyl translation. -/
noncomputable def secondBigCellAlgEquiv :
    Localization.Away
        (GeneralLinearCoordinate.entry (Fin 2) R 1 0) ≃ₐ[R]
      StandardModularIntegralGL2BigCell.BC R :=
  (firstToSecondLocalizationEquiv R).symm.trans
    (StandardModularIntegralGL2BigCell.bigCellAlgEquiv R)

-- Mathlib Dec 2026: instance search on polynomial rings needs Mathlib default transparency.
set_option backward.isDefEq.respectTransparency true in
/-- On the unlocalized coordinate algebra, the second chart is the existing
represented big-cell pullback precomposed with inverse Weyl translation. -/
@[simp] theorem secondBigCellAlgEquiv_algebraMap (x : C R) :
    secondBigCellAlgEquiv R
        (algebraMap (C R)
          (Localization.Away
            (GeneralLinearCoordinate.entry (Fin 2) R 1 0)) x) =
      GL2SplitReductive.bigCellPullback (R := R)
        ((weylLeftTranslationEquiv R).symm x) := by
  rw [secondBigCellAlgEquiv, AlgEquiv.trans_apply,
    secondToFirstLocalizationEquiv_algebraMap,
    StandardModularIntegralGL2BigCell.bigCellAlgEquiv_algebraMap]

end StandardModularIntegralGL2BruhatSecondChart
end VasiuICM
