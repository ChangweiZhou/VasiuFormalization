import RequestProject.Vasiu.StandardModularIntegralA1Presentation
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.Matrix.Dual

set_option backward.isDefEq.respectTransparency false

/-!
# The standard integral `A₁` coroot inside the diagonal torus

The integral rank-one datum and the ambient diagonal torus are represented by
actual Hopf algebras, but their compatibility is not definitional: one must
construct the cocharacter `t ↦ (t,t⁻¹)` into the represented rank-two torus
and prove that its composite with the diagonal embedding is the represented
coroot in `GL₂`.

This file proves that compatibility over an arbitrary commutative base ring.
It is an input toward an intrinsic root-datum/reductivity theorem; it does not
state a reductivity conclusion.
-/

namespace VasiuICM
namespace StandardModularIntegralA1RootDatum

open scoped TensorProduct

universe u

variable (R : Type u) [CommRing R]

/-- Inversion on the represented multiplicative group, on coordinates. -/
noncomputable def laurentInversion :
    LaurentPolynomial R →ₐc[R] LaurentPolynomial R :=
  AddMonoidAlgebra.mapDomainBialgHom R
    (AddMonoidHom.mulLeft (-1 : ℤ))

@[simp] theorem laurentInversion_T (n : ℤ) :
    laurentInversion R (LaurentPolynomial.T n) =
      LaurentPolynomial.T (-n) := by
  change AddMonoidAlgebra.mapDomain _
      (AddMonoidAlgebra.single n (1 : R)) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  simp

/-- The inverse second coordinate of the standard coroot, expressed in the
recursive rank-one split-torus model. -/
noncomputable def standardCorootSecond :
    (splitTorus R 1).Coord →ₐc[R] LaurentPolynomial R :=
  (laurentInversion R).comp (splitTorusOneEquiv R).toBialgHom

@[simp] theorem standardCorootSecond_torusCharacter (β : Fin 1 → ℤ) :
    standardCorootSecond R (torusCharacter R 1 β) =
      LaurentPolynomial.T (-β 0) := by
  change laurentInversion R
    (splitTorusOneEquiv R
      ((LaurentPolynomial.T (β 0) : LaurentPolynomial R) ⊗ₜ[R] (1 : R))) = _
  rw [splitTorusOneEquiv_tmul]
  simp

/-- The actual cocharacter `t ↦ (t,t⁻¹)` into the represented diagonal
rank-two torus. -/
noncomputable def standardCorootCocharacter :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup R)
      (splitTorus R 2) :=
  AffineGroupHopf.tensorLift
    (BialgHom.id R (LaurentPolynomial R))
    (standardCorootSecond R)

@[simp] theorem standardCorootCocharacter_tmul
    (a : LaurentPolynomial R) (b : (splitTorus R 1).Coord) :
    standardCorootCocharacter R (a ⊗ₜ[R] b) =
      a * standardCorootSecond R b := by
  rfl

/-- On the character lattice, the standard coroot evaluates a character
`(a,b)` as the Laurent monomial `T^(a-b)`. -/
theorem standardCorootCocharacter_torusCharacter (α : Fin 2 → ℤ) :
    standardCorootCocharacter R (torusCharacter R 2 α) =
      LaurentPolynomial.T (α 0 - α 1) := by
  change (LaurentPolynomial.T (α 0) : LaurentPolynomial R) *
      standardCorootSecond R
        (torusCharacter R 1 (fun i => α i.succ)) = _
  rw [standardCorootSecond_torusCharacter]
  change LaurentPolynomial.T (α 0) * LaurentPolynomial.T (-α 1) = _
  rw [← LaurentPolynomial.T_add]
  congr

/-- The coordinate map of the standard coroot cocharacter is surjective, so
the represented cocharacter is a closed immersion. -/
theorem standardCorootCocharacter_surjective :
    Function.Surjective (standardCorootCocharacter R) := by
  intro z
  refine ⟨z ⊗ₜ[R] (1 : (splitTorus R 1).Coord), ?_⟩
  rw [standardCorootCocharacter_tmul]
  simp
  all_goals first | exact (congrArg (z * ·) (map_one (standardCorootSecond R))).trans (mul_one z) | skip

/-! ## The reduced integral `A₁` root datum

The represented rank-two torus has character and cocharacter lattices
`Fin 2 → ℤ`.  The two roots and coroots are the two signs of
`e₀ - e₁`; the dot product is their perfect pairing.  This is an actual
Mathlib `RootDatum`, not a reductivity predicate. -/

/-- The character lattice of the represented rank-two diagonal torus. -/
abbrev CharacterLattice := Fin 2 → ℤ

/-- The cocharacter lattice of the represented rank-two diagonal torus. -/
abbrev CocharacterLattice := Fin 2 → ℤ

/-- The positive root `e₀ - e₁`. -/
def positiveRoot : CharacterLattice := fun i => if i = 0 then 1 else -1

/-- The two roots, indexed with the positive root first. -/
def signedRoot (i : Fin 2) : CharacterLattice :=
  if i = 0 then positiveRoot else -positiveRoot

/-- The two roots embedded in the character lattice. -/
def rootEmbedding : Fin 2 ↪ CharacterLattice where
  toFun := signedRoot
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h := congrFun hij 0
      norm_num [signedRoot, positiveRoot] at h
    · have h := congrFun hij 0
      norm_num [signedRoot, positiveRoot] at h
    · rfl

/-- The two coroots embedded in the cocharacter lattice. -/
def corootEmbedding : Fin 2 ↪ CocharacterLattice := rootEmbedding

/-- The perfect dot pairing between the character and cocharacter lattices. -/
noncomputable def characterCocharacterPairing :
    CharacterLattice →ₗ[ℤ] CocharacterLattice →ₗ[ℤ] ℤ :=
  (dotProductEquiv ℤ (Fin 2)).toLinearMap

lemma characterCocharacterPairing_apply
    (x : CharacterLattice) (y : CocharacterLattice) :
    characterCocharacterPairing x y = x 0 * y 0 + x 1 * y 1 := by
  simp [characterCocharacterPairing, dotProductEquiv, dotProduct,
    Fin.sum_univ_two]

instance characterCocharacterPairing_isPerfPair :
    characterCocharacterPairing.IsPerfPair where
  bijective_left := (dotProductEquiv ℤ (Fin 2)).bijective
  bijective_right := by
    have hflip : characterCocharacterPairing.flip =
        characterCocharacterPairing := by
      ext x y
      simp [characterCocharacterPairing_apply, mul_comm]
    rw [hflip]
    exact (dotProductEquiv ℤ (Fin 2)).bijective

/-- The reduced type-`A₁` root datum on the actual character and
cocharacter lattices of the represented diagonal torus. -/
noncomputable def standardRootDatum :
    RootDatum (Fin 2) CharacterLattice CocharacterLattice where
  toLinearMap := characterCocharacterPairing
  isPerfPair_toLinearMap := inferInstance
  root := rootEmbedding
  coroot := corootEmbedding
  root_coroot_two := by
    intro i
    fin_cases i <;>
      norm_num [characterCocharacterPairing_apply, rootEmbedding,
        corootEmbedding, signedRoot, positiveRoot]
  reflectionPerm := fun _ => Equiv.swap 0 1
  reflectionPerm_root := by
    intro i j
    ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [characterCocharacterPairing_apply, rootEmbedding,
        corootEmbedding, signedRoot, positiveRoot]
  reflectionPerm_coroot := by
    intro i j
    ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [characterCocharacterPairing_apply, rootEmbedding,
        corootEmbedding, signedRoot, positiveRoot]

/-- The standard type-`A₁` root datum is reduced: its only roots are a root
and its negative. -/
instance standardRootDatum_isReduced : standardRootDatum.IsReduced where
  eq_or_eq_neg := by
    intro i j _
    fin_cases i <;> fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (by
        ext k
        fin_cases k <;>
          norm_num [standardRootDatum, rootEmbedding, signedRoot, positiveRoot])
    · exact Or.inr (by
        ext k
        fin_cases k <;>
          norm_num [standardRootDatum, rootEmbedding, signedRoot, positiveRoot])
    · exact Or.inl rfl

/-- The positive root in the reduced lattice datum is literally the
character governing conjugation on the represented upper root subgroup. -/
theorem standardRootDatum_root_zero_eq_upperWeight :
    standardRootDatum.root 0 = GL2SplitReductive.upperWeight := by
  funext i
  fin_cases i <;>
    norm_num [standardRootDatum, rootEmbedding, signedRoot, positiveRoot,
      GL2SplitReductive.upperWeight]

/-- The negative root in the reduced lattice datum is literally the
character governing conjugation on the represented lower root subgroup. -/
theorem standardRootDatum_root_one_eq_lowerWeight :
    standardRootDatum.root 1 = GL2SplitReductive.lowerWeight := by
  funext i
  fin_cases i <;>
    norm_num [standardRootDatum, rootEmbedding, signedRoot, positiveRoot,
      GL2SplitReductive.lowerWeight, GL2SplitReductive.upperWeight]

/-- The upper-root conjugation equation in any actual integral presentation
is indexed by the positive root of the reduced lattice datum. -/
theorem presentation_upperRoot_weight_rootDatum
    (P : StandardModularIntegralA1Presentation.Presentation R) :
    AffineGroupHopf.torusConjugationMap P.torus P.upperRoot =
      AffineGroupHopf.rootWeightMap (standardRootDatum.root 0) P.upperRoot := by
  rw [standardRootDatum_root_zero_eq_upperWeight]
  exact P.upperRoot_weight

/-- The lower-root conjugation equation in any actual integral presentation
is indexed by the negative root of the reduced lattice datum. -/
theorem presentation_lowerRoot_weight_rootDatum
    (P : StandardModularIntegralA1Presentation.Presentation R) :
    AffineGroupHopf.torusConjugationMap P.torus P.lowerRoot =
      AffineGroupHopf.rootWeightMap (standardRootDatum.root 1) P.lowerRoot := by
  rw [standardRootDatum_root_one_eq_lowerWeight]
  exact P.lowerRoot_weight

/-- The positive root-coroot pairing is exactly `2`. -/
theorem positiveRoot_coroot_pairing :
    standardRootDatum.toLinearMap
        (standardRootDatum.root 0) (standardRootDatum.coroot 0) = 2 :=
  standardRootDatum.root_coroot_two 0

/-- Evaluation of every actual torus character on the represented positive
coroot is the monomial whose exponent is its root-datum pairing. -/
theorem standardCorootCocharacter_torusCharacter_eq_pairing
    (x : CharacterLattice) :
    standardCorootCocharacter R (torusCharacter R 2 x) =
      LaurentPolynomial.T
        (standardRootDatum.toLinearMap x (standardRootDatum.coroot 0)) := by
  rw [standardCorootCocharacter_torusCharacter]
  congr 1
  change x 0 - x 1 = characterCocharacterPairing x (corootEmbedding 0)
  rw [characterCocharacterPairing_apply]
  simp [corootEmbedding, rootEmbedding, signedRoot, positiveRoot,
    sub_eq_add_neg]

section Domain

variable [IsDomain R]

/-- The represented integral coroot is literally the composite of
`t ↦ (t,t⁻¹)` with the represented diagonal torus in `GL₂`. -/
theorem diagonalTorus_comp_standardCorootCocharacter :
    AffineGroupHopf.Hom.comp
        (GL2SplitReductive.diagonalTorus (R := R))
        (standardCorootCocharacter R) =
      StandardModularIntegralA1.coroot R := by
  apply BialgHom.coe_toAlgHom_injective
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  simp only [AffineGroupHopf.Hom.comp, BialgHom.comp_toAlgHom,
    AlgHom.comp_apply]
  change standardCorootCocharacter R
      (GL2SplitReductive.diagonalTorus (R := R)
        (GeneralLinearCoordinate.entry (Fin 2) R i j)) =
    StandardModularIntegralA1.coroot R
      (GeneralLinearCoordinate.entry (Fin 2) R i j)
  calc
    _ = standardCorootCocharacter R
        (if i = j then
          if i = 0 then
            torusCharacter R 2 GL2SplitReductive.firstWeight
          else torusCharacter R 2 GL2SplitReductive.secondWeight
        else 0) := congrArg (fun z => standardCorootCocharacter R z)
          (GL2SplitReductive.diagonalTorus_entry i j)
    _ = if i = j then
          if i = 0 then LaurentPolynomial.T 1
          else LaurentPolynomial.T (-1)
        else 0 := by
      fin_cases i <;> fin_cases j
      · exact (standardCorootCocharacter_torusCharacter R
          GL2SplitReductive.firstWeight).trans (by rfl)
      · simp <;> first | exact map_zero _ | exact map_one _ | skip
      · simp <;> first | exact map_zero _ | exact map_one _ | skip
      · exact (standardCorootCocharacter_torusCharacter R
          GL2SplitReductive.secondWeight).trans (by rfl)
    _ = _ := (StandardModularIntegralA1.coroot_entry R i j).symm

end Domain

end StandardModularIntegralA1RootDatum
end VasiuICM
