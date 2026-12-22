import RequestProject.Conditional.IntegralChevalleyRootStrings
import RequestProject.Concrete.AffineGroupSchemeMaps

/-!
# Recovery of normalized root families for two AE.3 overlap groups

This file formalizes corrected AE.3's root-subgroup comparison.  Equality of
represented normalized root natural families is verified conditional on the
supplied integral Chevalley root-string formula data and equality of the
integral root matrices.  The comparison works over every extension algebra and
does not by itself imply equality of the reductive groups.
-/

namespace VasiuICM

universe uR uN uA uH

variable {R : Type uR} [CommRing R]
variable {n : Type uN} [Fintype n] [DecidableEq n]

/-- **Two-group normalized-root source data in corrected AE.3.**  For every
root and each of the two represented reductive groups it contains actual
Chevalley formula data, a common root bound and factorial units.  Equality of
integral root matrices is derived from the supplied equality in the common Lie
subalgebra.  No equality of families, subgroup functors, big cells, or groups
is stored. -/
structure AE3NormalizedRootRecoveryData (p s : ℕ)
    (R : Type uR) [CommRing R] (n : Type uN) [Fintype n] [DecidableEq n] where
  Group₁ : Type uH
  Group₂ : Type uH
  Root : Type uA
  rootFintype : Fintype Root
  rootDecidableEq : DecidableEq Root
  positive : Root → Prop
  opposite : Root → Root
  opposite_involutive : Function.Involutive opposite
  positive_opposite : ∀ α, positive (opposite α) ↔ ¬ positive α
  strings₁ : Root → IntegralChevalleyRootStringData R n
  strings₂ : Root → IntegralChevalleyRootStringData R n
  formula₁ : ∀ α, ChevalleyRootHomomorphismFormulaData (strings₁ α)
  formula₂ : ∀ α, ChevalleyRootHomomorphismFormulaData (strings₂ α)
  commonLieRootMatrix : ∀ α, (strings₁ α).rootMatrix = (strings₂ α).rootMatrix
  dimension_le_s₁ : ∀ α σ, (strings₁ α).stringDimension σ ≤ s
  dimension_le_s₂ : ∀ α σ, (strings₂ α).stringDimension σ ≤ s
  s_le_p : s ≤ p
  two_le_p : 2 ≤ p
  factorialUnits : ∀ k < p, IsUnit ((k.factorial : ℕ) : R)
  unitTerminal₁ : ∀ α,
    ChevalleyRootHomomorphismFormulaData.UnitTerminalAdjacentData (strings₁ α)
  unitTerminal₂ : ∀ α,
    ChevalleyRootHomomorphismFormulaData.UnitTerminalAdjacentData (strings₂ α)

namespace AE3NormalizedRootRecoveryData

attribute [instance] rootFintype rootDecidableEq

/-- **Pointwise normalized-root-family equality in corrected AE.3.**  Over
every commutative extension algebra and parameter, both actual Chevalley
families equal the canonical root-matrix family of their common integral Lie
root vector. -/
theorem normalizedRootFamily_eq
    (D : AE3NormalizedRootRecoveryData p s R n) (α : D.Root)
    (A : Type uR) [CommRing A] [Algebra R A] (t : A) :
    ((D.formula₁ α).family.map A t : Matrix n n A) =
      ((D.formula₂ α).family.map A t : Matrix n n A) := by
  rw [(D.formula₁ α).chevalleyRootFamily_eq_rootMatrixOneParameter
    (D.dimension_le_s₁ α) D.s_le_p D.two_le_p D.factorialUnits]
  rw [(D.formula₂ α).chevalleyRootFamily_eq_rootMatrixOneParameter
    (D.dimension_le_s₂ α) D.s_le_p D.two_le_p D.factorialUnits]
  simp only [rootMatrixOneParameter_natural]
  have hmap : (D.strings₁ α).rootMatrix.map (algebraMap R A) =
      (D.strings₂ α).rootMatrix.map (algebraMap R A) :=
    congrArg (fun X : Matrix n n R => X.map (algebraMap R A))
      (D.commonLieRootMatrix α)
  change rootMatrixExp p
      (fun i hi => by simpa using! (D.factorialUnits i hi).map (algebraMap R A))
      ((D.strings₁ α).rootMatrix.map (algebraMap R A)) t =
    rootMatrixExp p
      (fun i hi => by simpa using! (D.factorialUnits i hi).map (algebraMap R A))
      ((D.strings₂ α).rootMatrix.map (algebraMap R A)) t
  rw [hmap]

/-- **Equality of all actual normalized root natural families in corrected
AE.3.**  Extensional equality includes every extension algebra and therefore
covers both positive and negative roots (the root type includes opposites). -/
theorem normalizedRootFamilies_equal
    (D : AE3NormalizedRootRecoveryData p s R n) (α : D.Root) :
    (D.formula₁ α).family = (D.formula₂ α).family := by
  apply ChevalleyRootHomomorphismFormulaData.rootMatrixOneParameterFamily_ext
  exact D.normalizedRootFamily_eq α

/-- **Equality of represented closed root subgroup functors in corrected
AE.3.**  It records equality of actual natural points over every extension
algebra and equality of the explicit coordinate-ring pullbacks. -/
structure RootSubgroupFunctorEq
    (D : AE3NormalizedRootRecoveryData p s R n) (α : D.Root) : Prop where
  family_eq : (D.formula₁ α).family = (D.formula₂ α).family
  coordinatePullback_eq :
    rootMatrixCoordinatePullback D.factorialUnits (D.strings₁ α).rootMatrix =
      rootMatrixCoordinatePullback D.factorialUnits (D.strings₂ α).rootMatrix

/-- **The two actual normalized Chevalley families define the same represented
closed root subgroup functor.**  Closed immersion for each side follows from
the unit-terminal data and the existing affine/open interface. -/
theorem normalizedRootSubgroupFunctors_equal
    (D : AE3NormalizedRootRecoveryData p s R n) (α : D.Root) :
    RootSubgroupFunctorEq D α where
  family_eq := D.normalizedRootFamilies_equal α
  coordinatePullback_eq := by rw [D.commonLieRootMatrix α]

/-! ## Equality of the actual represented closed root subgroups -/

/-- The first normalized root as an actual affine-group morphism
`𝔾ₐ → GL_n`. -/
noncomputable def representedRootHom₁
    (D : AE3NormalizedRootRecoveryData p s R n) (α : D.Root) :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R)
      (GeneralLinearCoordinate.affineGroup n R) :=
  (D.formula₁ α).representedChevalleyRootHom
    (D.dimension_le_s₁ α) D.s_le_p D.two_le_p D.factorialUnits

/-- The second normalized root as an actual affine-group morphism
`𝔾ₐ → GL_n`. -/
noncomputable def representedRootHom₂
    (D : AE3NormalizedRootRecoveryData p s R n) (α : D.Root) :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R)
      (GeneralLinearCoordinate.affineGroup n R) :=
  (D.formula₂ α).representedChevalleyRootHom
    (D.dimension_le_s₂ α) D.s_le_p D.two_le_p D.factorialUnits

/-- **Equality of the two normalized root morphisms themselves.**  The result
is stronger than equality of their closed images and is what allows ordered
positive and negative products to be constructed functorially. -/
theorem representedRootHoms_equal
    (D : AE3NormalizedRootRecoveryData p s R n) (α : D.Root) :
    D.representedRootHom₁ α = D.representedRootHom₂ α := by
  apply AffineGroupHopf.Hom.ext
  intro f
  exact AlgHom.congr_fun
    (GeneralLinearRootSubgroup.coordinatePullback_congr
      (Nat.zero_lt_of_lt D.two_le_p) D.factorialUnits
      (D.commonLieRootMatrix α)
      ((D.formula₁ α).chevalleyRootMatrix_pow_eq_zero
        (D.dimension_le_s₁ α) D.s_le_p D.two_le_p D.factorialUnits)
      ((D.formula₂ α).chevalleyRootMatrix_pow_eq_zero
        (D.dimension_le_s₂ α) D.s_le_p D.two_le_p D.factorialUnits)) f

/-- The first normalized root as an actual closed subgroup of represented
`GL_n`, constructed from its integral Chevalley strings. -/
noncomputable def representedRootSubgroup₁
    (D : AE3NormalizedRootRecoveryData p s R n) (α : D.Root) :
    (GeneralLinearCoordinate.affineGroup n R).ClosedSubgroup :=
  (D.formula₁ α).representedChevalleyRootSubgroup
    (D.unitTerminal₁ α) (D.dimension_le_s₁ α) D.s_le_p D.two_le_p
    D.factorialUnits

/-- The second normalized root as an actual closed subgroup of the same
represented `GL_n`. -/
noncomputable def representedRootSubgroup₂
    (D : AE3NormalizedRootRecoveryData p s R n) (α : D.Root) :
    (GeneralLinearCoordinate.affineGroup n R).ClosedSubgroup :=
  (D.formula₂ α).representedChevalleyRootSubgroup
    (D.unitTerminal₂ α) (D.dimension_le_s₂ α) D.s_le_p D.two_le_p
    D.factorialUnits

/-- **Equality of the two normalized roots as actual closed subgroup
schemes.**  This strengthens equality of their point functors: the defining
Hopf ideals inside the common coordinate algebra `R[GL_n]` are equal. -/
theorem representedRootSubgroups_equal
    (D : AE3NormalizedRootRecoveryData p s R n) (α : D.Root) :
    D.representedRootSubgroup₁ α = D.representedRootSubgroup₂ α := by
  apply AffineGroupHopf.ClosedSubgroup.ext
  apply HopfIdeal.ext
  simp only [representedRootSubgroup₁, representedRootSubgroup₂,
    ChevalleyRootHomomorphismFormulaData.representedChevalleyRootSubgroup,
    GeneralLinearRootSubgroup.closedSubgroup_ideal]
  exact congrArg
    (fun f : GeneralLinearCoordinate.Coordinate n R →ₐ[R] Polynomial R ↦
      RingHom.ker f.toRingHom)
    (GeneralLinearRootSubgroup.coordinatePullback_congr
      (Nat.zero_lt_of_lt D.two_le_p) D.factorialUnits
      (D.commonLieRootMatrix α)
      ((D.formula₁ α).chevalleyRootMatrix_pow_eq_zero
        (D.dimension_le_s₁ α) D.s_le_p D.two_le_p D.factorialUnits)
      ((D.formula₂ α).chevalleyRootMatrix_pow_eq_zero
        (D.dimension_le_s₂ α) D.s_le_p D.two_le_p D.factorialUnits))

/-! ## Actual positive and negative root-product carriers -/

/-- The positive roots selected by the source's positive system. -/
abbrev PositiveRoot (D : AE3NormalizedRootRecoveryData p s R n) :=
  { α : D.Root // D.positive α }

/-- The negative roots in the same positive system. -/
abbrev NegativeRoot (D : AE3NormalizedRootRecoveryData p s R n) :=
  { α : D.Root // ¬ D.positive α }

/-- Opposite roots give an actual equivalence between the positive and
negative root sets. -/
noncomputable def positiveNegativeEquiv
    (D : AE3NormalizedRootRecoveryData p s R n) :
    D.PositiveRoot ≃ D.NegativeRoot where
  toFun α := ⟨D.opposite α, fun h =>
    ((D.positive_opposite α).mp h) α.property⟩
  invFun α := ⟨D.opposite α, (D.positive_opposite α).mpr α.property⟩
  left_inv α := Subtype.ext (D.opposite_involutive α)
  right_inv α := Subtype.ext (D.opposite_involutive α)

/-- Number of positive roots in the chosen system. -/
noncomputable def positiveRootCount
    (D : AE3NormalizedRootRecoveryData p s R n) : ℕ := by
  classical
  exact Fintype.card D.PositiveRoot

/-- Number of negative roots in the chosen system. -/
noncomputable def negativeRootCount
    (D : AE3NormalizedRootRecoveryData p s R n) : ℕ := by
  classical
  exact Fintype.card D.NegativeRoot

theorem positiveRootCount_eq_negativeRootCount
    (D : AE3NormalizedRootRecoveryData p s R n) :
    D.positiveRootCount = D.negativeRootCount := by
  classical
  exact Fintype.card_congr D.positiveNegativeEquiv

/-- The ordered positive-root parameter group as an actual represented affine
group, a finite power of `𝔾ₐ`.  A later SGA 3 adapter chooses the order and
constructs its multiplication map into the ambient reductive group. -/
noncomputable def positiveRootParameterGroup
    (D : AE3NormalizedRootRecoveryData p s R n) : AffineGroupHopf R :=
  AffineGroupHopf.pow (AdditiveGroupCoordinate.affineGroup R) D.positiveRootCount

/-- The ordered negative-root parameter group as an actual represented affine
group, again a finite power of `𝔾ₐ`. -/
noncomputable def negativeRootParameterGroup
    (D : AE3NormalizedRootRecoveryData p s R n) : AffineGroupHopf R :=
  AffineGroupHopf.pow (AdditiveGroupCoordinate.affineGroup R) D.negativeRootCount

/-! ### Ordered root-product maps -/

/-- A fixed finite ordering of the positive roots.  The construction is
noncomputable but the resulting comparison theorem is independent of choosing
the same ordering on both sides. -/
noncomputable def positiveRootEquivFin
    (D : AE3NormalizedRootRecoveryData p s R n) :
    D.PositiveRoot ≃ Fin D.positiveRootCount := by
  classical
  exact Fintype.equivFin D.PositiveRoot

/-- A fixed finite ordering of the negative roots. -/
noncomputable def negativeRootEquivFin
    (D : AE3NormalizedRootRecoveryData p s R n) :
    D.NegativeRoot ≃ Fin D.negativeRootCount := by
  classical
  exact Fintype.equivFin D.NegativeRoot

/-- The first ordered positive-root family as scheme maps `𝔾ₐ → GL_n`. -/
noncomputable def positiveRootMapFamily₁
    (D : AE3NormalizedRootRecoveryData p s R n) :
    Fin D.positiveRootCount →
      AffineGroupHopf.SchemeHom (AdditiveGroupCoordinate.affineGroup R)
        (GeneralLinearCoordinate.affineGroup n R) :=
  fun i => (D.representedRootHom₁ ((D.positiveRootEquivFin).symm i).1).toSchemeHom

/-- The second ordered positive-root family as scheme maps `𝔾ₐ → GL_n`. -/
noncomputable def positiveRootMapFamily₂
    (D : AE3NormalizedRootRecoveryData p s R n) :
    Fin D.positiveRootCount →
      AffineGroupHopf.SchemeHom (AdditiveGroupCoordinate.affineGroup R)
        (GeneralLinearCoordinate.affineGroup n R) :=
  fun i => (D.representedRootHom₂ ((D.positiveRootEquivFin).symm i).1).toSchemeHom

/-- The first ordered negative-root family as scheme maps `𝔾ₐ → GL_n`. -/
noncomputable def negativeRootMapFamily₁
    (D : AE3NormalizedRootRecoveryData p s R n) :
    Fin D.negativeRootCount →
      AffineGroupHopf.SchemeHom (AdditiveGroupCoordinate.affineGroup R)
        (GeneralLinearCoordinate.affineGroup n R) :=
  fun i => (D.representedRootHom₁ ((D.negativeRootEquivFin).symm i).1).toSchemeHom

/-- The second ordered negative-root family as scheme maps `𝔾ₐ → GL_n`. -/
noncomputable def negativeRootMapFamily₂
    (D : AE3NormalizedRootRecoveryData p s R n) :
    Fin D.negativeRootCount →
      AffineGroupHopf.SchemeHom (AdditiveGroupCoordinate.affineGroup R)
        (GeneralLinearCoordinate.affineGroup n R) :=
  fun i => (D.representedRootHom₂ ((D.negativeRootEquivFin).symm i).1).toSchemeHom

theorem positiveRootMapFamilies_equal
    (D : AE3NormalizedRootRecoveryData p s R n) :
    D.positiveRootMapFamily₁ = D.positiveRootMapFamily₂ := by
  funext i
  exact congrArg AffineGroupHopf.Hom.toSchemeHom
    (D.representedRootHoms_equal ((D.positiveRootEquivFin).symm i).1)

theorem negativeRootMapFamilies_equal
    (D : AE3NormalizedRootRecoveryData p s R n) :
    D.negativeRootMapFamily₁ = D.negativeRootMapFamily₂ := by
  funext i
  exact congrArg AffineGroupHopf.Hom.toSchemeHom
    (D.representedRootHoms_equal ((D.negativeRootEquivFin).symm i).1)

/-- The first actual ordered positive-root product `𝔾ₐ^r → GL_n`. -/
noncomputable def positiveOrderedRootMap₁
    (D : AE3NormalizedRootRecoveryData p s R n) :
    AffineGroupHopf.SchemeHom D.positiveRootParameterGroup
      (GeneralLinearCoordinate.affineGroup n R) :=
  AffineGroupHopf.orderedProductMaps (GeneralLinearCoordinate.affineGroup n R)
    (AdditiveGroupCoordinate.affineGroup R) D.positiveRootCount
    D.positiveRootMapFamily₁

/-- The second actual ordered positive-root product `𝔾ₐ^r → GL_n`. -/
noncomputable def positiveOrderedRootMap₂
    (D : AE3NormalizedRootRecoveryData p s R n) :
    AffineGroupHopf.SchemeHom D.positiveRootParameterGroup
      (GeneralLinearCoordinate.affineGroup n R) :=
  AffineGroupHopf.orderedProductMaps (GeneralLinearCoordinate.affineGroup n R)
    (AdditiveGroupCoordinate.affineGroup R) D.positiveRootCount
    D.positiveRootMapFamily₂

/-- The first actual ordered negative-root product `𝔾ₐ^r → GL_n`. -/
noncomputable def negativeOrderedRootMap₁
    (D : AE3NormalizedRootRecoveryData p s R n) :
    AffineGroupHopf.SchemeHom D.negativeRootParameterGroup
      (GeneralLinearCoordinate.affineGroup n R) :=
  AffineGroupHopf.orderedProductMaps (GeneralLinearCoordinate.affineGroup n R)
    (AdditiveGroupCoordinate.affineGroup R) D.negativeRootCount
    D.negativeRootMapFamily₁

/-- The second actual ordered negative-root product `𝔾ₐ^r → GL_n`. -/
noncomputable def negativeOrderedRootMap₂
    (D : AE3NormalizedRootRecoveryData p s R n) :
    AffineGroupHopf.SchemeHom D.negativeRootParameterGroup
      (GeneralLinearCoordinate.affineGroup n R) :=
  AffineGroupHopf.orderedProductMaps (GeneralLinearCoordinate.affineGroup n R)
    (AdditiveGroupCoordinate.affineGroup R) D.negativeRootCount
    D.negativeRootMapFamily₂

/-- Equality of the two actual ordered positive-root multiplication maps. -/
theorem positiveOrderedRootMaps_equal
    (D : AE3NormalizedRootRecoveryData p s R n) :
    D.positiveOrderedRootMap₁ = D.positiveOrderedRootMap₂ := by
  unfold positiveOrderedRootMap₁ positiveOrderedRootMap₂
  exact congrArg
    (AffineGroupHopf.orderedProductMaps (GeneralLinearCoordinate.affineGroup n R)
      (AdditiveGroupCoordinate.affineGroup R) D.positiveRootCount)
    D.positiveRootMapFamilies_equal

/-- Equality of the two actual ordered negative-root multiplication maps. -/
theorem negativeOrderedRootMaps_equal
    (D : AE3NormalizedRootRecoveryData p s R n) :
    D.negativeOrderedRootMap₁ = D.negativeOrderedRootMap₂ := by
  unfold negativeOrderedRootMap₁ negativeOrderedRootMap₂
  exact congrArg
    (AffineGroupHopf.orderedProductMaps (GeneralLinearCoordinate.affineGroup n R)
      (AdditiveGroupCoordinate.affineGroup R) D.negativeRootCount)
    D.negativeRootMapFamilies_equal

end AE3NormalizedRootRecoveryData
end VasiuICM

#print axioms VasiuICM.AE3NormalizedRootRecoveryData.normalizedRootFamily_eq
#print axioms VasiuICM.AE3NormalizedRootRecoveryData.normalizedRootFamilies_equal
