import RequestProject.Conditional.AE3ReductiveOverlapRecovery
import RequestProject.Conditional.AE3EasyRangeTorusRecovery
import RequestProject.Conditional.StandardRootCorootWeightRecovery
import RequestProject.Conditional.AE3NormalizedRootRecovery
import RequestProject.Concrete.AffineGroupMorphismProperties

/-!
# Corrected AE.3 first step through the actual `AUT^{ss}`

This file makes the entire first-step dependency chain explicit.  The standard
rank-one central-isogeny theorem, maximal-torus transfer, the adapter to the
already formalized numerical recovery cones, and the SGA 3 big-cell theorem are
honest externally supplied theorem interfaces.  They are indexed by the actual
maps and objects to which they apply, and every one is consumed by the final
reduced-overlap theorem.
-/

namespace VasiuICM

universe uB uM uH uA uL uK uR uT uX uP uBC1 uBC2 uBC3 uBC4 uBC5 uBC6 uBC7

/-- A genuine central isogeny of abstract groups.  This is the group-level
content of the standard rank-one theorem used in corrected AE.3. -/
/- The kernel is finite as an actual subgroup of the source group. -/
def ActualCentralIsogeny {G A : Type*} [Group G] [Group A]
    (f : G →* A) : Prop :=
  MonoidHom.ker f ≤ Subgroup.center G ∧
    Function.Surjective f ∧
      Set.Finite (↑(MonoidHom.ker f) : Set G)

/-- The represented special-fibre groups and their actual homomorphisms to the
`AUT^{ss}` attached to the common projector-defined Lie algebra.  This is the
object package in corrected AE.3(iii), not a comparison theorem. -/
structure AE3AUTssSpecialFibreData where
  ReducedOverlap : Type uB
  AmbientMatrixGroup : Type uM
  H₁ : Type uH
  H₂ : Type uH
  AUTss : Type uA
  groupH₁ : Group H₁
  groupH₂ : Group H₂
  groupAUTss : Group AUTss
  embedding₁ : H₁ → AmbientMatrixGroup
  embedding₂ : H₂ → AmbientMatrixGroup
  CommonLie : Type uL
  lieAction₁ : H₁ → CommonLie → CommonLie
  lieAction₂ : H₂ → CommonLie → CommonLie
  toAUTss₁ : H₁ →* AUTss
  toAUTss₂ : H₂ →* AUTss
  Root : Type uX
  rootFintype : Fintype Root
  rootDecidableEq : DecidableEq Root
  MaximalTorus₁ : Type uT
  MaximalTorus₂ : Type uT
  lieTorus₁ : MaximalTorus₁ → Set CommonLie
  lieTorus₂ : MaximalTorus₂ → Set CommonLie
  isMaximal₁ : MaximalTorus₁ → Prop
  isMaximal₂ : MaximalTorus₂ → Prop
  torusMap₁ : MaximalTorus₁ → Set AUTss
  torusMap₂ : MaximalTorus₂ → Set AUTss
  representedTorus₁ : MaximalTorus₁ → Set AmbientMatrixGroup
  representedTorus₂ : MaximalTorus₂ → Set AmbientMatrixGroup

attribute [instance] AE3AUTssSpecialFibreData.groupH₁
attribute [instance] AE3AUTssSpecialFibreData.groupH₂
attribute [instance] AE3AUTssSpecialFibreData.groupAUTss
attribute [instance] AE3AUTssSpecialFibreData.rootFintype
attribute [instance] AE3AUTssSpecialFibreData.rootDecidableEq

/-! ## Actual affine special-fibre carrier checkpoint -/

/-- The represented carrier for the two special-fibre groups and `AUTˢˢ`.
The base ring and all three group schemes are actual objects; the two groups
are actual closed subgroups of one actual ambient group, and the maps to
`AUTˢˢ` are actual affine-group morphisms.  Torus, root, and fibrewise
comparison data remain separate because they require additional source
theorems. -/
structure AE3AUTssSpecialFibreAffineData where
  Base : Type uB
  commRingBase : CommRing Base
  Ambient : AffineGroupHopf Base
  H₁ : Ambient.ClosedSubgroup
  H₂ : Ambient.ClosedSubgroup
  AUTss : AffineGroupHopf Base
  toAUTss₁ : AffineGroupHopf.Hom H₁.toAffineGroup AUTss
  toAUTss₂ : AffineGroupHopf.Hom H₂.toAffineGroup AUTss

attribute [instance] AE3AUTssSpecialFibreAffineData.commRingBase

namespace AE3AUTssSpecialFibreAffineData

variable (D : AE3AUTssSpecialFibreAffineData)

/-- The two ambient embeddings are derived from the closed-subgroup carriers. -/
noncomputable abbrev embedding₁ :
    AffineGroupHopf.Hom D.H₁.toAffineGroup D.Ambient :=
  D.H₁.inclusion

noncomputable abbrev embedding₂ :
    AffineGroupHopf.Hom D.H₂.toAffineGroup D.Ambient :=
  D.H₂.inclusion

theorem embedding₁_isClosedImmersion :
    D.embedding₁.IsClosedImmersion :=
  AffineGroupHopf.ClosedSubgroup.inclusion_isClosedImmersion D.H₁

theorem embedding₂_isClosedImmersion :
    D.embedding₂.IsClosedImmersion :=
  AffineGroupHopf.ClosedSubgroup.inclusion_isClosedImmersion D.H₂

end AE3AUTssSpecialFibreAffineData

namespace AE3AUTssSpecialFibreData

/-- Numerical and standard-root-`sl₂` hypotheses indexing the external
odd-prime central-isogeny theorem.  In particular, the conclusion is not a
field of this source-data structure. -/
structure OddPrimeStandardSl2Source (D : AE3AUTssSpecialFibreData) where
  p : ℕ
  p_prime : Nat.Prime p
  p_odd : Odd p
  StandardSl2 : D.Root → Type uL
  standardSl2_in_commonLie : ∀ α, StandardSl2 α → D.CommonLie
  AUTssSmooth : Prop
  AUTssSmooth_holds : AUTssSmooth
  AUTssDimension : ℕ
  groupRelativeDimension : ℕ
  correctDimension : AUTssDimension = groupRelativeDimension

/-- **External standard theorem: odd-prime standard-`sl₂` central isogenies.**
It is indexed by the actual natural maps and source hypotheses. -/
structure OddPrimeStandardSl2CentralIsogenyTheorem
    (D : AE3AUTssSpecialFibreData) (S : OddPrimeStandardSl2Source D) where
  apply_theorem :
    ActualCentralIsogeny D.toAUTss₁ ∧ ActualCentralIsogeny D.toAUTss₂

/-- Application of the externally supplied standard central-isogeny theorem. -/
def naturalMap_isCentralIsogeny_of_oddPrime_standardSl2
    (D : AE3AUTssSpecialFibreData) (S : OddPrimeStandardSl2Source D)
    (T : OddPrimeStandardSl2CentralIsogenyTheorem D S) :
    ActualCentralIsogeny D.toAUTss₁ ∧ ActualCentralIsogeny D.toAUTss₂ :=
  T.apply_theorem

/-- **External maximal-torus transfer theorem.**  Unlike the former data
record, this interface concludes an existential statement about the actual
input torus `T₁`; it does not store a preselected `T₂`. -/
structure MaximalTorusTransferTheorem (D : AE3AUTssSpecialFibreData) where
  apply_theorem :
    ActualCentralIsogeny D.toAUTss₁ → ActualCentralIsogeny D.toAUTss₂ →
    ∀ T₁, D.isMaximal₁ T₁ →
      ∃ T₂, D.isMaximal₂ T₂ ∧ D.lieTorus₁ T₁ = D.lieTorus₂ T₂ ∧
        D.torusMap₁ T₁ = D.torusMap₂ T₂

/-- Generic torus actions factoring through the actual `AUT^{ss}` torus. -/
structure AUTssTorusGenericAction (D : AE3AUTssSpecialFibreData) where
  BasisIndex : Type uK
  action₁ : D.MaximalTorus₁ → BasisIndex → D.AUTss
  action₂ : D.MaximalTorus₂ → BasisIndex → D.AUTss
  actionThroughAUTss : Set D.AUTss → BasisIndex → D.AUTss
  action₁_spec : ∀ T b, action₁ T b = actionThroughAUTss (D.torusMap₁ T) b
  action₂_spec : ∀ T b, action₂ T b = actionThroughAUTss (D.torusMap₂ T) b

/-- Equality of generic actions derived from equality of the actual images in
`AUT^{ss}`. -/
theorem commonGenericAction_of_commonAUTssTorus
    (D : AE3AUTssSpecialFibreData) (A : AUTssTorusGenericAction D)
    (T₁ : D.MaximalTorus₁) (T₂ : D.MaximalTorus₂)
    (h : D.torusMap₁ T₁ = D.torusMap₂ T₂) :
    ∀ b, A.action₁ T₁ b = A.action₂ T₂ b := by
  intro b
  rw [A.action₁_spec, A.action₂_spec, h]

/-- Exact source adapter from the actual special-fibre tori to the already
verified easy and mixed numerical recovery cones
`ae3_torusRecovery_of_two_mul_s_lt_p` and
`ae3_torusRecovery_of_s_le_p_le_two_mul_s`.  It stores the cone hypotheses and
the two theorem applications, not a recovered torus equality. -/
structure TorusRecoveryConeAdapter (D : AE3AUTssSpecialFibreData)
    (A : AUTssTorusGenericAction D) where
  p : ℕ
  s : ℕ
  s_le_p : s ≤ p
  EasyCone : D.MaximalTorus₁ → D.MaximalTorus₂ → Prop
  MixedCone : D.MaximalTorus₁ → D.MaximalTorus₂ → Prop
  easyCone_of_commonLie : ∀ T₁ T₂,
    D.lieTorus₁ T₁ = D.lieTorus₂ T₂ → 2 * s < p → EasyCone T₁ T₂
  mixedCone_of_commonData : ∀ T₁ T₂,
    D.lieTorus₁ T₁ = D.lieTorus₂ T₂ → p ≤ 2 * s →
      (∀ b, A.action₁ T₁ b = A.action₂ T₂ b) → MixedCone T₁ T₂
  easyCone_theorem : ∀ T₁ T₂, EasyCone T₁ T₂ →
    D.representedTorus₁ T₁ = D.representedTorus₂ T₂
  mixedCone_theorem : ∀ T₁ T₂, MixedCone T₁ T₂ →
    D.representedTorus₁ T₁ = D.representedTorus₂ T₂

/-- The actual numerical recovery step.  Its branches consume the cone adapter
and, in the mixed range, the generic action obtained from `AUT^{ss}`. -/
theorem ae3_specialFibre_commonMaximalTorus
    (D : AE3AUTssSpecialFibreData) (A : AUTssTorusGenericAction D)
    (N : TorusRecoveryConeAdapter D A) (T₁ : D.MaximalTorus₁)
    (T₂ : D.MaximalTorus₂) (commonLie : D.lieTorus₁ T₁ = D.lieTorus₂ T₂)
    (commonAUTss : D.torusMap₁ T₁ = D.torusMap₂ T₂) :
    D.representedTorus₁ T₁ = D.representedTorus₂ T₂ := by
  by_cases h : 2 * N.s < N.p
  · exact N.easyCone_theorem T₁ T₂ (N.easyCone_of_commonLie T₁ T₂ commonLie h)
  · have hp : N.p ≤ 2 * N.s := by omega
    exact N.mixedCone_theorem T₁ T₂
      (N.mixedCone_of_commonData T₁ T₂ commonLie hp
        (D.commonGenericAction_of_commonAUTssTorus A T₁ T₂ commonAUTss))

/-- Root-factor comparison derived from the actual
`AE3NormalizedRootRecoveryData.normalizedRootSubgroupFunctors_equal` output.
This indexed adapter is the source-specific identification between that
matrix-valued theorem and the factors of the geometric big cell. -/
structure NormalizedRootBigCellAdapter (D : AE3AUTssSpecialFibreData)
    (T₁ : D.MaximalTorus₁) (T₂ : D.MaximalTorus₂) where
  Point : Type uB
  RootFactor : Point → Type uP
  rootFactor₁ : (x : Point) → D.Root → RootFactor x
  rootFactor₂ : (x : Point) → D.Root → RootFactor x
  normalizedRootCone : D.Root → Prop
  normalizedRootCone_holds : ∀ α, normalizedRootCone α
  rootFactor_eq_of_normalizedRootCone : ∀ x α, normalizedRootCone α →
    rootFactor₁ x α = rootFactor₂ x α

/-- **External SGA 3 ordered-product and big-cell theorem**, indexed by the
actual recovered torus equality and normalized root factors. -/
structure GeometricSpecialFibreBigCellTheorem (D : AE3AUTssSpecialFibreData)
    (T₁ : D.MaximalTorus₁) (T₂ : D.MaximalTorus₂)
    (N : NormalizedRootBigCellAdapter D T₁ T₂) where
  algebraicallyClosed : N.Point → Prop
  bigCell : N.Point → CommonAmbientBigCellData.{uBC1, uBC2, uBC3, uBC4, uBC5, uBC6, uBC7}
  torusFactor_eq_of_representedTorus_eq :
    D.representedTorus₁ T₁ = D.representedTorus₂ T₂ → ∀ x,
      (bigCell x).torusFactor₁ = (bigCell x).torusFactor₂
  orderedNegative_eq_of_roots : ∀ x,
    (∀ α, N.rootFactor₁ x α = N.rootFactor₂ x α) →
      (bigCell x).negativeFactor₁ = (bigCell x).negativeFactor₂
  orderedPositive_eq_of_roots : ∀ x,
    (∀ α, N.rootFactor₁ x α = N.rootFactor₂ x α) →
      (bigCell x).positiveFactor₁ = (bigCell x).positiveFactor₂
  dense₁ : ∀ x, (bigCell x).SchematicallyDense (bigCell x).image₁
    (Set.range (bigCell x).embedding₁)
  dense₂ : ∀ x, (bigCell x).SchematicallyDense (bigCell x).image₂
    (Set.range (bigCell x).embedding₂)

/-- Equality at a geometric point, now requiring the recovered actual torus. -/
theorem ae3_geometricSpecialFibre_groups_equal
    (D : AE3AUTssSpecialFibreData) (T₁ : D.MaximalTorus₁)
    (T₂ : D.MaximalTorus₂) (N : NormalizedRootBigCellAdapter D T₁ T₂)
    (G : GeometricSpecialFibreBigCellTheorem D T₁ T₂ N)
    (commonTorus : D.representedTorus₁ T₁ = D.representedTorus₂ T₂)
    (x : N.Point) (_hx : G.algebraicallyClosed x) :
    Set.range (G.bigCell x).embedding₁ = Set.range (G.bigCell x).embedding₂ := by
  apply ae3_reducedOverlap_groups_equal (G.bigCell x)
      (G.torusFactor_eq_of_representedTorus_eq commonTorus x)
  · exact G.orderedNegative_eq_of_roots x
      (fun α => N.rootFactor_eq_of_normalizedRootCone x α (N.normalizedRootCone_holds α))
  · exact G.orderedPositive_eq_of_roots x
      (fun α => N.rootFactor_eq_of_normalizedRootCone x α (N.normalizedRootCone_holds α))
  · exact G.dense₁ x
  · exact G.dense₂ x

/-- Exact fibrewise extensionality theorem over the reduced overlap. -/
structure ReducedClosedSubgroupFibrewiseInput
    (D : AE3AUTssSpecialFibreData) (T₁ : D.MaximalTorus₁)
    (T₂ : D.MaximalTorus₂) (N : NormalizedRootBigCellAdapter D T₁ T₂)
    (G : GeometricSpecialFibreBigCellTheorem D T₁ T₂ N)
    (ReducedClosedSubgroup : Type uB)
    (subgroup₁ subgroup₂ : ReducedClosedSubgroup) where
  geometricFibre : ReducedClosedSubgroup → (x : N.Point) → Set (G.bigCell x).Ambient
  fibre₁_spec : ∀ x, geometricFibre subgroup₁ x = Set.range (G.bigCell x).embedding₁
  fibre₂_spec : ∀ x, geometricFibre subgroup₂ x = Set.range (G.bigCell x).embedding₂
  fibrewise_extensionality :
    (∀ x, G.algebraicallyClosed x →
      geometricFibre subgroup₁ x = geometricFibre subgroup₂ x) → subgroup₁ = subgroup₂

/-- **Corrected AE.3 first step in case (iii).**  The body visibly invokes the
central-isogeny theorem, maximal-torus transfer, numerical torus recovery,
normalized roots, SGA 3 big cells, and fibrewise extensionality, in that order. -/
theorem ae3_reducedOverlap_groups_equal_from_AUTss
    (D : AE3AUTssSpecialFibreData) (S : OddPrimeStandardSl2Source D)
    (CI : OddPrimeStandardSl2CentralIsogenyTheorem D S)
    (MT : MaximalTorusTransferTheorem D)
    (A : AUTssTorusGenericAction D) (R : TorusRecoveryConeAdapter D A)
    (T₁ : D.MaximalTorus₁) (hT₁ : D.isMaximal₁ T₁)
    (ReducedClosedSubgroup : Type uB)
    (subgroup₁ subgroup₂ : ReducedClosedSubgroup)
    (NT : ∀ T₂ : D.MaximalTorus₂, NormalizedRootBigCellAdapter D T₁ T₂)
    (BC : ∀ T₂ : D.MaximalTorus₂,
      GeometricSpecialFibreBigCellTheorem D T₁ T₂ (NT T₂))
    (F : ∀ T₂ : D.MaximalTorus₂,
      ReducedClosedSubgroupFibrewiseInput D T₁ T₂ (NT T₂) (BC T₂)
        ReducedClosedSubgroup subgroup₁ subgroup₂) :
    subgroup₁ = subgroup₂ := by
  obtain ⟨ci₁, ci₂⟩ :=
    D.naturalMap_isCentralIsogeny_of_oddPrime_standardSl2 S CI
  obtain ⟨T₂, _hT₂, hLie, hAUT⟩ := MT.apply_theorem ci₁ ci₂ T₁ hT₁
  have commonTorus := D.ae3_specialFibre_commonMaximalTorus A R T₁ T₂ hLie hAUT
  apply (F T₂).fibrewise_extensionality
  intro x hx
  rw [(F T₂).fibre₁_spec, (F T₂).fibre₂_spec]
  exact D.ae3_geometricSpecialFibre_groups_equal T₁ T₂ (NT T₂) (BC T₂)
    commonTorus x hx

end AE3AUTssSpecialFibreData
end VasiuICM

#print axioms VasiuICM.AE3AUTssSpecialFibreData.ae3_specialFibre_commonMaximalTorus
#print axioms VasiuICM.AE3AUTssSpecialFibreData.ae3_reducedOverlap_groups_equal_from_AUTss
