import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import RequestProject.Conditional.AE3ComponentGroups
import RequestProject.Conditional.AE3TorusLieCongruence
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Pairwise overlap groups and the nilradical thickening in corrected AE.3

This module is Prompt 7 of the Target-O architecture inversion.  For component
ideals `I_i, I_j`, it works over the actual source ring

```text
R_ij := R / (I_i + I_j),
N_ij := nilradical R_ij,
R_ij,red := R_ij / N_ij.
```

Both local closures are pulled back from `R/I_i` and `R/I_j` to `R_ij` by
affine-group and closed-subgroup base change.  Actual bialgebra equivalences
place their Hopf ideals in one represented overlap ambient.  Only then are the
two groups reduced to `R_ij,red`.

Nilpotence of `N_ij` is a theorem derived from
`IsNoetherianRing.isNilpotent_nilradical`; no ideal, exponent, or nilpotence
proof is supplied by the caller.  Reduced-fibre equality and recovery across
the nilpotent thickening are separate interfaces, and the final overlap
equality theorem visibly consumes both.
-/

namespace VasiuICM

universe u

namespace OverlapAE3Groups

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups

variable (O : Type u) [CommRing O] (pi : O)
variable (R0 : Type u) [CommRing R0] [Algebra O R0]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R0 R]
variable [IsScalarTower O R0 R]
variable (M0 : Type u) [AddCommGroup M0] [Module R0 M0]
variable (Index : Type u)
variable (I : ComponentIdealFamily R Index)
variable (G : PiLocalizedAE3Group.SourceData O pi R0 M0)
variable (C : ComponentClosureData O pi R0 R M0 Index I G)

/-! ## 1. The overlap ring and its canonical nilpotent thickening -/

/-- The actual pairwise overlap ring `R/(I_i + I_j)`. -/
abbrev OverlapRing (i j : Index) : Type u :=
  overlapBase I.ideal i j

/-- The nilradical of the actual overlap ring. -/
abbrev OverlapNilradical (i j : Index) : Ideal (OverlapRing R Index I i j) :=
  nilradical (OverlapRing R Index I i j)

/-- The reduced overlap ring `R_ij / nilradical(R_ij)`. -/
abbrev ReducedOverlapRing (i j : Index) : Type u :=
  (OverlapRing R Index I i j) ⧸ (OverlapNilradical R Index I i j)

/-- The canonical reduction map `R_ij -> R_ij,red`. -/
def overlapReduction (i j : Index) :
    OverlapRing R Index I i j →+* ReducedOverlapRing R Index I i j :=
  Ideal.Quotient.mk (OverlapNilradical R Index I i j)

/-- **Derived nilpotence of the overlap nilradical.**  Quotients of a
noetherian ring are noetherian, so Mathlib's theorem applies directly. -/
theorem overlapNilradical_isNilpotent [IsNoetherianRing R] (i j : Index) :
    IsNilpotent (OverlapNilradical R Index I i j) :=
  IsNoetherianRing.isNilpotent_nilradical (OverlapRing R Index I i j)

/-- The noetherian nilradical theorem supplies an explicit nilpotence
exponent for the actual overlap nilradical. -/
theorem exists_overlapNilradical_pow_eq_bot [IsNoetherianRing R] (i j : Index) :
    ∃ e : ℕ, (OverlapNilradical R Index I i j) ^ e = ⊥ := by
  obtain ⟨e, he⟩ := overlapNilradical_isNilpotent R Index I i j
  exact ⟨e, he⟩

/-- A chosen positive nilpotence exponent for the actual overlap nilradical.
The successor keeps the exponent in the form consumed by finite nilpotent
induction packages. -/
noncomputable def overlapNilpotenceExponent [IsNoetherianRing R] (i j : Index) :
    ℕ :=
  Classical.choose (exists_overlapNilradical_pow_eq_bot R Index I i j) + 1

/-- The chosen overlap nilpotence exponent is positive. -/
theorem overlapNilpotenceExponent_pos [IsNoetherianRing R] (i j : Index) :
    1 ≤ overlapNilpotenceExponent R Index I i j := by
  simp [overlapNilpotenceExponent]

/-- The actual overlap nilradical vanishes at the chosen positive exponent. -/
theorem overlapNilradical_pow_overlapNilpotenceExponent_eq_bot
    [IsNoetherianRing R] (i j : Index) :
    (OverlapNilradical R Index I i j) ^
        overlapNilpotenceExponent R Index I i j = ⊥ := by
  let e := Classical.choose (exists_overlapNilradical_pow_eq_bot R Index I i j)
  have he : (OverlapNilradical R Index I i j) ^ e = ⊥ :=
    Classical.choose_spec (exists_overlapNilradical_pow_eq_bot R Index I i j)
  change (OverlapNilradical R Index I i j) ^ (e + 1) = ⊥
  rw [pow_succ, he]
  simp

/-- The reduced overlap quotient is genuinely reduced. -/
theorem reducedOverlapRing_isReduced (i j : Index) :
    IsReduced (ReducedOverlapRing R Index I i j) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

/-- Corrected AE.3 torus-Lie nilpotent induction specialized to the actual
pairwise-overlap nilradical `nilradical (R/(I_i+I_j))`.  The induction length
is extracted from noetherianity of the overlap ring, not supplied by the
caller. -/
theorem torusLie_equal_over_overlapNilradical
    [IsNoetherianRing R] (i j : Index)
    {M : Type u} [AddCommGroup M]
    [Module (OverlapRing R Index I i j) M]
    (D : AE3ProjectorCorrectionData
      (R := OverlapRing R Index I i j) (M := M))
    (agreement_one :
      TorusLieCongruentMod (OverlapNilradical R Index I i j) 1
        D.TorusLie₁ D.TorusLie₂)
    (step : ∀ n, 1 ≤ n →
      n < nilpotenceExponentOfIsNilpotent (OverlapNilradical R Index I i j)
        (overlapNilradical_isNilpotent R Index I i j) →
      ActualMaximalTorusTransitionData D
        (OverlapNilradical R Index I i j) n) :
    D.TorusLie₁ = D.TorusLie₂ :=
  ae3_torusLie_equal_over_isNilpotent_overlap_actual D
    (OverlapNilradical R Index I i j)
    (overlapNilradical_isNilpotent R Index I i j)
    agreement_one step

/-! ## 2. Both local closures pulled back to the overlap -/

/-- The algebra structure for the left restriction `R/I_i -> R_ij`. -/
noncomputable def leftOverlapAlgebra (i j : Index) :
    Algebra (componentBase I.ideal i) (OverlapRing R Index I i j) :=
  (componentToOverlapLeft I.ideal i j).toRingHom.toAlgebra

/-- The algebra structure for the right restriction `R/I_j -> R_ij`. -/
noncomputable def rightOverlapAlgebra (i j : Index) :
    Algebra (componentBase I.ideal j) (OverlapRing R Index I i j) :=
  (componentToOverlapRight I.ideal i j).toRingHom.toAlgebra

/-- The left component ambient pulled back to `R_ij`. -/
noncomputable def LeftPulledAmbient (i j : Index) :
    AffineGroupHopf.{u, u} (OverlapRing R Index I i j) := by
  letI := leftOverlapAlgebra R Index I i j
  exact (C.LocalAmbient i).baseChange (OverlapRing R Index I i j)

/-- The right component ambient pulled back to `R_ij`. -/
noncomputable def RightPulledAmbient (i j : Index) :
    AffineGroupHopf.{u, u} (OverlapRing R Index I i j) := by
  letI := rightOverlapAlgebra R Index I i j
  exact (C.LocalAmbient j).baseChange (OverlapRing R Index I i j)

/-- The left local closure pulled back to `R_ij`. -/
noncomputable def LeftPulledGroup (i j : Index) :
    (LeftPulledAmbient O pi R0 R M0 Index I G C i j).ClosedSubgroup := by
  letI := leftOverlapAlgebra R Index I i j
  exact (C.HLocal i).baseChange (OverlapRing R Index I i j)

/-- The right local closure pulled back to `R_ij`. -/
noncomputable def RightPulledGroup (i j : Index) :
    (RightPulledAmbient O pi R0 R M0 Index I G C i j).ClosedSubgroup := by
  letI := rightOverlapAlgebra R Index I i j
  exact (C.HLocal j).baseChange (OverlapRing R Index I i j)

/-! ## 3. One represented overlap ambient -/

/-- The typed ambient-comparison data over `R_ij`.  Both pulled-back component
ambients are identified with one actual represented affine group.  This is the
remaining `GL(M)` comparison boundary, stated as bialgebra equivalences rather
than type equalities. -/
structure CommonAmbientData (i j : Index) where
  Ambient : AffineGroupHopf.{u, u} (OverlapRing R Index I i j)
  leftEquiv :
    (LeftPulledAmbient O pi R0 R M0 Index I G C i j).Coord
      ≃ₐc[OverlapRing R Index I i j] Ambient.Coord
  rightEquiv :
    (RightPulledAmbient O pi R0 R M0 Index I G C i j).Coord
      ≃ₐc[OverlapRing R Index I i j] Ambient.Coord

variable {i j : Index}
variable (A : CommonAmbientData O pi R0 R M0 Index I G C i j)

/-- The left overlap group as a closed subgroup of the common ambient. -/
noncomputable def LeftOverlapGroup : A.Ambient.ClosedSubgroup :=
  ⟨HopfIdeal.map A.leftEquiv.toBialgHom
    (LeftPulledGroup O pi R0 R M0 Index I G C i j).ideal⟩

/-- The right overlap group as a closed subgroup of the common ambient. -/
noncomputable def RightOverlapGroup : A.Ambient.ClosedSubgroup :=
  ⟨HopfIdeal.map A.rightEquiv.toBialgHom
    (RightPulledGroup O pi R0 R M0 Index I G C i j).ideal⟩

/-! ## 4. Reduced equality, then nilpotent-thickening recovery -/

/-- The common overlap ambient after reduction to `R_ij,red`. -/
noncomputable def ReducedAmbient :
    AffineGroupHopf.{u, u} (ReducedOverlapRing R Index I i j) :=
  A.Ambient.baseChange (ReducedOverlapRing R Index I i j)

/-- The reduced left overlap group. -/
noncomputable def ReducedLeftGroup :
    (ReducedAmbient O pi R0 R M0 Index I G C A).ClosedSubgroup :=
  (LeftOverlapGroup O pi R0 R M0 Index I G C A).baseChange
    (ReducedOverlapRing R Index I i j)

/-- The reduced right overlap group. -/
noncomputable def ReducedRightGroup :
    (ReducedAmbient O pi R0 R M0 Index I G C A).ClosedSubgroup :=
  (RightOverlapGroup O pi R0 R M0 Index I G C A).baseChange
    (ReducedOverlapRing R Index I i j)

/-- **First step only:** equality after passing to the reduced overlap base.
This datum does not assert equality over the nilpotent thickening `R_ij`. -/
structure ReducedEqualityData where
  reducedEquality :
    ReducedLeftGroup O pi R0 R M0 Index I G C A =
      ReducedRightGroup O pi R0 R M0 Index I G C A

/-- Actual full overlap equality descends to equality after reduction. -/
theorem reducedEquality_of_fullEquality
    (h :
      LeftOverlapGroup O pi R0 R M0 Index I G C A =
        RightOverlapGroup O pi R0 R M0 Index I G C A) :
    ReducedLeftGroup O pi R0 R M0 Index I G C A =
      ReducedRightGroup O pi R0 R M0 Index I G C A := by
  exact congrArg
    (fun H : A.Ambient.ClosedSubgroup =>
      H.baseChange (ReducedOverlapRing R Index I i j)) h

/-- Package reduced equality from an already proved full equality. -/
def ReducedEqualityData.ofFullEquality
    (h :
      LeftOverlapGroup O pi R0 R M0 Index I G C A =
        RightOverlapGroup O pi R0 R M0 Index I G C A) :
    ReducedEqualityData O pi R0 R M0 Index I G C A :=
  ⟨reducedEquality_of_fullEquality O pi R0 R M0 Index I G C A h⟩

/-- **Named Target-O nilpotent-thickening theorem.**  It is indexed by the
actual reduction map, actual nilradical, and actual represented groups.  The
nilpotence premise is not stored here; it is supplied by the theorem proved
above from noetherianity. -/
structure NilpotentThickeningRecoveryTheorem where
  theoremName : String :=
    "SGA 3: the two reductive overlap groups over R_ij agree when their reductions agree across the nilpotent thickening R_ij -> R_ij,red"
  recover :
    IsNilpotent (OverlapNilradical R Index I i j) →
      ReducedLeftGroup O pi R0 R M0 Index I G C A =
        ReducedRightGroup O pi R0 R M0 Index I G C A →
      LeftOverlapGroup O pi R0 R M0 Index I G C A =
        RightOverlapGroup O pi R0 R M0 Index I G C A

/-- Full overlap equality is obtained only by combining the separate reduced
equality with the named thickening theorem and the *derived* nilpotence of the
actual overlap nilradical. -/
theorem fullOverlapEquality
    [IsNoetherianRing R]
    (E : ReducedEqualityData O pi R0 R M0 Index I G C A)
    (T : NilpotentThickeningRecoveryTheorem O pi R0 R M0 Index I G C A) :
    LeftOverlapGroup O pi R0 R M0 Index I G C A =
      RightOverlapGroup O pi R0 R M0 Index I G C A :=
  T.recover (overlapNilradical_isNilpotent R Index I i j) E.reducedEquality

/-- Full overlap equality identifies the actual defining Hopf ideals in the
common overlap ambient. -/
theorem fullOverlapIdealEquality
    [IsNoetherianRing R]
    (E : ReducedEqualityData O pi R0 R M0 Index I G C A)
    (T : NilpotentThickeningRecoveryTheorem O pi R0 R M0 Index I G C A) :
    (LeftOverlapGroup O pi R0 R M0 Index I G C A).ideal =
      (RightOverlapGroup O pi R0 R M0 Index I G C A).ideal :=
  congrArg AffineGroupHopf.ClosedSubgroup.ideal
    (fullOverlapEquality O pi R0 R M0 Index I G C A E T)

/-- Full overlap equality induces the coordinate Hopf-algebra equivalence
between the two actual overlap groups. -/
noncomputable def fullOverlapCoordBialgEquiv
    [IsNoetherianRing R]
    (E : ReducedEqualityData O pi R0 R M0 Index I G C A)
    (T : NilpotentThickeningRecoveryTheorem O pi R0 R M0 Index I G C A) :
    (LeftOverlapGroup O pi R0 R M0 Index I G C A).toAffineGroup.Coord
      ≃ₐc[OverlapRing R Index I i j]
    (RightOverlapGroup O pi R0 R M0 Index I G C A).toAffineGroup.Coord :=
  HopfIdeal.quotientCongrBialg
    (fullOverlapIdealEquality O pi R0 R M0 Index I G C A E T)

/-- Full overlap equality is visible on points over every algebra of the
actual overlap base. -/
theorem fullOverlapPointsEquality
    [IsNoetherianRing R]
    (E : ReducedEqualityData O pi R0 R M0 Index I G C A)
    (T : NilpotentThickeningRecoveryTheorem O pi R0 R M0 Index I G C A)
    (S : Type u) [CommRing S] [Algebra (OverlapRing R Index I i j) S] :
    (LeftOverlapGroup O pi R0 R M0 Index I G C A).points S =
      (RightOverlapGroup O pi R0 R M0 Index I G C A).points S := by
  rw [fullOverlapEquality O pi R0 R M0 Index I G C A E T]

end OverlapAE3Groups

end VasiuICM
