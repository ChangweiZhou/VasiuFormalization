import RequestProject.Conditional.CanonicalAdjacentQuotient
import RequestProject.Conditional.CanonicalCompletedStageEndpoints
import RequestProject.Verified.AdjacentQuotientAlgAction

/-!
# The in-range canonical global adjacent action (new-prompt Round: Prompt 2, §3)

For `hi : i < T.n` the honest adjacent order-two quotient acts on the adjacent
stage `A_{i+1}` by `A_i`-algebra automorphisms via
`TwoGroupTower.adjacentQuotientAlgAction`.  Precomposing with the in-range
canonical/honest quotient equivalence `canonicalAdjacentQuotientEquiv`, we obtain
the same action phrased over the *padded* canonical quotient
`CanonicalAdjacentQuotient T i`, ready to be base-changed twice by the generic
exact-carrier module `VasiuICM.SimultaneousBaseChange`.

* `canonicalGlobalAdjacentAction` — the padded-quotient action on `A_{i+1}` over
  `A_i`.
* `canonicalGlobalAdjacentAction_apply` — its value in terms of the honest action.
* `canonicalGlobalAdjacentAction_fixes_lower` — it fixes the image of `A_i`.

The subsequent double base change (Prompt 2, §4–§8) instantiates the generic
module twice, `A → A_p` and `A_p → R`; those steps are downstream of this file.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]

/-- **The in-range canonical global adjacent action** (Prompt 2, §3).

The honest adjacent action `T.adjacentQuotientAlgAction hi` of the order-two
quotient on `A_{i+1}` over `A_i`, precomposed with the canonical/honest quotient
equivalence so that its domain is the padded `CanonicalAdjacentQuotient T i`.  The
`A_i`-algebra structure on `A_{i+1}` is the adjacent inclusion `T.adjacentHom hi`. -/
noncomputable def canonicalGlobalAdjacentAction (T : TwoGroupTower B G) (i : ℕ) (hi : i < T.n) :
    letI : Algebra (T.StageRing i) (T.StageRing (i+1)) := (T.adjacentHom hi).toAlgebra
    CanonicalAdjacentQuotient T i →*
      (T.StageRing (i+1) ≃ₐ[T.StageRing i] T.StageRing (i+1)) := by
  letI := T.adjacentQuotient_normal hi
  letI : Algebra (T.StageRing i) (T.StageRing (i+1)) := (T.adjacentHom hi).toAlgebra
  exact (T.adjacentQuotientAlgAction hi).comp
    (canonicalAdjacentQuotientEquiv T i hi).toMonoidHom

/-- **Value of the canonical global adjacent action** (Prompt 2, §3): it is the
honest action evaluated at the transported quotient element. -/
theorem canonicalGlobalAdjacentAction_apply (T : TwoGroupTower B G) (i : ℕ) (hi : i < T.n)
    (q : CanonicalAdjacentQuotient T i) :
    letI := T.adjacentQuotient_normal hi
    letI : Algebra (T.StageRing i) (T.StageRing (i+1)) := (T.adjacentHom hi).toAlgebra
    canonicalGlobalAdjacentAction T i hi q
      = T.adjacentQuotientAlgAction hi (canonicalAdjacentQuotientEquiv T i hi q) := rfl

/-- **The canonical global adjacent action fixes the lower stage** (Prompt 2, §3):
every automorphism is `A_i`-algebra linear, so it fixes the image of `A_i`. -/
theorem canonicalGlobalAdjacentAction_fixes_lower (T : TwoGroupTower B G) (i : ℕ) (hi : i < T.n)
    (q : CanonicalAdjacentQuotient T i) (x : T.StageRing i) :
    letI := T.adjacentQuotient_normal hi
    letI : Algebra (T.StageRing i) (T.StageRing (i+1)) := (T.adjacentHom hi).toAlgebra
    canonicalGlobalAdjacentAction T i hi q (algebraMap (T.StageRing i) (T.StageRing (i+1)) x)
      = algebraMap (T.StageRing i) (T.StageRing (i+1)) x := by
  letI := T.adjacentQuotient_normal hi
  letI : Algebra (T.StageRing i) (T.StageRing (i+1)) := (T.adjacentHom hi).toAlgebra
  exact AlgEquiv.commutes _ x

/-! ## Padded-carrier global action and first (localized) base change (Prompt 1, §4–§9) -/

section BaseChange

open scoped TensorProduct

variable {A : Type*} [CommRing A] [Algebra A B] [SMulCommClass G A B]

/-- **The padded-carrier global adjacent action** (Prompt 1, §4 support).

The honest in-range action `canonicalGlobalAdjacentAction T i hi` on `A_{i+1}`
over `A_i` is transported, by conjugation with the index-congruence equivalence
`stageCongrAlgEquiv` (which identifies `A_{min (i+1) n}` with `A_{i+1}` in range),
to an action on the padded stage `A_{min (i+1) n}` over `A_{min i n}` for the
lower-to-upper algebra `canonicalGlobalStageAlgebra`.  This is the exact `ρ`
fed to the generic simultaneous-base-change module. -/
noncomputable def canonicalPaddedAdjacentAction (T : TwoGroupTower B G) (i : ℕ) (hi : i < T.n) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    CanonicalAdjacentQuotient T i →*
      (T.StageRing (canonicalStageIndex T (i + 1))
        ≃ₐ[T.StageRing (canonicalStageIndex T i)]
       T.StageRing (canonicalStageIndex T (i + 1))) := by
  letI := T.adjacentQuotient_normal hi
  letI := T.stageBaseAlgebra (A := A) i
  letI := T.stageBaseAlgebra (A := A) (i + 1)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI : Algebra (T.StageRing i) (T.StageRing (i + 1)) := (T.adjacentHom hi).toAlgebra
  letI : IsScalarTower A (T.StageRing i) (T.StageRing (i + 1)) :=
    IsScalarTower.of_algebraMap_eq (fun a => ((T.adjacentAlgHom hi).commutes a).symm)
  letI := canonicalGlobalStageAlgebra (A := A) T i
  refine
    { toFun := fun q => AlgEquiv.ofRingEquiv
        (f := (AlgEquiv.autCongr
            (stageCongrAlgEquiv T (canonicalStageIndex_succ_eq T hi)).symm
            ((canonicalGlobalAdjacentAction T i hi q).restrictScalars A)).toRingEquiv)
        (fun x => ?_)
      map_one' := ?_
      map_mul' := ?_ }
  · -- commutes: the conjugated automorphism fixes the image of the lower stage
    show (stageCongrAlgEquiv (A := A) T (canonicalStageIndex_succ_eq T hi)).symm
        (canonicalGlobalAdjacentAction T i hi q
          ((stageCongrAlgEquiv (A := A) T (canonicalStageIndex_succ_eq T hi))
            (algebraMap (T.StageRing (canonicalStageIndex T i))
              (T.StageRing (canonicalStageIndex T (i + 1))) x)))
      = algebraMap (T.StageRing (canonicalStageIndex T i))
          (T.StageRing (canonicalStageIndex T (i + 1))) x
    have hz : (stageCongrAlgEquiv (A := A) T (canonicalStageIndex_succ_eq T hi))
          (algebraMap (T.StageRing (canonicalStageIndex T i))
            (T.StageRing (canonicalStageIndex T (i + 1))) x)
        = algebraMap (T.StageRing i) (T.StageRing (i + 1))
            (stageCongrAlgEquiv (A := A) T (canonicalStageIndex_of_lt T hi) x) := by
      apply Subtype.ext
      rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
      show ((canonicalGlobalStageMap (A := A) T i x : _) : B)
        = (((T.adjacentHom hi) (stageCongrAlgEquiv (A := A) T (canonicalStageIndex_of_lt T hi) x)) : B)
      rw [canonicalGlobalStageMap_coe]
      rfl
    rw [hz, canonicalGlobalAdjacentAction_fixes_lower, ← hz]
    exact (stageCongrAlgEquiv (A := A) T (canonicalStageIndex_succ_eq T hi)).symm_apply_apply _
  · apply AlgEquiv.ext
    intro x
    simp only [map_one]
    rfl
  · intro a b
    apply AlgEquiv.ext
    intro x
    simp only [map_mul]
    rfl

/-- **Value of the padded-carrier global action** (Prompt 1, §4).

The padded automorphism is the honest action conjugated by the upper index
congruence `E = stageCongrAlgEquiv (canonicalStageIndex_succ_eq T hi)`:
`q • y = E.symm (canonicalGlobalAdjacentAction q (E y))`. -/
theorem canonicalPaddedAdjacentAction_apply (T : TwoGroupTower B G) (i : ℕ) (hi : i < T.n)
    (q : CanonicalAdjacentQuotient T i)
    (y : T.StageRing (canonicalStageIndex T (i + 1))) :
    letI := T.adjacentQuotient_normal hi
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := T.stageBaseAlgebra (A := A) i
    letI := T.stageBaseAlgebra (A := A) (i + 1)
    letI := canonicalGlobalStageAlgebra (A := A) T i
    canonicalPaddedAdjacentAction (A := A) T i hi q y
      = (stageCongrAlgEquiv (A := A) T (canonicalStageIndex_succ_eq T hi)).symm
          (canonicalGlobalAdjacentAction T i hi q
            ((stageCongrAlgEquiv (A := A) T (canonicalStageIndex_succ_eq T hi)) y)) := rfl

/-- **Invariance of the padded-carrier global action** (Prompt 1, §7 support).

The padded stage `A_{min (i+1) n}` is the ring of `Q_i`-invariants of
`A_{min i n}` for the padded action, transported from the honest adjacent
invariant identity `T.adjacent_isInvariant` through the index-congruence
equivalence. -/
theorem canonicalPaddedAdjacent_isInvariant (T : TwoGroupTower B G) (i : ℕ) (hi : i < T.n) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    letI : MulSemiringAction (CanonicalAdjacentQuotient T i)
        (T.StageRing (canonicalStageIndex T (i + 1))) :=
      MulSemiringAction.compHom _ (canonicalPaddedAdjacentAction (A := A) T i hi)
    Algebra.IsInvariant (T.StageRing (canonicalStageIndex T i))
      (T.StageRing (canonicalStageIndex T (i + 1))) (CanonicalAdjacentQuotient T i) := by
  letI := T.adjacentQuotient_normal hi
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := T.stageBaseAlgebra (A := A) i
  letI := T.stageBaseAlgebra (A := A) (i + 1)
  letI : Algebra (T.StageRing i) (T.StageRing (i + 1)) := (T.adjacentHom hi).toAlgebra
  letI : MulSemiringAction (CanonicalAdjacentQuotient T i)
      (T.StageRing (canonicalStageIndex T (i + 1))) :=
    MulSemiringAction.compHom _ (canonicalPaddedAdjacentAction (A := A) T i hi)
  letI : MulSemiringAction (TwoGroupTower.AdjacentQuotient T i hi) (T.StageRing (i + 1)) :=
    MulSemiringAction.compHom _ (T.adjacentQuotientAction hi)
  set E := stageCongrAlgEquiv (A := A) T (canonicalStageIndex_succ_eq T hi)
  refine ⟨fun b hb => ?_⟩
  -- `E b` is fixed by the honest adjacent action
  have hfix : ∀ g : TwoGroupTower.AdjacentQuotient T i hi,
      T.adjacentQuotientAction hi g (E b) = E b := by
    intro g
    obtain ⟨q, rfl⟩ := (canonicalAdjacentQuotientEquiv T i hi).surjective g
    have hbq : canonicalPaddedAdjacentAction (A := A) T i hi q b = b := hb q
    rw [canonicalPaddedAdjacentAction_apply] at hbq
    have hEb : canonicalGlobalAdjacentAction T i hi q (E b) = E b := by
      have := congrArg E hbq
      rwa [E.apply_symm_apply] at this
    calc T.adjacentQuotientAction hi (canonicalAdjacentQuotientEquiv T i hi q) (E b)
        = (T.adjacentQuotientAlgAction hi (canonicalAdjacentQuotientEquiv T i hi q) (E b)
            : T.StageRing (i + 1)) := rfl
      _ = canonicalGlobalAdjacentAction T i hi q (E b) := rfl
      _ = E b := hEb
  obtain ⟨a', ha'⟩ := (T.adjacent_isInvariant hi).isInvariant (E b) hfix
  refine ⟨stageCongrAlgEquiv (A := A) T (canonicalStageIndex_of_lt T hi).symm a', ?_⟩
  apply Subtype.ext
  rw [RingHom.algebraMap_toAlgebra]
  show ((canonicalGlobalStageMap (A := A) T i
      (stageCongrAlgEquiv (A := A) T (canonicalStageIndex_of_lt T hi).symm a')) : B) = (b : B)
  rw [canonicalGlobalStageMap_coe]
  have h := congrArg (fun z : T.StageRing (i + 1) => (z : B)) ha'
  rw [RingHom.algebraMap_toAlgebra] at h
  exact h

/-- **Injectivity of the padded-carrier transition map** (Prompt 1, §8 support).

`canonicalGlobalStageMap T i` is the identity on underlying elements of `B`
(a subring inclusion), hence injective. -/
theorem canonicalPaddedAdjacent_injective (T : TwoGroupTower B G) (i : ℕ) :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    Function.Injective (canonicalGlobalStageMap (A := A) T i) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  intro x y h
  apply Subtype.ext
  have hx := canonicalGlobalStageMap_coe (A := A) T i x
  have hy := canonicalGlobalStageMap_coe (A := A) T i y
  rw [h] at hx
  rw [hx] at hy
  exact hy

/-- **Relative module-finiteness of the padded transition** (Prompt 1, §9
support).  In range and given the zero-stage finiteness inputs (from `Dquot`),
`A_{min (i+1) n}` is module-finite over `A_{min i n}` for
`canonicalGlobalStageAlgebra`. -/
theorem canonicalPaddedAdjacent_finite (T : TwoGroupTower B G) (i : ℕ) (hi : i < T.n)
    [IsNoetherianRing (T.StageRing 0)] [Module.Finite (T.StageRing 0) B] :
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
    letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
    letI := canonicalGlobalStageAlgebra (A := A) T i
    Module.Finite (T.StageRing (canonicalStageIndex T i))
      (T.StageRing (canonicalStageIndex T (i + 1))) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T i)
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T (i + 1))
  letI := canonicalGlobalStageAlgebra (A := A) T i
  letI := T.stageBaseAlgebra (A := A) i
  letI := T.stageBaseAlgebra (A := A) (i + 1)
  letI : Algebra (T.StageRing i) (T.StageRing (i + 1)) := (T.adjacentHom hi).toAlgebra
  haveI : Module.Finite (T.StageRing i) (T.StageRing (i + 1)) := T.adjacent_moduleFinite hi
  refine Module.Finite.of_equiv_equiv
    (stageCongrAlgEquiv (A := A) T (canonicalStageIndex_of_lt T hi).symm).toRingEquiv
    (stageCongrAlgEquiv (A := A) T (canonicalStageIndex_succ_eq T hi).symm).toRingEquiv ?_
  refine RingHom.ext fun x => ?_
  apply Subtype.ext
  show ((algebraMap (T.StageRing (canonicalStageIndex T i))
      (T.StageRing (canonicalStageIndex T (i + 1)))
      (stageCongrAlgEquiv (A := A) T (canonicalStageIndex_of_lt T hi).symm x)) : B)
    = ((stageCongrAlgEquiv (A := A) T (canonicalStageIndex_succ_eq T hi).symm
        (algebraMap (T.StageRing i) (T.StageRing (i + 1)) x)) : B)
  rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
  show ((canonicalGlobalStageMap (A := A) T i
      (stageCongrAlgEquiv (A := A) T (canonicalStageIndex_of_lt T hi).symm x)) : B) = _
  rw [canonicalGlobalStageMap_coe]
  rfl

end BaseChange

end VasiuICM.Conditional
