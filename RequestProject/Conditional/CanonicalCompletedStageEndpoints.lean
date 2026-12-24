import RequestProject.Conditional.GlobalCompletedTwoGroupTower
import RequestProject.Conditional.CompletedRawTerminalComparison

/-!
# Endpoint comparisons of the canonical completed raw stage family
(new-prompt Round: Prompt 2, §7)

The padded canonical raw completed stages `CanonicalRawCompletedStage T p R i` of
`GlobalCompletedTwoGroupTower.lean` have two distinguished endpoints, which this
module identifies as **derived** equivalences (never stored as opaque fields):

* `canonicalStageZeroWholeEquiv` — the whole zero raw stage is `R`:
  `CanonicalRawCompletedStage T p R 0 ≃ₐ[R] R`.  This uses the true zero-stage
  equivalence `T.zeroBaseAlgEquiv Dquot` (requiring the invariant-ring data
  `Dquot`, Issue A) and two tensor-cancellation equivalences
  (`Algebra.TensorProduct.rid`).  It is an equivalence of the *whole* zero raw
  stage, before any factor selection.
* `canonicalTerminalRawComparison` — the terminal comparison datum
  `CompletedRawTerminalComparison A B A_p R (CanonicalRawCompletedStage T p R T.n)`,
  derived from `T.lastBaseAlgEquiv : A_n ≃ₐ[A] B` base-changed twice along
  `A → A_p → R`.  This is *derived*, not stored.

The helper `stageCongrAlgEquiv` is the `A`-algebra-equivalence form of the
index-congruence identification (needed to bridge `min i T.n` with the honest
endpoint indices `0` and `T.n`).
-/

namespace VasiuICM.Conditional

open scoped TensorProduct
open VasiuICM.Verified

variable {A B G : Type*} [CommRing A] [CommRing B] [Group G] [Finite G]
  [MulSemiringAction G B] [Algebra A B] [SMulCommClass G A B]

/-- **Index-congruence `A`-algebra equivalence** between two stage rings with
equal index.  When `a = b` the invariant subrings coincide; this packages the
canonical identity identification as an `A`-algebra equivalence. -/
noncomputable def stageCongrAlgEquiv (T : TwoGroupTower B G) {a b : ℕ} (h : a = b) :
    letI := T.stageBaseAlgebra (A := A) a
    letI := T.stageBaseAlgebra (A := A) b
    T.StageRing a ≃ₐ[A] T.StageRing b :=
  letI := T.stageBaseAlgebra (A := A) a
  letI := T.stageBaseAlgebra (A := A) b
  { RingEquiv.subringCongr (by rw [h]) with
    map_smul' := fun r x => by apply Subtype.ext; rfl }

/-- **The whole zero raw stage is `R`** (Prompt 2, §7).

`CanonicalRawCompletedStage T p R 0 = R ⊗_{A_p} (A_p ⊗_A A_0)`; using the true
zero-stage equivalence `A_0 ≃ₐ[A] A` (from `Dquot`, Issue A) and the two tensor
cancellations `A_p ⊗_A A ≃ A_p` and `R ⊗_{A_p} A_p ≃ R`, the whole zero raw stage
is `R`.  This is the equivalence of the *whole* raw stage, before factor
selection. -/
noncomputable def canonicalStageZeroWholeEquiv (T : TwoGroupTower B G)
    (Dquot : FiniteGroupQuotientData A B G)
    (p : Ideal A) [p.IsPrime] (R : Type*) [CommRing R]
    [Algebra (Localization.AtPrime p) R] :
    CanonicalRawCompletedStage T p R 0 ≃ₐ[R] R := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T 0)
  letI := T.stageBaseAlgebra (A := A) 0
  have e0 : T.StageRing (canonicalStageIndex T 0) ≃ₐ[A] A :=
    (stageCongrAlgEquiv T (canonicalStageIndex_zero T)).trans (T.zeroStageToBaseAlgEquiv Dquot)
  refine (Algebra.TensorProduct.congr AlgEquiv.refl
    ((Algebra.TensorProduct.congr AlgEquiv.refl e0).trans
      (Algebra.TensorProduct.rid A (Localization.AtPrime p) (Localization.AtPrime p)))).trans ?_
  exact Algebra.TensorProduct.rid (Localization.AtPrime p) R R

/-- **Terminal raw comparison, derived** (Prompt 2, §7).

The primitive comparison datum identifying the completed base change of the raw
local algebra `A_p ⊗_A B` with the terminal padded raw stage
`CanonicalRawCompletedStage T p R T.n`.  It is *derived* from the terminal
equivalence `T.lastBaseAlgEquiv : A_n ≃ₐ[A] B` base-changed twice along
`A → A_p → R` — never stored as an opaque field. -/
noncomputable def canonicalTerminalRawComparison (T : TwoGroupTower B G)
    (p : Ideal A) [p.IsPrime] (R : Type*) [CommRing R]
    [Algebra (Localization.AtPrime p) R] :
    CompletedRawTerminalComparison A B (Localization.AtPrime p) R
      (CanonicalRawCompletedStage T p R T.n) := by
  letI := T.stageBaseAlgebra (A := A) (canonicalStageIndex T T.n)
  letI := T.stageBaseAlgebra (A := A) T.n
  refine { comparison := ?_ }
  have e : T.StageRing (canonicalStageIndex T T.n) ≃ₐ[A] B :=
    (stageCongrAlgEquiv T (canonicalStageIndex_length T)).trans (T.lastBaseAlgEquiv)
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl)
    (Algebra.TensorProduct.congr (AlgEquiv.refl) e)).symm

end VasiuICM.Conditional
