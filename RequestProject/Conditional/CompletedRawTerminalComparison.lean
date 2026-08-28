import RequestProject.Conditional.CompletedFirstBadStage
import RequestProject.Verified.RawLocalCoverAtPrime

/-!
# The honest terminal raw comparison (new-prompt Prompt 2)

This module introduces the *geometric comparison datum* that identifies the
completed base change of the finite raw local algebra `A_p ⊗_A B` with the
terminal raw semilocal stage of the completed two-group tower.  It is primitive
construction data (an algebra equivalence between two independently constructed
rings); it is **not** an étaleness conclusion.

It then derives the terminal raw étale-away theorem from global generic
étaleness, via:

* `rawLocalCover_etaleAway_of_globalGenericEtale` (Prompt 1);
* `completedRaw_etaleAway_of_rawLocal_etaleAway` (standard étale base change and
  away/tensor compatibility);
* `EtaleAwayFromUniformizer.of_algEquiv` (transport across the terminal
  comparison).

Closure note (2026-07-23, new-prompt Prompt 1): the base-change comparison is
no longer a `sorry`/blocker.  It is `EtaleAwayFromUniformizer.baseChange` in
`RequestProject/Conditional/EtaleAwayBaseChange.lean` ("away localization
commutes with tensor base change").  This file is fully `sorry`-free and stores
no étaleness conclusion in any structure.
-/

open scoped TensorProduct

namespace VasiuICM.Conditional

open VasiuICM.Verified

universe uV uA uB uR uTerminal

/-- **Terminal raw comparison (Prompt 2, §1).**  The primitive datum identifying
the completed base change of the finite raw local algebra `A_p ⊗_A B` with the
terminal raw semilocal stage `Terminal`.

Displayed as `Ap`-and-`R`-towers: `A → B`, `A → Ap`, `Ap → R`, `R → Terminal`;
the comparison is an `R`-algebra equivalence

```
R ⊗_{Ap} (Ap ⊗_A B) ≃ₐ[R] Terminal.
```

It stores no `EtaleAwayFromUniformizer`, `Algebra.Etale`, `Algebra.FormallyEtale`,
or selected-factor data. -/
structure CompletedRawTerminalComparison
    (A B Ap R Terminal : Type*)
    [CommRing A] [CommRing B] [CommRing Ap]
    [CommRing R] [CommRing Terminal]
    [Algebra A B]
    [Algebra A Ap]
    [Algebra Ap R]
    [Algebra R Terminal] where
  /-- The comparison equivalence identifying the completed base change of the raw
  local algebra with the terminal raw stage. -/
  comparison :
    TensorProduct Ap R (TensorProduct A Ap B) ≃ₐ[R] Terminal

/-- **Completed base change preserves generic étaleness (Prompt 2, §2).**  Given
that the raw local algebra `C` is étale away from `πp` over `Ap`, its completed
base change `R ⊗_{Ap} C` is étale away from the image of `πp` over `R`.

This is `EtaleAwayFromUniformizer.baseChange` (standard étale base change plus
the away/tensor compatibility), now fully proved; no étaleness conclusion is
stored. -/
theorem completedRaw_etaleAway_of_rawLocal_etaleAway
    {Ap R C : Type*}
    [CommRing Ap] [CommRing R] [CommRing C]
    [Algebra Ap R] [Algebra Ap C]
    (πp : Ap)
    (hC : EtaleAwayFromUniformizer Ap C πp) :
    EtaleAwayFromUniformizer R
      (TensorProduct Ap R C)
      (algebraMap Ap R πp) :=
  EtaleAwayFromUniformizer.baseChange πp hC

/-- **Terminal raw étale-away from global generic étaleness (Prompt 2, §3).**
Starting from global generic étaleness of `A → B` away from `π`, the raw local
cover `A_p ⊗_A B` is generically étale (Prompt 1), its completed base change is
generically étale (`completedRaw_etaleAway_of_rawLocal_etaleAway`), and the
terminal comparison `K` transports this to the terminal raw semilocal stage.

The proof mentions no selected factor.  The only standard inputs are the Prompt-1
raw-cover generic étaleness and the completed base change, both already isolated
as permitted base-change blockers. -/
theorem finalRawEtaleAway_of_globalGenericEtale
    {V : Type uV} {A : Type uA} {B : Type uB} {R : Type uR} {Terminal : Type uTerminal}
    [CommRing V] [CommRing A] [CommRing B]
    [CommRing R] [CommRing Terminal]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Module.Finite A B] [Algebra.FinitePresentation A B]
    (π : V) (p : Ideal A) [p.IsPrime]
    [Algebra (Localization.AtPrime p) R] [Algebra R Terminal]
    (hGen : GenericallyEtaleAwayUniformizer V A B π)
    (K : CompletedRawTerminalComparison A B (Localization.AtPrime p) R Terminal) :
    EtaleAwayFromUniformizer R Terminal
      (algebraMap (Localization.AtPrime p) R
        (algebraMap V (Localization.AtPrime p) π)) := by
  -- Prompt 1: the raw local cover is generically étale over `A_p`.
  have hRaw := rawLocalCover_etaleAway_of_globalGenericEtale
    (V := V) (A := A) (B := B) π p hGen
  -- completed base change `A_p → R` of the raw local cover.
  have hComp := completedRaw_etaleAway_of_rawLocal_etaleAway
    (Ap := Localization.AtPrime p) (R := R) (C := RawLocalCoverAtPrime A B p)
    (algebraMap V (Localization.AtPrime p) π) hRaw
  -- transport across the terminal comparison `K.comparison`.
  exact EtaleAwayFromUniformizer.of_algEquiv _ K.comparison hComp

end VasiuICM.Conditional
