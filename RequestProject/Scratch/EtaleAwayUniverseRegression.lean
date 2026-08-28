import RequestProject.Conditional.EtaleAwayBaseChange
import RequestProject.Conditional.CompletedRawTerminalComparison

/-!
# Unequal-universe regression tests (new-prompt Prompt 1, §1)

This file is a *test only*.  It exercises the universe-polymorphic
étale-away transport and terminal derivation with genuinely different universe
parameters, using `ULift` to force the source/target types to live at distinct
universe levels.  `ULift` appears here only as a regression witness; the
production declarations themselves never mention `ULift`.
-/

open scoped TensorProduct

namespace VasiuICM.Conditional

universe uR uE uF uV uA uB uAp uTerminal

section AlgEquivUnequalUniverses

/-- Regression: `e : E ≃ₐ[R] F` and `EtaleAwayFromUniformizer.of_algEquiv`
elaborate with `R`, `E`, `F` in three genuinely independent universes. -/
example
    {R : Type uR} {E : Type uE} {F : Type uF}
    [CommRing R] [CommRing E] [CommRing F]
    [Algebra R E] [Algebra R F] (π : R)
    (e : E ≃ₐ[R] F)
    (h : EtaleAwayFromUniformizer R E π) :
    EtaleAwayFromUniformizer R F π :=
  EtaleAwayFromUniformizer.of_algEquiv π e h

/-- Regression with concrete unequal universes via `ULift`: `E := ULift.{uF} E₀`
lives in universe `max uE uF`, `F := ULift.{uE} F₀` lives in universe
`max uE uF` too, but they are built from base types at distinct levels `uE`, `uF`,
so `of_algEquiv` must be polymorphic to accept the equivalence. -/
example
    {R : Type uR} {E₀ : Type uE} {F₀ : Type uF}
    [CommRing R] [CommRing E₀] [CommRing F₀]
    [Algebra R E₀] [Algebra R F₀] (π : R)
    (e : ULift.{uF} E₀ ≃ₐ[R] ULift.{uE} F₀)
    (h : EtaleAwayFromUniformizer R (ULift.{uF} E₀) π) :
    EtaleAwayFromUniformizer R (ULift.{uE} F₀) π :=
  EtaleAwayFromUniformizer.of_algEquiv π e h

end AlgEquivUnequalUniverses

section BaseChangeUnequalUniverses

/-- Regression: `EtaleAwayFromUniformizer.baseChange` elaborates with `A`, `A'`,
`B` in three genuinely independent universes. -/
example
    {A : Type uR} {A' : Type uAp} {B : Type uB}
    [CommRing A] [CommRing A'] [CommRing B]
    [Algebra A A'] [Algebra A B]
    (s : A)
    (h : EtaleAwayFromUniformizer A B s) :
    EtaleAwayFromUniformizer A' (TensorProduct A A' B) (algebraMap A A' s) :=
  EtaleAwayFromUniformizer.baseChange s h

end BaseChangeUnequalUniverses

section TerminalUnequalUniverses

open VasiuICM.Verified

/-- Regression: `finalRawEtaleAway_of_globalGenericEtale` accepts
`V A B R Terminal` in five genuinely independent universes. -/
example
    {V : Type uV} {A : Type uA} {B : Type uB} {R : Type uR} {Terminal : Type uTerminal}
    [CommRing V] [CommRing A] [CommRing B] [CommRing R] [CommRing Terminal]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    [Module.Finite A B] [Algebra.FinitePresentation A B]
    (π : V) (p : Ideal A) [p.IsPrime]
    [Algebra (Localization.AtPrime p) R] [Algebra R Terminal]
    (hGen : GenericallyEtaleAwayUniformizer V A B π)
    (K : CompletedRawTerminalComparison A B (Localization.AtPrime p) R Terminal) :
    EtaleAwayFromUniformizer R Terminal
      (algebraMap (Localization.AtPrime p) R
        (algebraMap V (Localization.AtPrime p) π)) :=
  finalRawEtaleAway_of_globalGenericEtale π p hGen K

/-- Regression with concrete unequal `ULift` levels: instantiate the terminal
theorem's five type parameters at base types sitting at distinct universe levels,
witnessing that the production theorem is genuinely polymorphic (the production
theorem itself never mentions `ULift`). -/
example
    {V₀ : Type uV} {A₀ : Type uA} {B₀ : Type uB} {R₀ : Type uR} {T₀ : Type uTerminal}
    [CommRing (ULift.{uTerminal} V₀)] [CommRing (ULift.{uV} A₀)]
    [CommRing (ULift.{uA} B₀)] [CommRing (ULift.{uB} R₀)] [CommRing (ULift.{uR} T₀)]
    [Algebra (ULift.{uTerminal} V₀) (ULift.{uV} A₀)]
    [Algebra (ULift.{uTerminal} V₀) (ULift.{uA} B₀)]
    [Algebra (ULift.{uV} A₀) (ULift.{uA} B₀)]
    [IsScalarTower (ULift.{uTerminal} V₀) (ULift.{uV} A₀) (ULift.{uA} B₀)]
    [Module.Finite (ULift.{uV} A₀) (ULift.{uA} B₀)]
    [Algebra.FinitePresentation (ULift.{uV} A₀) (ULift.{uA} B₀)]
    (π : ULift.{uTerminal} V₀) (p : Ideal (ULift.{uV} A₀)) [p.IsPrime]
    [Algebra (Localization.AtPrime p) (ULift.{uB} R₀)]
    [Algebra (ULift.{uB} R₀) (ULift.{uR} T₀)]
    (hGen : GenericallyEtaleAwayUniformizer (ULift.{uTerminal} V₀) (ULift.{uV} A₀)
      (ULift.{uA} B₀) π)
    (K : CompletedRawTerminalComparison (ULift.{uV} A₀) (ULift.{uA} B₀)
      (Localization.AtPrime p) (ULift.{uB} R₀) (ULift.{uR} T₀)) :
    EtaleAwayFromUniformizer (ULift.{uB} R₀) (ULift.{uR} T₀)
      (algebraMap (Localization.AtPrime p) (ULift.{uB} R₀)
        (algebraMap (ULift.{uTerminal} V₀) (Localization.AtPrime p) π)) :=
  finalRawEtaleAway_of_globalGenericEtale π p hGen K

end TerminalUnequalUniverses

end VasiuICM.Conditional
