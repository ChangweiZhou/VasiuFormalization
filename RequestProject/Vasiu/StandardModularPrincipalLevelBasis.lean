import RequestProject.Vasiu.StandardModularActualPrimeToPTower
import RequestProject.Vasiu.StandardModularPrincipalCongruenceBasis

/-!
# The proved principal-level neighbourhood basis and its cofinality interface

`StandardModularActualPrimeToPTower.PrincipalLevelsCofinal` is the one
group-theoretic input of the projective-limit clause of [Va3, 3.2.3 2)]: every
compact open subgroup of `G^ad(𝔸_f^p)` contains a principal congruence level
`K(N)^p`. It is now a theorem, not a caller input to the limit theorem.

The mathematical proof is in `StandardModularPrincipalCongruenceBasis`, below
the production layer: compactness, common refinements and trivial intersection
of the actual principal levels imply the neighbourhood-basis property. This
module retains the previous predicate and conditional helpers for compatibility
and supplies the proved inhabitant `principalLevelsNhdsBasis`.

This closes the group-theoretic cofinality input only. Construction of the
independent modular levels and their full model remains separate work.

## Contents (no `sorry`, no new axioms)

* `PrincipalLevelsNhdsBasis` — the principal levels are a neighbourhood basis at
  `1` of `G^ad(𝔸_f^p)`.
* `principalLevelsNhdsBasis` — its proof for every prime.
* `principalLevelsCofinal_of_nhdsBasis` — it implies `PrincipalLevelsCofinal`.
* `isCofinalLevelIndex_of_nhdsBasis` — hence the cofinal-index hypothesis
  consumed by `CofinalLevelLimit.isLimitOfLevels_of_cofinal`.
-/

noncomputable section

namespace VasiuICM
namespace StandardModularPrincipalLevelBasis

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics FiniteLevel
open StandardModularHeckePrimeToPModel
open StandardModularPrimeToPCompactOpenLevels
open StandardModularActualPrimeToPTower

variable {p : ℕ} {hp : p.Prime}

/-- **The principal levels form a neighbourhood basis at the identity.**

Every neighbourhood of `1` in `G^ad(𝔸_f^p)` contains a principal congruence
level `K(N)^p`.  This is the genuine adelic content behind the cofinality of the
principal tower, proved as `principalLevelsNhdsBasis`. -/
def PrincipalLevelsNhdsBasis (p : ℕ) (hp : p.Prime) : Prop :=
  ∀ U ∈ nhds (1 : primeToPGroup p hp),
    ∃ c : ModularPrincipalLevelIndex p,
      ((modularPrimeToPPrincipalLevel p hp c).toSubgroup : Set (primeToPGroup p hp)) ⊆ U

/-- The actual principal congruence levels form an identity neighbourhood basis. -/
theorem principalLevelsNhdsBasis (p : ℕ) (hp : p.Prime) :
    PrincipalLevelsNhdsBasis p hp :=
  StandardModularPrincipalCongruenceBasis.principalLevelsNhdsBasis p hp

/-- **The reduction.**

A compact open subgroup is an open set containing `1`, hence a neighbourhood of
`1`; so a neighbourhood basis of principal levels at the identity gives
cofinality of the principal tower among *all* compact open levels. -/
theorem principalLevelsCofinal_of_nhdsBasis (h : PrincipalLevelsNhdsBasis p hp) :
    PrincipalLevelsCofinal p hp := by
  intro H
  obtain ⟨c, hc⟩ := h (H.toSubgroup : Set (primeToPGroup p hp))
    (H.isOpen'.mem_nhds H.toSubgroup.one_mem)
  exact ⟨c, hc⟩

/-- The cofinal-index hypothesis consumed by the general cofinal-limit theorem,
from the neighbourhood basis. -/
theorem isCofinalLevelIndex_of_nhdsBasis (h : PrincipalLevelsNhdsBasis p hp) :
    IsCofinalLevelIndex (modularPrimeToPPrincipalLevel p hp) :=
  isCofinalLevelIndex_of_principalLevelsCofinal (principalLevelsCofinal_of_nhdsBasis h)

end StandardModularPrincipalLevelBasis
end VasiuICM

#print axioms VasiuICM.StandardModularPrincipalLevelBasis.principalLevelsCofinal_of_nhdsBasis
#print axioms VasiuICM.StandardModularPrincipalLevelBasis.isCofinalLevelIndex_of_nhdsBasis
