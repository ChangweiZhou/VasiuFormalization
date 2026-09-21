import RequestProject.Vasiu.StandardModularActualPrimeToPTower

/-!
# Reducing principal-level cofinality to a neighbourhood basis at the identity

`StandardModularActualPrimeToPTower.PrincipalLevelsCofinal` is the one
group-theoretic input of the projective-limit clause of [Va3, 3.2.3 2)]: every
compact open subgroup of `G^ad(𝔸_f^p)` contains a principal congruence level
`K(N)^p`.  It is currently an explicit hypothesis of every result that needs it.

This module does not discharge it.  What it does is **reduce** it to a strictly
smaller and more standard statement: that the principal levels form a
neighbourhood basis at the identity.  The reduction is the trivial direction —
a compact *open* subgroup is a neighbourhood of `1` because it contains `1` —
but it matters, because it replaces a quantifier over all compact open subgroups
by a condition at a single point, which is the form in which the adelic
neighbourhood-basis material of
`RequestProject/Vasiu/StandardModularAwayFromPNeighbourhoodBasis.lean`
(`exists_integralMultiple_subset_of_mem_nhds_zero`) is already stated.

So the remaining obligation for the inverse-limit construction is exactly
`PrincipalLevelsNhdsBasis`, and nothing larger.

## Contents (no `sorry`, no new axioms)

* `PrincipalLevelsNhdsBasis` — the principal levels are a neighbourhood basis at
  `1` of `G^ad(𝔸_f^p)`.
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
principal tower; it is stated here and proved nowhere in this repository. -/
def PrincipalLevelsNhdsBasis (p : ℕ) (hp : p.Prime) : Prop :=
  ∀ U ∈ nhds (1 : primeToPGroup p hp),
    ∃ c : ModularPrincipalLevelIndex p,
      ((modularPrimeToPPrincipalLevel p hp c).toSubgroup : Set (primeToPGroup p hp)) ⊆ U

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
