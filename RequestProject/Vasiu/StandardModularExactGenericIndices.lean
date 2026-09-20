import RequestProject.Vasiu.StandardModularHeckeBoundaryLevelAudit

/-!
# The exact production indices of the modular prime-to-`p` transfer

Informal source references.

* `Va3_src/Va3_2003.tex`, §2.4 and §3.2.7(3): a finite map of Shimura
  quadruples `(G₂,X₂,H₂,v₂) → (G₁,X₁,H₁,v₁)`; the *toric-part replacement*
  enlarges `(G₂,X₂)` by a `𝔾ₘ` factor.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the component comparison consuming the
  toric target-to-cover map.
* `Vasiu_integral_models_streamlined.tex`, §8.1: the Hodge-cover, adjoint and
  toric-target objects of the modular production.

This module **freezes the exact indices** consumed by the modular `M1` path, as
actual `CanonicalModelIndex boundary` values:

* `coverIndex` — the `GL₂` Hodge cover at principal level three, i.e. the index
  of the modular curve `Y(3)` viewed as `Sh_{K(3)}(GL₂, X)`;
* `adjointIndex` — the `PGL₂` adjoint datum at the image level, i.e. the index
  of the adjoint Shimura variety `Sh_{K(3)^{ad}}(PGL₂, X^{ad})`;
* `targetIndex` — the `GL₂ × 𝔾ₘ` toric target at the product level, i.e. the
  index of `Sh_{H₂}(GL₂ × 𝔾ₘ, X × {pt})`;
* `coverIndexAtCoverPrime` — the repeated cover index used by the finite
  target-to-cover map of Lemma 6.2.3.  It is *the same index* as `coverIndex`
  (`coverIndexAtCoverPrime_eq_coverIndex`), because the modular reflex prime
  records coincide; this repetition is legitimate.

It then proves the *separation* facts which the round-2 audit demanded:

* all three indices share one reflex field and one reflex prime
  (`reflexField_eq`, `reflexPrime_heq`), so agreement of reflex data carries no
  information;
* nevertheless the three indices are pairwise distinct
  (`coverIndex_ne_adjointIndex`, `targetIndex_ne_coverIndex`,
  `targetIndex_ne_adjointIndex`), because their Shimura data — and, for the
  toric target, also the represented group — differ.

The residual defect of the *old* boundary is recorded in
`StandardModularHeckeBoundaryLevelAudit`: it sends all three of these distinct
indices to one and the same generic object.  The actual objects attached to
them are constructed in `StandardModularExactGenericObjects`.
-/

noncomputable section

namespace VasiuICM
namespace StandardModularExactGenericIndices

open ModularCurveLiteralSemantics

variable (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p)

/-- **Production index 1 — the Hodge/source cover.**

Group: represented `GL₂` over `ℚ`.  Datum: `.cover`.  Level: the principal
level-three prime-to-`p` level `GL₂(ℤ_p) K^p(3)`.  Prime: the modular reflex
prime over `p`.  The Shimura variety it indexes is the fine modular curve
`Y(3) = Sh_{K(3)}(GL₂, X)` over `ℚ`. -/
def coverIndex : CanonicalModelIndex boundary where
  group := ModularCurveShimura.rationalGroup
  level := standardModularCoverPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)
  datum := .cover
  reflexPrime := basePrime p hp

/-- **Production index 2 — the adjoint/base datum.**

Group: represented `PGL₂` over `ℚ`.  Datum: `.adjoint`.  Level: the image of
the cover level under `GL₂ → PGL₂`.  The Shimura variety it indexes is the
adjoint modular object `Sh_{K(3)^{ad}}(PGL₂, X^{ad})` over `ℚ`, *not* `Y(3)`. -/
def adjointIndex : CanonicalModelIndex boundary where
  group := ModularCurveShimura.adjointGroup
  level := standardModularAdjointPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)
  datum := .adjoint
  reflexPrime := basePrime p hp

/-- **Production index 3 — the toric target.**

Group: represented `GL₂ × 𝔾ₘ` over `ℚ`.  Datum: `.target`.  Level: the product
of the cover level with the assembled principal level-three idele subgroup.
The Shimura variety it indexes is Va3's toric-part replacement
`Sh_{H₂}(GL₂ × 𝔾ₘ, X × {pt})` over `ℚ`. -/
def targetIndex : CanonicalModelIndex boundary where
  group := ModularCurveToricTarget.group
  level := toricTargetPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)
  datum := .target
  reflexPrime := basePrime p hp

/-- **Production index 4 — the cover index at the cover prime** of the finite
target-to-cover map.  The modular production computes the cover prime as the
same record as the base prime, so this is literally the same index as
`coverIndex`. -/
def coverIndexAtCoverPrime : CanonicalModelIndex boundary := coverIndex p hp five_le_p

theorem coverIndexAtCoverPrime_eq_coverIndex :
    coverIndexAtCoverPrime p hp five_le_p = coverIndex p hp five_le_p := rfl

/-! ## Agreement of reflex data -/

/-- Every datum of the modular Shimura boundary has the same reflex field. -/
theorem reflexField_eq (X Y : boundary.Datum) :
    boundary.reflexField X = boundary.reflexField Y := rfl

/-- All three production indices carry the same reflex prime record. -/
theorem reflexPrime_eq_cover_adjoint :
    (coverIndex p hp five_le_p).reflexPrime = (adjointIndex p hp five_le_p).reflexPrime := rfl

theorem reflexPrime_eq_target_cover :
    (targetIndex p hp five_le_p).reflexPrime = (coverIndex p hp five_le_p).reflexPrime := rfl

/-! ## The indices are nevertheless pairwise distinct -/

/-- **Equality of reflex data does not identify the cover and adjoint
indices.**  Their Shimura data differ. -/
theorem coverIndex_ne_adjointIndex :
    coverIndex p hp five_le_p ≠ adjointIndex p hp five_le_p := by
  intro h
  have hd : (Datum.cover : boundary.Datum) = Datum.adjoint :=
    congrArg CanonicalModelIndex.datum h
  exact Datum.noConfusion hd

/-- **Equality of reflex data does not identify the toric-target and cover
indices.** -/
theorem targetIndex_ne_coverIndex :
    targetIndex p hp five_le_p ≠ coverIndex p hp five_le_p := by
  intro h
  have hd : (Datum.target : boundary.Datum) = Datum.cover :=
    congrArg CanonicalModelIndex.datum h
  exact Datum.noConfusion hd

/-- **Equality of reflex data does not identify the toric-target and adjoint
indices.** -/
theorem targetIndex_ne_adjointIndex :
    targetIndex p hp five_le_p ≠ adjointIndex p hp five_le_p := by
  intro h
  have hd : (Datum.target : boundary.Datum) = Datum.adjoint :=
    congrArg CanonicalModelIndex.datum h
  exact Datum.noConfusion hd

/-! ## The residual defect of the index-blind boundary, at these exact indices -/

open StandardModularHeckePrimeToPModel StandardModularHeckeBoundaryLevelAudit

/-- **The old boundary collapses the three distinct production indices.**  At
the exact indices frozen above, the level-blind boundary of
`StandardModularHeckePrimeToPModel` assigns one and the same generic object.
This is the statement the present round replaces. -/
theorem heckeBoundary_collapses_indices {p : ℕ} {hp : p.Prime}
    (X : ModularPrimeToPICM p hp) (five_le_p : 5 ≤ p) :
    X.heckeBoundary.genericShimuraVariety
        (coverIndex p hp five_le_p).group (coverIndex p hp five_le_p).level
        (coverIndex p hp five_le_p).datum (boundary.reflexField (.adjoint))
        (basePrime p hp) =
      X.heckeBoundary.genericShimuraVariety
        (targetIndex p hp five_le_p).group (targetIndex p hp five_le_p).level
        (targetIndex p hp five_le_p).datum (boundary.reflexField (.adjoint))
        (basePrime p hp) :=
  (targetObject_eq_coverObject X five_le_p).symm

end StandardModularExactGenericIndices
end VasiuICM
