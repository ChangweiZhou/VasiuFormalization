import RequestProject.Conditional.VasiuAE3ActualSourceData
import RequestProject.Conditional.QuotientBaseGeometry

/-!
# Quotient bases of the corrected AE.3 source package

The generic quotient-base geometry of Vasiu §4.3.6(3) — the component bases
`R/I_i`, the pairwise overlap bases `R/(I_i + I_j)`, the triple overlap bases
and all their canonical maps — lives in
`RequestProject/Conditional/QuotientBaseGeometry.lean`.  This module only
attaches that layer to the corrected AE.3 source package
`VasiuICM.VasiuAE3ActualSourceData`.

**File split (O2, 2026-08-14).**  The geometric layer was moved out so that the
`π`-localization base spine can be built on it and the source package can in
turn consume the `π`-localizations; keeping both in one module would create an
import cycle.  No declaration was renamed.
-/

namespace VasiuICM

universe u v

/-! ## Wrappers for the corrected AE.3 source package

The corrected AE.3 package `VasiuAE3ActualSourceData` carries the chart ideals
as its field `quotientIdeal : Index → Ideal R`.  **Audit (2026-08-10):** that
field is exactly an arbitrary family of ideals, with no source hypotheses
attached, and before this module it was consumed nowhere.  The two source
conditions are now available as
`QuotientBaseGeometry.IsCodimensionZeroComponentIdeal` and
`QuotientBaseGeometry.ComponentIdealFamily`; attaching them to the package
itself is deferred.  **Update (O2, 2026-08-14):** the package's base `R` is no
longer assumed to be an integral domain — it is the strict henselization of
`R₀`, hence only *reduced* — so the codimension-zero condition no longer
collapses to `⊥`/`⊤` (`IsCodimensionZeroComponentIdeal.eq_bot_or_eq_top` needs
an integral base and applies only to the auxiliary integral layer).  Attaching
the two source conditions to the package is still deferred, now for the
migration reason recorded in `AE3_PUBLIC_FRAC_R_DECONFLATION_REPORT.md`.  See
also `AE3_QUOTIENT_BASE_INFRASTRUCTURE_REPORT.md`. -/

namespace VasiuAE3ActualSourceData

open QuotientBaseGeometry

variable (D : VasiuAE3ActualSourceData.{u})

/-- **The component base `R / I_i` of Vasiu §4.3.6(3)** for the corrected AE.3
source package: the ring over which the local reductive closure `H'_i` lives. -/
abbrev ComponentBase (i : D.Index) : Type u := componentBase D.quotientIdeal i

/-- The canonical quotient map `R → R / I_i` of the package. -/
noncomputable abbrev componentQuotient (i : D.Index) : D.R →+* D.ComponentBase i :=
  QuotientBaseGeometry.componentQuotient D.quotientIdeal i

/-- **The pairwise overlap ideal `I_i + I_j`** of the package. -/
abbrev overlapIdeal (i j : D.Index) : Ideal D.R :=
  QuotientBaseGeometry.overlapIdeal D.quotientIdeal i j

/-- **The pairwise overlap base `R_{ij} = R / (I_i + I_j)`** of Vasiu
§4.3.6(3), over which the two local closures are compared.  It depends on both
chart ideals, and is *not* `D.R`. -/
abbrev OverlapBase (i j : D.Index) : Type u := overlapBase D.quotientIdeal i j

/-- **The triple overlap base `R / (I_i + I_j + I_k)`.**  Descent-formalization
construction, not a verbatim Vasiu definition; see the section note in
`QuotientBaseGeometry`. -/
abbrev TripleOverlapBase (i j k : D.Index) : Type u :=
  tripleOverlapBase D.quotientIdeal i j k

/-- Canonical restriction `R/I_i → R/(I_i+I_j)` of the package. -/
noncomputable abbrev componentToOverlapLeft (i j : D.Index) :
    D.ComponentBase i →ₐ[D.R] D.OverlapBase i j :=
  QuotientBaseGeometry.componentToOverlapLeft D.quotientIdeal i j

/-- Canonical restriction `R/I_j → R/(I_i+I_j)` of the package. -/
noncomputable abbrev componentToOverlapRight (i j : D.Index) :
    D.ComponentBase j →ₐ[D.R] D.OverlapBase i j :=
  QuotientBaseGeometry.componentToOverlapRight D.quotientIdeal i j

/-- Canonical symmetry `R/(I_i+I_j) ≃ R/(I_j+I_i)` of the package. -/
noncomputable abbrev overlapBaseComm (i j : D.Index) :
    D.OverlapBase i j ≃ₐ[D.R] D.OverlapBase j i :=
  QuotientBaseGeometry.overlapBaseComm D.quotientIdeal i j

end VasiuAE3ActualSourceData

end VasiuICM
