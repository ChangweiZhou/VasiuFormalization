import RequestProject.Verified.BaseChangeChartHopf
import RequestProject.Concrete.DedekindChartPatching

/-!
# A concrete non-trivial Hopf algebra cut out by its own base changes

`DedekindChartPatching` exhibits a three-chart cover of `Spec ℤ`

```
I 0 = ⊥,   I 1 = (4),   I 2 = (6)
```

covered by no earlier patching criterion, and applies the `n`-chart global
closed embedding to the *tautological* diagram, where the ambient algebra is
`ℤ` itself.

`BaseChangeChartHopf` upgrades that to an arbitrary flat Hopf algebra.  This
file records the resulting concrete instance for a Hopf algebra which is *not*
the base ring: the coordinate ring

```
𝒪(𝔾ₘ) = ℤ[x, x⁻¹] = MonoidAlgebra ℤ (Multiplicative ℤ)
```

of the multiplicative group over `ℤ`.  It is free, hence flat, and Mathlib
already equips a group algebra with its Hopf structure, so the Hopf ideal cut
out of it by the three-chart base-change diagram is `⊥`: `𝒪(𝔾ₘ)` *is* the
Hopf-algebra coordinate equalizer of its own base changes along `⊥`, `(4)`,
`(6)`.
-/

namespace VasiuICM

namespace BaseChangeHopfChartPatching

open DedekindChartPatching

/-- The coordinate ring of the multiplicative group over `ℤ`. -/
abbrev GmZ : Type := MonoidAlgebra ℤ (Multiplicative ℤ)

noncomputable instance : CommRing GmZ := MonoidAlgebra.commRing

instance : Module.Flat ℤ GmZ := inferInstance

/-- **A concrete three-chart instance of the base-change closed embedding for a
Hopf algebra other than the base ring.** -/
noncomputable def gmAmbientHopfIdeal : HopfIdeal ℤ GmZ :=
  BaseChangeChartDiagram.dedekindBaseChangeAmbientHopfIdeal (A := GmZ) zchartIdeals
    zchartIdeals_iInf_eq_bot

/-- The coordinate ring of `𝔾ₘ` over `ℤ` is cut out of itself by the zero Hopf
ideal along the three-chart cover `⊥`, `(4)`, `(6)`. -/
theorem gmAmbientHopfIdeal_eq_bot : gmAmbientHopfIdeal.toIdeal = ⊥ :=
  BaseChangeChartDiagram.dedekindBaseChangeAmbientHopfIdeal_eq_bot (A := GmZ) zchartIdeals
    zchartIdeals_iInf_eq_bot

end BaseChangeHopfChartPatching

end VasiuICM
