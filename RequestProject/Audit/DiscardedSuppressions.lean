import RequestProject.Audit.Attributes
import RequestProject.Conditional.CompletedAdjacentAlternative
import RequestProject.Conditional.HodgeSeparatedTensorComparison
import RequestProject.Conditional.HodgeTwoTierTensorComparison

/-!
# Justified suppressions of the authored-discarded-evidence gate (G5a)

This module attaches `@[moonenv_discarded_ok "…"]` to the declarations whose
Gate G5a findings have been individually adjudicated as **nondefects**, and it
records the adjudication as a machine-readable payload rather than as prose in a
status file.  As everywhere else in the audit layer, the attributes are attached
retroactively so that the mathematical modules themselves need not be edited;
this is exactly the declaration-site annotation

```lean
@[moonenv_discarded_ok "…precise reason…"]
```

applied from outside the frozen module.

A suppression is **not** a silent downgrade.  Gate G5a prints

```text
suppressed authored-discarded finding:
<reason>
```

for every attached reason (see `Moonenv.suppressionSuffix`), so a gate run
carries the justification next to the finding.  (The generated
`AUDIT/gate_report.md` and the former regression fixture in
`RequestProject/Audit/GateTests.lean` pinning both halves of the behaviour — an
unsuppressed authored discarded binder is a warning/error without a reason, a
justified one is informational *with* its reason — were retired with the audit
subsystem.)

Nothing here changes any proof.  In particular no mathematical proof was edited
in order to satisfy the gate: two of the three findings are elaborator false
positives and the third is a genuinely load-bearing source binder whose deletion
was tried and broke the proof.  See `HYGIENE_TARGET_H_CLOSURE.md`.
-/

namespace Moonenv.Registry

attribute [moonenv_discarded_ok
  "G5a false positive (elaborator artefact), not evidence erasure. The source \
binder `hLie := C.tensorData.locusLieRecovery_toSubmodule` is genuinely \
consumed by `hLie.symm ▸ targetPackage`, which transports the slice package \
along the recovered equality of Lie submodules. The `▸` elaborates to a \
motive application in which the equality proof is inlined, so the elaborated \
term contains a `let`-bound copy of the binder that no longer occurs in the \
body; the authored source line is load-bearing and deleting it makes the \
definition fail to elaborate."]
  VasiuICM.HodgeTwoTierTensorComparison.toHodgeMixedTensorActionComparison

attribute [moonenv_discarded_ok
  "G5a false positive (elaborator artefact), not evidence erasure. The source \
binder `hLie` (derived Lie recovery for the full locus family) is genuinely \
consumed by `hLie.symm ▸ targetPackage`; the elaborated motive inlines the \
equality, leaving a bound copy that the traversal sees as unused. The \
authored source line is load-bearing and deleting it makes the definition \
fail to elaborate."]
  VasiuICM.HodgeSeparatedTensorComparison.toHodgeMixedTensorActionComparison

attribute [moonenv_discarded_ok
  "The apparently discarded binder is load-bearing. In \
`nonidentity_actsBySwap_under_selectedProductEquiv` the first `hq_sq : ρ q * \
ρ q = 1` is shadowed by a second `have` of the same name and is retrieved \
later from the context by the anonymous-hypothesis term `‹ρ q * ρ q = 1›`, so \
the elaborated proof binds it under a hygienic name that the traversal cannot \
match to a use. Deletion was tested: removing the binder makes the final \
`simp_all` step fail, because the shadowed `hq_sq` context is exactly what \
supplies the involutivity of `ρ q`. The line was therefore reinstated and the \
finding is disclosed rather than removed."]
  VasiuICM.Conditional.nonidentity_actsBySwap_under_selectedProductEquiv

end Moonenv.Registry
