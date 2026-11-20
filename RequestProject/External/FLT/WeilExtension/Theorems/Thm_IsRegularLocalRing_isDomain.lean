/-
Statement adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `Theorems/Thm_IsRegularLocalRing_isDomain.lean`,
under Apache-2.0 (Copyright 2026 Anthropic, PBC).
See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: the donor proof module is not copied; the statement is discharged by the
already-ported `IsRegularLocalRing.isDomain'` of `SmoothRegular.Base`.
-/
import Mathlib
import RequestProject.External.FLT.WeilExtension.Compat
import RequestProject.External.FLT.SmoothRegular.Base

set_option autoImplicit false

theorem IsRegularLocalRing.isDomain (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  IsRegularLocalRing.isDomain' R
