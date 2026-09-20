# FLT reuse ledger

Authorized external donor: `anthropics/fermats-last-theorem`, commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef` (Apache 2.0; license and notice
reproduced in `third_party/fermats-last-theorem/`).

| Upstream path | Upstream declaration | Local consumer | Notes |
| --- | --- | --- | --- |
| `Definitions/Def_NumberField_AdelicHaar.lean` | `NumberField.AdelicHaar.locallyCompactSpace_finiteAdeleRing` | `RequestProject/Foundations/FiniteAdeleLocallyCompact.lean` (`VasiuICM.locallyCompactSpace_finiteAdeleRing_rat`) | Smallest dependency closure only: compactness of the local integer subrings, local compactness of each adic completion, and the restricted-product criterion `RestrictedProduct.locallyCompactSpace_of_addGroup`.  Specialized to `R = ℤ`, `K = ℚ`, where compactness of `v.adicCompletionIntegers ℚ` is obtained from Mathlib's `Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv` and compactness of `ℤ_[p]`.  **No Haar-measure material is ported.** |

Earlier reuse from the same donor (period uniformization, Eisenstein
identities, torsion `weierstrassP` modularity, the dense-open open-immersion
criterion, Henselian étale lifting, affine Weil restriction) is recorded in
`third_party/fermats-last-theorem/README.md`; its consumers are
`RequestProject/Vasiu/StandardModularPeriodUniformization.lean` and
`RequestProject/Vasiu/StandardModularTauTorsionModularForm.lean`.

Downstream of the adelic entry above, and internal to this repository:

* `VasiuICM.StandardModularAdelicTopologicalGroup.rationalFiniteAdeleRing_locallyCompact`;
* `VasiuICM.StandardModularAdelicTopologicalGroup.toricIdeleGroup_locallyCompact`;
* `VasiuICM.StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact`.

The last two are *not* ported: they are proved from this repository's own
compact open integral levels of the two ambient point groups.
