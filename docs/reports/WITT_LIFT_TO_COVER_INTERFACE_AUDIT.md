# Witt-lift-to-cover interface audit

- **Directly constructed from the Witt point:** `closedPrime`, its primality (given an irreducible DVR uniformizer), uniformizer membership, and `localMapToDVR` with its two computation formulas.
- **Chosen branch data:** `chosenPrime`, primality, and `liesOver`.
- **Standard completion/local-algebra input:** `CompletedBase`, its ring structure, `completedBaseData`, and compatibility of its localized section with the constructed Witt localization map.
- **Actual completed tower construction:** `tower`, `localBranchComparison`, relative adjacent data, strict-henselian triviality, quadratic base infrastructure, invertibility of two, and the standard product/localization invariant packages.
- **Generic-fibre input:** `finalRawEtaleAway`. This is only étaleness after inverting the uniformizer at the final raw semilocal stage; later work should derive it from the global generic-étale cover.
- **Prohibited conclusions not stored:** no `Algebra.Etale` field, no `EtaleAtPrime`, no Kummer presentation or root, no horizontal parity, no quadratic generic-fibre data, and no first bad stage.

No concrete geometric constructor of `WittLiftToCoverData` is proved here. Its construction remains the geometric GST input; the theorem consumer is now genuine and conclusion-free.
