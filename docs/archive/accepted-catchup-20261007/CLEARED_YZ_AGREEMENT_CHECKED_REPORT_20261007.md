# Checked actual cleared Y/Z agreement

The focused module RequestProject.Vasiu.WeierstrassCubicClearedYZAgreement is accepted at source SHA256 0d8d503c72ed0b66a4988c669fc881eefc6b16460f927fc0e44f59745fd69f1c. It proves the two actual sum morphisms agree after restriction to their respective simultaneous Y/denominator principal localizations.

For arbitrary CommRing A and WeierstrassCurve A, the public endpoints VasiuICM.WeierstrassCubic.clearedSecantYZOverlap_sum and VasiuICM.WeierstrassCubic.clearedTangentYZOverlap_sum establish the secant and tangent comparisons respectively. Their proof uses actual quotient descents and ring-map factorizations through the homogeneous YZ localization. There is no field, domain, discriminant, smoothness, cancellation or caller-supplied conclusion hypothesis.

The two comparison equations are:

- clearedSecantYZOverlapToY W ≫ clearedSecantYSum W = clearedSecantYZOverlapToSecant W ≫ secantSum W
- clearedTangentYZOverlapToY W ≫ clearedTangentYSum W = clearedTangentYZOverlapToTangent W ≫ tangentNeighborhoodSum W

## Verification

One new dependency-closed focused source module passed with fourteen public #print axioms queries. Every closure is exactly [propext, Classical.choice, Quot.sound]. Three earlier MAIN attempts remain rejected and are privately preserved; the completed intentionally failing normalization diagnostic is historical evidence only. No whole-repository build was run.

Accepted receipt: 9f2d148b23dbc393e267b6e1861cc20c151195fff852c6c5373f07357571af58

Axiom log: f15b870266a2f975e1f0be66e77c796223a6ff6b0f7a7c9282db48391d318586

Binding: eb2dc92176f6e8730b8070df2efcb7b477b71cd1dc16c7fb86aa9bb3e773de72

Authorization: c95fa87bdc60914bd94c8a91b25168b32b4732de7075236209c849befeadc459

The actual project import cone has fourteen modules; seventeen project tuples were checked, comprising thirteen historical tuples and four accepted current producers. The three extra historical checks are ChartCover, ZRegularity and ZeroSection. Both complete external input brackets passed against 9,980 pinned modules and 107,940 files, with matching input and observed-identity digests. These hash checks are not fresh compilations of the imported modules.

The guarded run completed at 2026-10-07T13:11:20.835283+00:00, in 171.06958128800034 seconds, child peak 5982547968 bytes, under the approved source-specific 6.5 GiB RSS/8 GiB admission/3.25 GiB reserve/180-second/four-lock profile. It returned exit zero, reaped the child, found the owned group empty with no zombies, and released all locks. Two existing unused-simp-argument warnings remain; there were no errors or guard trips.

Genuine artifacts:

- .olean: 1,280,104 bytes; SHA256 23acb83632ce83ca21b2b509139e6ca992f97aa1cd6b04d460f00d42d5f1fadb
- .ilean: 206,814 bytes; SHA256 c181922563e0b7847b3434282aaeb01ea21a64e81e9a078e89b57a666df9908f

Public endpoint names:

- VasiuICM.WeierstrassCubic.ClearedSecantYZOverlapRing
- VasiuICM.WeierstrassCubic.ClearedTangentYZOverlapRing
- VasiuICM.WeierstrassCubic.clearedSecantYZOverlapFromY
- VasiuICM.WeierstrassCubic.clearedSecantYZOverlapFromSecant
- VasiuICM.WeierstrassCubic.clearedTangentYZOverlapFromY
- VasiuICM.WeierstrassCubic.clearedTangentYZOverlapFromTangent
- VasiuICM.WeierstrassCubic.clearedSecantYZOverlapScheme
- VasiuICM.WeierstrassCubic.clearedTangentYZOverlapScheme
- VasiuICM.WeierstrassCubic.clearedSecantYZOverlapToY
- VasiuICM.WeierstrassCubic.clearedSecantYZOverlapToSecant
- VasiuICM.WeierstrassCubic.clearedTangentYZOverlapToY
- VasiuICM.WeierstrassCubic.clearedTangentYZOverlapToTangent
- VasiuICM.WeierstrassCubic.clearedSecantYZOverlap_sum
- VasiuICM.WeierstrassCubic.clearedTangentYZOverlap_sum

## Remaining obligations

This removes the corresponding Y/Z compatibility obligations for the two actual partial addition constructions. The displayed product-localization overlaps have not yet been proved to be the categorical intersections of the actual opens in this module. Cross-pair compatibility, larger open gluing, total coverage including the input points at infinity, and global group laws remain separate. Arbitrary prime-to-p torsion/full bases and the actual all-level producer remain open.

The last verified Git head remains 2037d416de59c8f1189f94e9ca7eea1e62590db2. Publication after the earlier Intersection tranche is paused pending the user's explicit response to the denied verification-index upload. The accepted result will be privately checkpointed before further proof work; this report does not claim that pending checkpoint already exists.
