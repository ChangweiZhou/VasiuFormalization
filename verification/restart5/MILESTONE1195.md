# M1195 — faithfully-flat descent of smooth algebras

`VasiuICM.smooth_of_faithful_tensorBaseChange D S B` proves Smooth(D,B) from faithful flatness of D→S, finite presentation of D→B, and smoothness of the ACTUAL tensor base change S→S⊗D B. All rings are commutative in one universe. Companion formal-smoothness result retains finite presentation explicitly.

No kernel-equality or presentation-smoothness certificate is a terminal input. The actual extension kernel is computed with lTensor_ker; conormal injectivity follows from faithful-flat contraction of I². H¹ vanishing descends using the canonical polynomial Generators.self presentation and its smooth base change. Ω is finitely presented by the ORIGINAL FP hypothesis; its flatness descends through the genuine pushout, so it is projective. No flat/projective conflation, axiom substitution, cap increase or target change.

Four focused modules, three necessary helper importers, standard axioms propext/Classical.choice/Quot.sound only; terminal endpoint probe-only. Logical predecessor M1194, actual remote M1155/publication blocked. Uses pinned mathlib only, no external donor execution.

Still needed: actual-stage scheme smoothness specialization with exact affine pullback comparisons, group operations/laws and geometric connectedness; arbitrary extensible-open abelian purity, genuine healthiness, original M1/Target M remain open.
