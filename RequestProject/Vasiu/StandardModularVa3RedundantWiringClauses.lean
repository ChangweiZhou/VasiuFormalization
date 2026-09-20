import RequestProject.Vasiu.StandardModularVa3DeckQuotientDerived

/-!
# The wiring clauses that are no longer caller data

Informal source references.

* `Va3_src/Va3_2003.tex`, §2.1: the ambient finite-adelic group is a locally
  compact, totally disconnected topological group — the clauses `htop`, `hlc`
  and `htd` of the modular wiring bundle.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the Mumford-descended component `𝒞_p` is
  locally of finite type over the target reflex ring — the clause `hft` of the
  same bundle.
* `Va3_src/Va3_2003.tex`, 6.1.2: the Hodge-cover model is faithfully flat over
  `Spec O_(v)` — the clause `hsurj`, the only input of the field `SFF`.

All five clauses are now theorems, and none of them is a field of
`Va3WiringInputs` any more.  They are proved where they are used, in
`StandardModularActualProductionIndex`:

* `va3WiringInputs_htop` — the instantiation of
  `AffineGroupHopf.Points.isTopologicalGroup_evaluationTopology` at the toric
  idele group;
* `va3WiringInputs_hlc` — the toric idele group has a compact open subgroup,
  namely its integral idele subgroup
  (`StandardModularAdelicTopologicalGroup.toricIdeleGroup_locallyCompact`);
* `va3WiringInputs_htd` — the instantiation of
  `AffineGroupHopf.Points.totallyDisconnectedSpace_evaluationTopology` at the
  same group, using total disconnectedness of the finite adele ring;
* `descendedComponent_locallyOfFiniteType` — from the already proved smoothness
  of the Mumford-descended component over the target reflex ring
  (`Va3EffectiveGaloisComponentDescent.descendedComponent_smooth`), since a
  smooth morphism of schemes is locally of finite type;
* `va3WiringInputs_hsurj` — from `normalizationModel_isICM` and
  `ModelGeometryBoundary.icm_surjective`.

The corresponding clause of [Va3, §2.1] for the **full** ambient group
`G₂(𝔸_f)` is `Va3CorrectedHeckeCore`'s `hlcFullDerived`, next to
`htopFullDerived` and `htdFullDerived`; it is not a field of that bundle
either.

This module only records the soundness checks for those declarations; it
introduces no declaration of its own.
-/

/-! ## Soundness check -/

#print axioms VasiuICM.StandardModularActualProduction.va3WiringInputs_htop
#print axioms VasiuICM.StandardModularActualProduction.va3WiringInputs_hlc
#print axioms VasiuICM.StandardModularActualProduction.va3WiringInputs_htd
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.va3WiringInputs_hsurj
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.descendedComponent_locallyOfFiniteType
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.hlcFullDerived
