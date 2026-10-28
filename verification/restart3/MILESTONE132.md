# M132 — Flat-map fibre criterion and actual original boundary line

Over a noetherian ring, a linear map between flat modules which is injective after tensoring with every field algebra has flat cokernel and remains injective after tensoring with every module. Neither source nor target is assumed finite; cokernel flatness is proved, not assumed. The proof embeds each prime quotient into its fraction field, uses flatness to detect injectivity, performs native finite-module prime dévissage, and proves the ideal-tensor flatness criterion. All field-algebra structures are genuinely tested; no flatness of the field map is required.

Separately, an actual original principal-parts Čech witness defines a base-linear boundary line into Q=C1(O)/range d0. The actual d1 descends to Q, annihilates this line, and descends further to Q/image(line), with literal quotient readback formulas. No injectivity of these particular geometric maps is assumed or claimed. Q is not H1.

Both sources checked under fixed Lean 4.28.0 limits; printed axioms only propext, Classical.choice, Quot.sound. One boundary readback theorem has a harmless unused smoothness-variable warning.

Remaining genuine geometric bridges: original source principal-parts generator transport and nonvanishing on field fibres; field generation by the same actual boundary line; then application of the checked criterion to these actual maps. No positive relative H0 base change, local freeness, finite relative H1 or perfect complex is claimed here. The rejected arbitrary flat-complex shortcut is not used.

Predecessor M131 2e03fa68a00a45b620ad1592ee42c9a0acb25a81. Approved sequential normal-fast-forward publication only.
