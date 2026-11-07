# Annihilated ideal addition prerequisite

The map `(n, i) ↦ n + ι(i)` is now a genuine `NonUnitalAlgHom` on the ordinary product `N × I`. Its five constructor fields are proved. Native left/right inclusion compositions and pure-pair readbacks are proved.

The only additional algebraic premise is `∀ n i, n * ι i = 0`, with `ι : I →ₙₐ[A] N` given. Commutativity of N proves the opposite mixed product is zero. Multiplicativity of ι supplies the I-product term. No I-square-zero assumption is needed; annihilation implies image products vanish, not that I itself is square-zero without injectivity. Native Module/IsScalarTower/SMulCommClass instances remain in the exported API.

Four final checks passed under Lean 4.28.0 with fixed limits: focused source, named import artifact, full-universe independent axiom/body inspection, and exact original-type consumer. The consumer reconstructs all hom fields and checks its raw coordinate body and each readback. All seven export axiom closures contain only propext and Quot.sound. See VALIDATION.json for hashes and original receipt paths.

This is a prerequisite only. It is not the actual Vasiu G-map or the coordinate fiber identity. No milestone, freeze, upload, or publication was performed.
