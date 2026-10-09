# The actual intrinsic Drinfeld tower

For m dividing n, with m,n at least two and both literal torsion kernels étale, scaling a genuine intrinsic n-basis by n/m now proves the exact m-basis divisor equality. The proof identifies the lower kernel's components using the checked upper-kernel splitting and modular annihilator arithmetic, then recovers the literal ideal equality from the disjoint graph cover.

The resulting maps on genuine basis pairs are natural under algebra base change. Identity and composition are proved for the original section-scaling formulas. These maps instantiate the existing ModuliForget interface, so transition algebra maps are constructed by the representing universal property.

For the original universal abelian curve, UnitDrinfeldLevel indexes every n ≥ 2 invertible in the actual coefficient ring, ordered by divisibility. universalDrinfeldTower supplies the actual finite representing algebra at each level, the genuine transition maps and their coherence. Each finite-level structure map and every transition morphism is proved finite. The index preorder is directed by multiplication.

universalDrinfeldLimit is the actual spectrum of the colimit of the level coordinate rings. Its projections satisfy the transition equations, and every compatible family of maps into the finite levels factors uniquely through this scheme. When an invertible level exists, the projections share the same map to the original arithmetic base. This last statement explicitly retains the nonempty-index hypothesis; it does not assert that the representing schemes have points.

## Validation

Six new producers and the necessary unchanged Concrete/LevelModuliTower artifact passed ordinary Lean 4.28.0 compilation. Source hashes and actual logs are under verification/intrinsic-drinfeld-tower-20261009. The final universal tower consumer passed in session59436, 5.857 seconds. Accepted group laws, finite étale intrinsic torsion, finite representability and prior audits were reused.

## Remaining geometry

This constructs the actual represented invertible-level tower and its inverse limit. It does not yet prove flatness, étaleness or nonemptiness of the representing algebras, constant rank of the intrinsic kernels without an existing basis, pairings, nonunit torsion or the healthy-regular extension property needed for the full canonical-model endpoint. The next direct route is to identify the genuine basis functor with an open-and-closed locus in the finite étale scheme of torsion-point pairs.
