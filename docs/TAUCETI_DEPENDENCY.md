# TauCeti dependency

Since 2026-12-25 the project depends on
[TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) (Apache-2.0), pinned in
`lakefile.toml` at `8da081f38942c3b2b4930ac863f772106d6ef9d8` (tag `v4.37.0`). It is built on the same
Mathlib `b19a33d` as this project and Stacks, so it adds no second copy.

## Rules

The rules of `docs/STACKS_DEPENDENCY.md` apply: only `RequestProject/Bridge/TauCeti*.lean` import
TauCeti; they import single files, never the whole library (more than 80,000 files); every bridge
theorem ends with `#print axioms`; a bridge theorem never weakens a statement of this project.

## Bridge files

| File | Provides | Roadmap step |
|---|---|---|
| `Bridge/TauCeti.lean` | check of the inputs: fine moduli for naive Γ(3) and Γ₁(N), Artin map, pure Shimura data and special pairs | 2, 3, 4 |
| `Bridge/TauCetiLevelThree.lean` | the level-three coordinate ring is the base change of TauCeti's universal ring (`exists_coordinateRingEquiv`), with the scaling between the two curves (`exists_scaling`) | 2 |
| `Bridge/TauCetiLevelThreeProduct.lean` | the level-three scheme is `Spec R × Spec` of the universal ring (`exists_classifyingHom`) | 2 |
| `Bridge/TauCetiLevelThreeModuli.lean` | fine moduli property of the level-three scheme for elliptic curves over arbitrary schemes (`existsUnique_levelThree`) | 2 |
| `Bridge/TauCetiArtin.lean` | the global Artin map on `(𝔸_f ⊗ E)ˣ`, geometric normalisation (`finiteArtinMap`) | 3, 4 |
