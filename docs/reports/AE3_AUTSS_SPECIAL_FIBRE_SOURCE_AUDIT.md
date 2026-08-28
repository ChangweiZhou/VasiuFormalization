# Corrected AE.3: `AUT^{ss}` and the special-fibre first step

## Exact source

The source is Vasiu, *Integral canonical models of Shimura varieties of preabelian type*, Remark/Proposition 4.3.6(3), as corrected by the paragraph beginning “So to end the proof…”.  Its relevant text is:

> “So to end the proof of the fact that [the two overlap groups are equal], we need to argue the first step for iii). The natural homomorphism from [each special-fibre group] to `AUT^{ss}` is an isogeny (it is nothing else but the central isogeny [from that group to its adjoint group]; as `p` is odd this can be checked easily using standard `sl₂` Lie subalgebras of the common Lie algebra). We easily get: [the Lie algebra of the first maximal torus] is the Lie algebra of a maximal torus of [the second group] and so we can assume it is the Lie algebra of [the second maximal torus]. As in the above part referring to two subcases, we get [equality of the two tori]. As in the previous paragraph we get that [the two special-fibre groups] coincide. But the role of the residue field is just to fix some notations: the same applies to any algebraically closed field lifting a geometric point …; we just need to mention that the two indicated scalar extensions of the common Lie algebra are isomorphic (cf. the uniqueness theorem of [SGA 3, Vol. III, pp. 313–314] and the fact that the generic group descends to the stated base).”

The immediately preceding definition is essential.  `AUT^{ss}` is **not** an unspecified automorphism group: it is the semisimplification of the identity component `AUT⁰` of

```text
Aut(Lie ⊗_R l_R)_red,
```

where `Lie = im(Π) ⊂ End(M)` is the image of the projector supplied by the tensor/projector data.  The projector has generic image `Lie(H′)` and is fixed, after inverting the uniformizer, by the generic group.  Thus `AUT^{ss}` is constructed from the reduced automorphism group of this actual projector-defined Lie algebra.

The earlier “first step” says that the pullbacks of the two local closure groups to the reduction of `Spec(R/(I₁+I₂))` must coincide.  In case (iii), the quoted paragraph establishes this pointwise and invokes uniqueness to globalize it.

## Invoked results and exact formal boundaries

1. **Natural map to `AUT^{ss}`.**  The adjoint action on the common projector-defined Lie algebra gives the displayed actual homomorphism for each represented special-fibre group.
2. **Central-isogeny assertion.**  Each natural map is the natural central isogeny to the adjoint group, represented by `AUT^{ss}`.  The Lean development isolates this as `naturalMap_isCentralIsogeny_of_oddPrime_standardSl2`, indexed by the actual maps, kernels, common Lie algebra, standard rank-one subalgebras, smoothness, and dimension equality.
3. **Odd-prime rank-one argument.**  The source says this is checked using the standard `sl₂` Lie subalgebras when `p` is odd.  No more detailed proof or separate citation is supplied in this paragraph.  This is retained as the exact standard input rather than silently strengthened.
4. **Maximal-torus existence/transfer.**  A maximal torus in the first group has Lie algebra equal to the Lie algebra of a maximal torus in the second group.  The existence/transfer statement is isolated and indexed by the actual central isogenies and actual first torus; it does not identify the tori.
5. **Numerical torus recovery.**  The source refers back to the two ranges `p>2s` and `s≤p≤2s`, using standard one-dimensional subtori in the first and standard `sl₂` strings in the second.  In the mixed range, common generic action is obtained through the common actual adjoint/`AUT^{ss}` torus, not accepted as unrelated data.
6. **Normalized roots and the big cell.**  The previous paragraph invokes exponential/root recovery and [SGA 3, Vol. III, 4.1.2, p. 172] to identify open big cells and then the represented groups.
7. **SGA 3 uniqueness.**  The source explicitly cites [SGA 3, Vol. III, pp. 313–314].  This is used both for uniqueness of the relevant split reductive form/root datum after scalar extension and later in the amalgamation argument.
8. **Fibrewise equality over the reduced base.**  Passing from equality at every algebraically closed geometric point to equality of the two reduced closed subgroup schemes requires a scheme-theoretic uniqueness/extensionality theorem under the actual finite-presentation/flatness/smoothness hypotheses.  The formalization isolates precisely this result as `reducedClosedSubgroups_eq_of_geometricFibres_eq`; it does not put reduced group equality into the input data.

## Status

The rank-one central-isogeny theorem, maximal-torus transfer, and fibrewise closed-subgroup extensionality are exact external SGA 3/Borel-style boundaries.  Everything downstream is assembled using actual maps, actual tori, actual normalized root factors, and actual represented subgroup images.  No datum contains equality of the two groups, tori, root families, or geometric fibres.
