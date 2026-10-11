# Checked actual derived restriction checkpoint

## Actual derived restriction and the field-level dimension defect (2026-10-11)

Literal restriction of module sheaves along an open immersion is additive and preserves finite limits and colimits. The constructed derived Ext groups therefore have an actual restriction map, using the canonical unit-sheaf comparison. This map is natural in the coefficient sheaf; in degree zero it is exactly the original restriction of sections.

The exact-functor map on derived Ext preserves composition and degree-zero morphisms. It also takes the genuine extension class of a short exact sequence to the genuine extension class of its mapped sequence. The proof identifies the connecting arrow by the distinguished-triangle axiom, full faithfulness of single complexes in degree zero, and the original epimorphism. No uniqueness or exactness premise is supplied by the user.

Consequently the actual connecting obstruction commutes with open restriction on literal sections. In particular, the original identity principal-parts Ext obstruction restricts to the already constructed obstruction on every original open subscheme, with its actual restricted unit coefficients. This relates the existing global and open obstructions by a derived-category map rather than merely comparing their zero loci.

For the original abelian curve over any field, the actual positive-divisor section module and the image of its genuine derived obstruction satisfy the unconditional formula

  dim H0(O(n * e)) + dim(image of delta_n) = n + 1.

The dimensions are over the original global coefficient ring of Spec K, canonically isomorphic to K. The proof turns the produced nonempty principal-parts neighborhood into the whole field base, obtains its actual basis indexed by Fin n, proves injectivity of the original structural constants, and applies rank-nullity to both maps of the actual section sequence. The full H1 is neither assumed finite-dimensional nor assigned a rank. For positive n, the expected section dimension n is now reduced numerically to the remaining assertion that the actual connecting image has dimension one.

12 exact local source checks and 17 standard-only axiom reports are recorded in verification/actual-derived-restriction-field-defect-20261011. Previously published affine models, localization, and obstruction sources are reused unchanged. No hosted CI or repository-wide audit was run; all checks retained one Lean process, 6500 MB, and 180 seconds per source.

H1 rank, connecting-image rank, positive-divisor section local freeness and expected ranks, arbitrary and higher-cohomology base change, relative Riemann-Roch, and arbitrary-family Weierstrass presentation existence remain open. The numerical defect formula and derived restriction do not establish the missing H1/image ranks or any base-change statement. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate.

