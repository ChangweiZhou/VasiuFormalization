import Mathlib

/-!
# Audit of pinned closed-point cotangent-space APIs

This audit supports the formalization of Lemma `lem:tangent` in
`Vasiu_integral_models_streamlined.tex`.

Answers to the requested questions:

1. Mathlib already defines `IsLocalRing.CotangentSpace R` as
   `(IsLocalRing.maximalIdeal R).Cotangent`, where `Ideal.Cotangent I` is the
   quotient module `I / I²`.
2. It has a canonical module structure over `IsLocalRing.ResidueField R`.
3. `IsLocalRing.map_nonunit` sends an element of the source maximal ideal into
   the target maximal ideal for a local ring homomorphism.  Equivalently,
   item 3 of `IsLocalRing.local_hom_TFAE` gives the ideal inclusion.
4. `Ideal.map_pow`, monotonicity of ideal powers, and the preceding maximal
   ideal inclusion send the square of the source maximal ideal into the
   square of the target maximal ideal.  `Ideal.mapCotangent` packages the
   resulting quotient map.
5. Before residue fields are identified, the natural scalar map is
   `IsLocalRing.ResidueField.map`; hence the natural map is semilinear.  After
   transporting the target module structure along a residue-field
   equivalence, it is a linear map over the source residue field.
6. A ring homomorphism `theta : R → S` induces the covariant cotangent map
   `m_R/m_R² → m_S/m_S²`.

The names `Ideal.Quotient`, `Submodule.quotient`, and
`LinearMap.quotientMap` requested for inspection are not declarations in this
Mathlib version.  Quotient rings use the notation `R ⧸ I` and
`Ideal.Quotient.mk`; quotient modules use `M ⧸ N`; and `Submodule.mapQ`
constructs the induced (possibly semilinear) quotient map.
-/

#check IsLocalRing.maximalIdeal
#check Ideal.map
#check Ideal.comap
#check Ideal.map_le_iff_le_comap
#check Ideal.Quotient.mk
#check Ideal.Quotient.mk_surjective
#check Submodule.mapQ
#check Ideal.Cotangent
#check Ideal.toCotangent
#check Ideal.mapCotangent
#check Ideal.mapCotangent_toCotangent
#check IsLocalRing.CotangentSpace
#check IsLocalRing.ResidueField
#check IsLocalRing.ResidueField.map
#check map_nonunit
#check IsLocalRing.local_hom_TFAE
#check Ideal.map_pow
#check LinearEquiv.ofBijective
