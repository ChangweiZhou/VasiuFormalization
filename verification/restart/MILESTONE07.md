# Rebuilt standard-smooth curve valuation producer and SES class naturality

`valuationRing_of_standardSmoothCurve_localization` now PRODUCES a domain
instance and valuation-ring structure on any actual prime localization of a
standard-smooth relative-dimension-one algebra over an arbitrary field.
No domain, normality, valuation, or residue-separability premise is supplied.
The proof uses exact baseline local-normality owners, native etale polynomial
factorization and the checked quasi-finite dimension kernel. Generic primes
are included. The remaining geometric step is attaching actual scheme stalks.

`extClass_naturality` separately proves the literal native SES extension-class
identity for a morphism of short exact sequences. Its exact durable donor
commit/path/blob and attribution are retained in the source header. This is
needed for actual Mayer–Vietoris local-lift class comparison, not a kernel-only
substitute.

Both final focused checks passed unchanged caps (9.30s and3.89s), with only
propext, Classical.choice, Quot.sound in exported axiom reports. No finite P1
map, trace or residue theorem has yet been reconstructed in this restart.
