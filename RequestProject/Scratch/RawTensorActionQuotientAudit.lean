import RequestProject.Verified.RawLinearActionQuotient

/-!
# Pinned Mathlib audit: quotienting a raw tensor action by its parabolic range

For `ρ : H →ₗ[k] E` and `q : Submodule k H`, the image `ρ(q)` is
`q.map ρ`, formalized by `VasiuICM.parabolicVariation`.  The induced map
`H ⧸ q →ₗ[k] E ⧸ q.map ρ` is most directly `q.mapQ (q.map ρ) ρ h`, where
`h : q ≤ (q.map ρ).comap ρ` is the elementary image witness.  Thus no
annihilation hypothesis on `q` is needed.

Its clean elementwise kernel test is
`mk x ∈ ker ↔ ρ x ∈ q.map ρ ↔ x ∈ ker ρ ⊔ q`.  The middle equivalence is
`Submodule.Quotient.mk_eq_zero`; the second is the minimal witness argument
proved as `VasiuICM.mem_parabolicVariation_iff`.  Mathlib does not provide a
single pinned theorem with precisely that latter statement.

Finally, membership in the range of
`lieToAmbientQuotient (ker ρ) q` has the same representative criterion
`x ∈ ker ρ ⊔ q`; extensionality gives
`VasiuICM.rawActionOnAmbientQuotient_ker`.
-/

#check LinearMap.range
#check LinearMap.range_comp
#check LinearMap.ker
#check LinearMap.ker_comp
#check LinearMap.quotKerEquivRange
#check Submodule.map
#check Submodule.comap
#check Submodule.mkQ
#check Submodule.liftQ
-- The requested role of `Submodule.quotientMap` is provided in this pinned
-- version by `Submodule.mapQ`; there is no declaration at that exact name.
#check Submodule.mapQ
#check Submodule.mapQ_apply
#check Submodule.Quotient.mk
#check Submodule.Quotient.eq
-- There is no pinned `Submodule.quotientEquivOfEq` at that exact name.
-- There is no pinned `Submodule.map_subtype` at that exact name.
#check LinearMap.rangeRestrict
#check Submodule.Quotient.mk_eq_zero

#check VasiuICM.parabolicVariation
#check VasiuICM.rawActionOnAmbientQuotient
#check VasiuICM.rawActionOnAmbientQuotient_mk
#check VasiuICM.mem_parabolicVariation_iff
#check VasiuICM.mem_ker_rawActionOnAmbientQuotient_iff
#check VasiuICM.rawActionOnAmbientQuotient_ker
