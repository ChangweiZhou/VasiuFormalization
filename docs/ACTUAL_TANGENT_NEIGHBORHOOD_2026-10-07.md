# Actual tangent-neighborhood morphism and secant agreement

Checked on 2026-10-07 with Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

For an arbitrary commutative ring `A` and a Weierstrass curve `W` over `A`, this tranche constructs an actual open chart in the existing relative square `E ×_Spec(A) E`, an actual morphism from that chart to the existing projective cubic, and equality with the accepted secant morphism on the explicit common principal open. No smoothness, discriminant, reducedness, domain, or caller-supplied addition law is assumed.

## Mathematical construction

Write `C` for the existing affine-pair tensor-product ring, and put
`D = y₁ + y₂ + a₁*x₂ + a₃` and
`N = x₁² + x₁*x₂ + x₂² + a₂*(x₁+x₂) + a₄ - a₁*y₁`.
The two intrinsic cubic equations imply `(y₂-y₁)*D = (x₂-x₁)*N`.
On `C[1/D]`, the slope `N/D` gives coordinates satisfying the same Weierstrass equation. The proof uses polynomial identities and the inverse of `D`; it never cancels `x₁-x₂`.

The resulting ring homomorphism descends to the actual affine coordinate ring and then defines `tangentNeighborhoodSum` into the existing projective scheme. Its source has an actual open immersion into the relative square, and the map is over the original base. Restricting `D` along the diagonal gives the actual Y partial derivative.

On `C[1/((x₁-x₂)*D)]`, the constructed restriction morphisms into the tangent and secant charts are open immersions, and their compositions with the two sums are equal as scheme morphisms.

## Main endpoints

All names have the prefix `VasiuICM.WeierstrassCubic.`.

- `tangentPair_divided_difference`
- `tangentDenominator_diagonal`
- `tangentNeighborhoodSum_equation`
- `tangentNeighborhoodSumRingHom`
- `tangentNeighborhoodOpenInclusion` and `tangentNeighborhoodOpenInclusion_isOpenImmersion`
- `tangentNeighborhoodSum` and `tangentNeighborhoodSum_over`
- `tangentSecantOverlapToTangent` and `tangentSecantOverlapToSecant`, with their open-immersion instances
- `tangentSecantOverlap_sumRingHom`
- `tangentNeighborhoodSum_agrees_secantSum`

## Focused verification

One newly accepted named module: `RequestProject.Vasiu.WeierstrassCubicTangentNeighborhood`.
Its 74 named axiom queries comprise 67 public declarations and seven generated reassociation declarations. Every closure is exactly `propext`, `Classical.choice`, and `Quot.sound`. The full query list is below; the exact log and source/input/artifact evidence are in [verification/tangent-neighborhood-20261007](../verification/tangent-neighborhood-20261007/index.json).

The actual project import closure contains four historical modules plus the accepted Secant producer. The verified project superset contains thirteen historical modules plus Secant; its nine unused historical modules are explicitly recorded, and are not additional mathematical dependencies or new proof checks. Exact pre/post checks cover the qualified 9,980-module external superset. No whole-repository build was run.

The accepted run finished at `2026-10-07T04:52:05.577940+00:00`, exit 0, with strict process drain, in 164.866242801 seconds; sampled peak RSS was 3,407,368,192 bytes. The ordinary 4.5 GiB RSS / 180-second profile was retained. Two earlier source attempts were rejected and preserved separately. Their errors were repaired without changing public statements, imports, hypotheses, query count, heartbeat setting, or resource limits; rejected error-recovery axiom output is not accepted evidence.

Accepted source SHA-256: `f8f45d26b179060c8445dc2da508cc99e61a06ea6167d6a26b60ffbeaa2fb238`.
Accepted receipt SHA-256: `248820450090666e08436817d3c12d5e0a2748e7ec9fbb5897dd1c5f61c53831`.

## What this removes and what remains

The local addition construction now extends from the invertible x-difference secant chart to the intrinsic invertible-`D` neighborhood, with a proved cubic equation and actual morphism agreement on the constructed product-localization chart.

The next obligation is to identify that explicit overlap as the categorical intersection of the two actual open charts, then glue the compatible morphisms on their union. This tranche does not claim that the explicit overlap has already been proved cartesian. Complementary same-x/vertical and infinity coverage, full gluing, and the global group laws remain. A tangent-point API identification is also not asserted merely from the diagonal denominator identity.

Arbitrary prime-to-p torsion and full-level bases, their compatibility, the actual all-level producer, and the requested end-to-end pre-abelian integral model remain unfinished. The earlier recursive 3-power tower does not establish arbitrary prime-to-p cofinality. Source-faithful end-to-end construction remains the objective.

## All 74 queried declarations

- `VasiuICM.WeierstrassCubic.tangentPairLeft`
- `VasiuICM.WeierstrassCubic.tangentPairRight`
- `VasiuICM.WeierstrassCubic.tangentPairLeft_base`
- `VasiuICM.WeierstrassCubic.tangentPairRight_base`
- `VasiuICM.WeierstrassCubic.tangentDenominator`
- `VasiuICM.WeierstrassCubic.tangentNumerator`
- `VasiuICM.WeierstrassCubic.tangentPair_divided_difference`
- `VasiuICM.WeierstrassCubic.tangentPairDiagonal`
- `VasiuICM.WeierstrassCubic.tangentPairDiagonal_left`
- `VasiuICM.WeierstrassCubic.tangentPairDiagonal_right`
- `VasiuICM.WeierstrassCubic.tangentPairDiagonal_base`
- `VasiuICM.WeierstrassCubic.tangentDenominator_diagonal`
- `VasiuICM.WeierstrassCubic.TangentNeighborhoodRing`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodBaseMap`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodLeft`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodRight`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodLeft_base`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodRight_base`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodInverse`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodInverse_mul_denominator`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSlope`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSlope_formula`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSlope_mul_difference`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSumX`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSumY`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSum_equation`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSumRingHom`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSumRingHom_X`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSumRingHom_Y`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSumRingHom_base`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodScheme`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_isOpenImmersion`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_fst`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_snd`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_over`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSum`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSum_through_chart`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSum_over`
- `VasiuICM.WeierstrassCubic.TangentSecantOverlapRing`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapFromSecant`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapFromTangent`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapFromSecant_pair`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapFromTangent_pair`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapBaseMap`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapLeft`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapRight`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapFromSecant_base`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapFromTangent_base`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapFromSecant_left`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapFromTangent_left`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapFromSecant_right`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapFromTangent_right`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlap_slope`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlap_sumX`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlap_sumY`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlap_sumRingHom`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapScheme`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapToSecant`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapToTangent`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapOpenInclusion`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapOpenInclusion_isOpenImmersion`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapToTangent_open`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapToSecant_open`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapToTangent_isOpenImmersion`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapToSecant_isOpenImmersion`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSum_agrees_secantSum`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_fst_assoc`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_snd_assoc`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodOpenInclusion_over_assoc`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSum_over_assoc`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapToTangent_open_assoc`
- `VasiuICM.WeierstrassCubic.tangentSecantOverlapToSecant_open_assoc`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodSum_agrees_secantSum_assoc`

## Preservation

Private checkpoint identity and independent restore verification are recorded in the verification index. The preceding checked Secant checkpoint is commit `3130b936af6761cd1dfd44ea02e9b1ee53991f15`. Earlier frontier text is retained under `docs/archive/`.
