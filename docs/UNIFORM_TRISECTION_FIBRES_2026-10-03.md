# Actual trisection fibres over the existing tower base

The bounded one-step and two-marking comparisons are checked for every existing
`UniformTrisection.TowerLevel L`. They identify `Spec(L.T)` with the whole fibre
of the constructed projective morphism above the existing P section, and
`Spec(L.T2)` with the product of the whole P and Q lift fibres over `Spec(L.S)`.
The coefficient, scaling, projection and next-level marking maps are retained.
These are underlying scheme comparisons; no ambient group object is assumed.

The development starts from published commit
`c66f0828e340bef91d64cd717d83caac83bae704`. This report accompanies the completed new cohort. Lean 4.28.0 and the existing Mathlib pin remain unchanged.

## Exact endpoints

In namespace `VasiuICM.UniformTrisection.TowerLevel`, with the sole parameter
`L : TowerLevel`, the checked definitions have these signatures:

```lean
def trisectionFibreOverIso :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L.S L.T))) ≅
      Over.mk (pullback.snd L.tau L.markedPSection)
```

```lean
def twoMarkingFibreOverIso :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L.S L.T2))) ≅
      Over.mk (pullback.fst (pullback.snd L.tau L.markedPSection)
        (pullback.snd L.tau L.markedQSection) ≫
          pullback.snd L.tau L.markedPSection)
```

Their sources are
[UniformTrisectionFibreSchemeIso](../RequestProject/Vasiu/UniformTrisectionFibreSchemeIso.lean)
and
[UniformTrisectionProductSchemeIso](../RequestProject/Vasiu/UniformTrisectionProductSchemeIso.lean).
The curve is exactly
`WeierstrassCubic.projectiveScheme (Tripling.curve L.a1 L.a3)` over `L.S`.
`L.tau` is the previously constructed projective tripling-formula morphism on
that curve. The P section uses `XP * λ⁻², YP * λ⁻³`; Q uses the corresponding
existing Q coordinates.

## Actual maps and the recursion consumer

The monic degree-nine presentation uses `N - p * ψ²`. Its Y coordinate is
recovered from the linear Ω equation using the derived unit coefficient.
`fibreToTrisection` sends its distinguished X root to the existing unscaled
lift. Explicit recovered Kummer generators prove this map surjective; the
proved finite free ranks and Orzech's theorem establish injectivity of that
same map.

`projectiveTripling_preimage_zOpen` and
`triplingAffineSourceι_opensRange` identify the entire affine inverse image.
The actual substitution has coordinates `N/ψ², Ω/ψ³`.
`markedFibre_isPushout` proves its ring universal property, and
`markedFibreSchemeIso` pastes the resulting affine pullback with the actual
open-immersion square. This identifies the whole projective fibre, including
its scheme structure.

For the second marking, `coefficientChange` transports the existing level data
along `L.S → L.T`; `qAfterP_toT2` is the identity ring equivalence with the
existing second-step ring. `fibreCoefficient_isPushout` and the canonical
root-preserving presentation equivalence give `twoMarking_isPushout`.
This directly consumes the ring already used by `L.next`.

The projection laws are `trisectionFibreSchemeIso_fst`,
`twoMarkingFibreSchemeIso_P_curve`, and `twoMarkingFibreSchemeIso_Q_curve`.
The two `*_over` laws retain the original coefficient maps. The checked
coordinate laws are:

```lean
L.next.markedPx = algebraMap L.T L.T2 L.liftPx
L.next.markedPy = algebraMap L.T L.T2 L.liftPy
L.qFibreToT2 (fibreRoot L.a1 L.a3 L.markedQx) = L.next.markedQx
L.qFibreToT2 L.qLevel.fibreYCoordinate = L.next.markedQy
```

These are `next_markedPx`, `next_markedPy`, `qFibreToT2_root_next`, and
`qFibreToT2_y_next` in
[UniformTrisectionProductAlgebra](../RequestProject/Vasiu/UniformTrisectionProductAlgebra.lean).

## Hypotheses and verification

No extra discriminant premise or desired isomorphism field is added.
`discriminant_scaling` proves
`λ^12 * (a3^3 * (a1^3 - 27*a3)) = 27 * (α^3 - 1)^3`.
The existing units of λ, 3 and `α^3 - 1` imply the discriminant unit.
The existing P/Q equation, Y-unit and D-unit data supply the remaining
trisection premises. Scaling-inverse compatibility is proved explicitly.

The final focused checks passed on 2026-10-03 UTC:

| Source | Terminal pass | SHA256 |
| --- | --- | --- |
| UniformTrisectionFibreSchemeIso | 21:31:54 | `4d5b7dd550b71cf71c9188452706d5ff56d7d64caa3c866284d11d32579e7aa2` |
| UniformTrisectionProductAlgebra | 22:29:05 | `b9ff7a622986a19ba4cff05d89558b7d447966577cad807560ca4025d7beeba6` |
| UniformTrisectionProductSchemeIso | 22:29:25 | `2f53f2d9b9ac35b5664fb00e2bedce4628c646b8dd6fa8623c23e9dc2761069b` |

The compact evidence is
[verification index](../verification/uniform-trisection-fibres-20261003/INDEX.json):
29 focused passes, 62 current source inputs, and 61 printed closures using
only `propext`, `Classical.choice`, and `Quot.sound`. Seven earlier linter or
deprecation warnings remain; the three final endpoint files have none.
Source, receipt, log and artifact hashes were matched. Failed attempts are
retained separately and are not accepted evidence. The existing isogeny normal
form checks received only the documented proof decomposition; their public
statements and definitions were preserved. No full build or CI run occurred.

## Remaining scope

This does not identify τ intrinsically with multiplication by three, construct
an ambient group or categorical group kernel, prove a full intrinsic basis,
or establish a cofinal tower for general prime-to-p levels. CM reciprocity and
canonical descent remain independent gates; the represented reflex norm does
not by itself provide actual idelic Artin or special-point Galois reciprocity.
EP/healthiness, the required all-level source and comparison maps, and final
Target M output are not closed by this result. Mathematical expansion stops at the checked one-step and two-marking endpoint.
