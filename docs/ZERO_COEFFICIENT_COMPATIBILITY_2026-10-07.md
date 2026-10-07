# Existing zero section under coefficient change

Base commit: `c4a8d8ead362027fa39f640ecaa10025000fdef0`.

For arbitrary commutative rings A and B, a curve W over A and a ring map f, the existing zero section now commutes with the actual projective coefficient morphism:

`zeroSection (W.map f) ≫ projectiveCoefficientMap W f = Spec.map (CommRingCat.ofHom f) ≫ zeroSection W`.

The sole new public endpoint is `VasiuICM.WeierstrassCubic.zeroSection_coefficientMap`. No domain, smoothness or discriminant assumption is required.

## Construction

The proof retains the historical section at [0:1:0] exactly. It proves coefficient compatibility of its original Y-chart augmentation using the checked coefficient maps on the base, U and V. The historical chart isomorphism identifies that section with the actual Y-chart inclusion; the proved restriction of the global coefficient morphism then gives the scheme-morphism equality.

The existing zero definition and section-over-base theorem were reused unchanged. No replacement section or supplied compatibility witness was introduced.

## Verification

One new focused module passed on its first attempt. Its sole public axiom closure is exactly `propext`, `Classical.choice`, `Quot.sound`. The [focused index](../verification/zero-coefficient-20261007/INDEX.json) records exact source, input, receipt and usable artifact hashes, and the [axiom log](../verification/zero-coefficient-20261007/axioms.log) preserves the accepted output.

Five historical ZeroSection files were selectively restored and matched to their original accepted receipt and source/configuration inputs. That restoration is not a new proof. The new check qualified thirteen historical and eight accepted current project tuples, plus the unchanged 9,980-module external superset, before and after Lean. Its actual syntactic cone uses twelve historical and eight current producers; the checked superset additionally retains the exact historical ZRegularity tuple. The preceding geometric-fibres private checkpoint was an ordering barrier, not a mathematical premise or import of this proof.

The accepted source, artifacts and anchored predecessor chain passed independent private byte readback and member-by-member restore verification. An initial preservation-only assertion incorrectly equated the checked superset with the actual import cone; its separate correction verifies the exact extra ZRegularity row while retaining all original tuple checks. That failed operational attempt is preserved separately.

The focused proof check had no errors, rejected attempts or resource-guard stops. No whole-project build or CI acceptance is claimed.

## Remaining construction

The actual family now has checked coefficient base change, geometric integrality/connectedness and preservation of the existing zero section. The next construction is an actual secant-open multiplication chart inside E ×_S E. A single secant chart will not supply the global group law: same-x/tangent/infinity neighborhoods, overlap compatibility, gluing and group identities remain to be proved.

Intrinsic [n], torsion/full-basis behavior, the comparison with the existing tripling formula, arbitrary prime-to-p cofinal levels and the all-level producer remain open. The historical pure 3-power tower is not cofinal. The requested pre-abelian integral model remains unfinished, and the end-to-end work continues without a CM detour or Va3-interface weakening.
