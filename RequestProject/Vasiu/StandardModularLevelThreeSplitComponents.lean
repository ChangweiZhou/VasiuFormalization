import RequestProject.Vasiu.StandardModularComponentGeometricConnectedness
import RequestProject.Verified.ProductSchemeConnectedComponents

/-!
# Every connected component of the split fine level-three base is geometrically connected

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: *"each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*, carried
  in this repository by the field
  `VasiuICM.Va3GenericComponentComparison.coverComponentOverK0_geometricallyConnected`.
* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up` (*Tame going-up criterion*): the same clause, in the form
  "a connected component of the relevant fibre stays connected after every
  extension of the base field".

`RequestProject/Vasiu/StandardModularComponentGeometricConnectedness.lean`
proves geometric connectedness of *each of the two named* cyclotomic components
of the fine level-three base.  The source clause is stronger: it quantifies over
*all* connected components of the base after it has split.  This module proves
that stronger statement for the actual fine level-three base of this repository,
over any characteristic-zero field `K` containing a primitive cube root of unity
`w` (for instance Va3's comparison base `K₀`, which is proved in
`StandardModularVa3ComparisonBase` to contain such a root):

* the scalar extension `Base K = K ⊗_ℚ CoordinateRing` is the product of the two
  components `Comp w` and `Comp (-w-1)` (`splitting`), because the two linear
  factors of `X² + X + 1` are coprime and their product vanishes;
* both factors are localizations of `K[X]` away from a nonzero polynomial, hence
  domains with connected spectra and geometrically connected over `K`;
* therefore every connected component of `Spec (Base K)` — that is, every open
  immersion into it whose range is a connected component — is geometrically
  connected over `K` (`geometrically_connectedSpace_component_baseK`).

Nothing in this module assumes geometric connectedness of the *whole* base; on
the contrary, the base genuinely splits, which is why the source clause has to
be proved componentwise.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace VasiuICM.LevelThreeComponentCurveGeneric

open StandardModularFineLevelThreeScheme

variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K]

/-- The second primitive cube root attached to `w`, i.e. its Galois conjugate
`-w - 1`.  For `K = ℂ` and `w = root` this is `secondRoot`. -/
def otherRoot (w : K) : K := -w - 1

omit [CharZero K] [Algebra ℚ K] in
/-- **The conjugate root is again a primitive cube root of unity.**

Informal source: the two cyclotomic components of the fine level-three base
(§8.1 of `Vasiu_integral_models_streamlined.tex`). -/
theorem otherRoot_relation {w : K} (hw : w ^ 2 + w + 1 = 0) :
    otherRoot w ^ 2 + otherRoot w + 1 = 0 := by
  unfold otherRoot
  linear_combination hw

omit [CharZero K] in
/-- **The universal cube root of the scalar-extended coordinate ring satisfies
the cyclotomic relation.**

Informal source: the relation `ζ² + ζ + 1 = 0` of the fine level-three
coordinate ring, scalar-extended to `K` (§8.1 of
`Vasiu_integral_models_streamlined.tex`). -/
theorem universalRootBase_relation :
    universalRootBase K ^ 2 + universalRootBase K + 1 = 0 := by
  have h := congrArg
    (Algebra.TensorProduct.includeRight : CoordinateRing →ₐ[ℚ] Base K) zeta_cyclotomic
  simpa only [map_pow, map_add, map_one, map_zero] using! h

omit [CharZero K] in
/-- **The two linear factors of the cyclotomic polynomial multiply to zero in the
scalar-extended coordinate ring.**

Informal source: the cyclotomic splitting of the fine level-three base into its
two components (§8.1 of `Vasiu_integral_models_streamlined.tex`; Va3 6.2.3). -/
theorem factor_mul_factor_otherRoot {w : K} (hw : w ^ 2 + w + 1 = 0) :
    factor w * factor (otherRoot w) = 0 := by
  have hU := universalRootBase_relation (K := K)
  have ha := congrArg (algebraMap K (Base K)) hw
  simp only [map_add, map_pow, map_one, map_zero] at ha
  unfold factor otherRoot
  rw [map_sub, map_neg, map_one]
  linear_combination hU - ha

omit [Algebra ℚ K] in
/-- **The two primitive cube roots differ by a unit.**

Informal source: the distinctness of the two roots of `X² + X + 1`, which makes
the two components of §8.1 disjoint. -/
theorem two_mul_add_one_ne_zero {w : K} (hw : w ^ 2 + w + 1 = 0) : 2 * w + 1 ≠ 0 := by
  intro h
  have h3 : (3 : K) = 0 := by linear_combination 4 * hw - (2 * w + 1) * h
  norm_num at h3

/-- **The two linear factors are coprime.**

Informal source: the comaximality of the two cyclotomic factors, i.e. the fact
that the two components of §8.1 of `Vasiu_integral_models_streamlined.tex` are
disjoint. -/
theorem isCoprime_factor_otherRoot {w : K} (hw : w ^ 2 + w + 1 = 0) :
    IsCoprime (factor w) (factor (otherRoot w)) := by
  have hne := two_mul_add_one_ne_zero hw
  refine ⟨-(algebraMap K (Base K) (2 * w + 1)⁻¹), algebraMap K (Base K) (2 * w + 1)⁻¹, ?_⟩
  have hu : algebraMap K (Base K) ((2 * w + 1)⁻¹) * algebraMap K (Base K) (2 * w + 1) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hne, map_one]
  have hexp : algebraMap K (Base K) (2 * w + 1)
      = 2 * algebraMap K (Base K) w + 1 := by
    rw [map_add, map_mul, map_one, map_ofNat]
  calc -(algebraMap K (Base K) (2 * w + 1)⁻¹) * factor w
        + algebraMap K (Base K) (2 * w + 1)⁻¹ * factor (otherRoot w)
      = algebraMap K (Base K) ((2 * w + 1)⁻¹) * algebraMap K (Base K) (2 * w + 1) := by
        unfold factor otherRoot
        rw [map_sub, map_neg, map_one, hexp]
        ring
    _ = 1 := hu

/-- **The two component ideals are coprime.**

Informal source: same as `isCoprime_factor_otherRoot`. -/
theorem isCoprime_componentIdeal {w : K} (hw : w ^ 2 + w + 1 = 0) :
    IsCoprime (componentIdeal w) (componentIdeal (otherRoot w)) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mpr (isCoprime_factor_otherRoot hw)

/-- **The two component ideals meet in zero.**

Informal source: the exactness of the splitting of the fine level-three base
into its two cyclotomic components (§8.1 of
`Vasiu_integral_models_streamlined.tex`). -/
theorem componentIdeal_inf_eq_bot {w : K} (hw : w ^ 2 + w + 1 = 0) :
    componentIdeal w ⊓ componentIdeal (otherRoot w) = ⊥ := by
  rw [← Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp (isCoprime_componentIdeal hw))]
  rw [componentIdeal, componentIdeal, Ideal.span_singleton_mul_span_singleton,
    factor_mul_factor_otherRoot hw, Ideal.span_singleton_zero]

/-- **The scalar-extended fine level-three coordinate ring is the product of its
two cyclotomic components.**

Informal source: the splitting of the fine level-three base into two components
over a field containing a primitive cube root of unity (§8.1 of
`Vasiu_integral_models_streamlined.tex`; Va3 6.2.3).  Over `ℂ` this is the
decomposition `coordinateRingSplit` of
`RequestProject/Vasiu/StandardModularFineLevelThreeComponentSplit.lean`; here it
is obtained over an arbitrary characteristic-zero base field containing `w`, and
as an isomorphism of `K`-algebras. -/
def splitting {w : K} (hw : w ^ 2 + w + 1 = 0) :
    Base K ≃ₐ[K] Comp w × Comp (otherRoot w) :=
  VasiuICM.algEquivProdQuotient K (Base K) (componentIdeal w) (componentIdeal (otherRoot w))
    (isCoprime_componentIdeal hw) (componentIdeal_inf_eq_bot hw)

/-- **The spectrum of a component is preconnected.**

Informal source: each cyclotomic component of §8.1 of
`Vasiu_integral_models_streamlined.tex` is irreducible, being the spectrum of a
domain (an affine-line localization). -/
theorem preconnectedSpace_component {w : K} (hw : w ^ 2 + w + 1 = 0) :
    PreconnectedSpace (PrimeSpectrum (Comp w)) := by
  haveI := component_isDomain hw
  infer_instance

/-- **The scalar-extended fine level-three base is disconnected.**

Informal source: the fine level-three base of §8.1 of
`Vasiu_integral_models_streamlined.tex` genuinely splits into two components
over a field containing a primitive cube root of unity.  This records that the
componentwise geometric-connectedness statement below is not a disguised
statement about the whole base, which is *not* connected. -/
theorem not_preconnectedSpace_base {w : K} (hw : w ^ 2 + w + 1 = 0) :
    ¬ PreconnectedSpace (PrimeSpectrum (Base K)) := by
  haveI := component_isDomain hw
  haveI := component_isDomain (otherRoot_relation hw)
  exact VasiuICM.not_preconnectedSpace_primeSpectrum_of_algEquiv_prod K (Base K)
    (Comp w) (Comp (otherRoot w)) (splitting hw)

/-- **Every connected component of the split fine level-three base is
geometrically connected over the base field.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of
Va3 Lemma 6.2.3 (line 4712), equivalently the component step in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`), proved
here for the *actual* fine level-three base of this repository over any
characteristic-zero field `K` containing a primitive cube root of unity `w`.

Formally: if `incl : W ⟶ Spec (K ⊗_ℚ CoordinateRing)` is an open immersion whose
range is the connected component of the image of a point of `W`, then the
structure morphism `W ⟶ Spec K` is geometrically connected.  Note that the base
itself is *not* connected — it is the product of its two cyclotomic components —
so the statement really does have to be proved componentwise. -/
theorem geometrically_connectedSpace_component_baseK {w : K} (hw : w ^ 2 + w + 1 = 0)
    {W : Scheme.{0}} (incl : W ⟶ Spec (CommRingCat.of (Base K))) [IsOpenImmersion incl]
    (pt : W) (hrange : Set.range incl.base = connectedComponent (incl.base pt)) :
    geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (incl ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Base K)))) :=
  VasiuICM.geometrically_connectedSpace_component_of_algEquiv_prod K (Base K)
    (Comp w) (Comp (otherRoot w)) (splitting hw)
    (preconnectedSpace_component hw) (preconnectedSpace_component (otherRoot_relation hw))
    (component_geometricallyConnected hw)
    (component_geometricallyConnected (otherRoot_relation hw))
    incl pt hrange

/-- **Every connected component of the base change of the fine level-three
modular base to `K` is geometrically connected over `K`.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of
Va3 Lemma 6.2.3 (line 4712), equivalently the component step in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`), stated
for the *actual* fine level-three base `Spec CoordinateRing` of this repository
and its base change along `Spec K ⟶ Spec ℚ`, where `K` is any
characteristic-zero field containing a primitive cube root of unity `w` — for
instance Va3's comparison base `K₀`.

This is the pullback form of `geometrically_connectedSpace_component_baseK`: the
base change is identified with `Spec (K ⊗_ℚ CoordinateRing)` and the latter is
the product of the two cyclotomic components. -/
theorem geometrically_connectedSpace_component_baseChange {w : K} (hw : w ^ 2 + w + 1 = 0)
    {W : Scheme.{0}}
    (incl : W ⟶ Limits.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ K))))
    [IsOpenImmersion incl]
    (pt : W) (hrange : Set.range incl.base = connectedComponent (incl.base pt)) :
    geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (incl ≫ Limits.pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ K)))) :=
  VasiuICM.geometrically_connectedSpace_component_pullback_of_algEquiv_prod ℚ CoordinateRing K
    (Comp w) (Comp (otherRoot w)) (splitting hw)
    (preconnectedSpace_component hw) (preconnectedSpace_component (otherRoot_relation hw))
    (component_geometricallyConnected hw)
    (component_geometricallyConnected (otherRoot_relation hw))
    incl pt hrange

end VasiuICM.LevelThreeComponentCurveGeneric

end
