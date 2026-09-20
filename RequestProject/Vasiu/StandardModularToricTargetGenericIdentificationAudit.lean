import RequestProject.Vasiu.StandardModularFixedBoundaryLevelAudit

/-!
# Auditing the toric-target / Hodge-cover identification made by the fixed boundary

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(3): the *toric-part replacement*, in which the
  target Shimura pair `(G₂,X₂)` is enlarged by a torus factor and Va3's finite
  map `(G₂,X₂,H₂,v) → (G₁,X₁,H₁,v)` is the resulting projection.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the component comparison consuming that
  finite map.
* `Vasiu_integral_models_streamlined.tex`, §8.1.

## The question

`StandardModularFixedBoundaryLevelAudit` shows that the fixed modular boundary
`StandardModularFixedModelBoundary.modularModelGeometryBoundary` is blind to the
represented group, the finite adelic level and the Shimura datum, so that the
three generic objects consumed by modular `M1` — the Hodge cover on `GL₂`, the
adjoint/base object on `PGL₂`, and the toric target on `GL₂ × Gₘ` — are
*literally the same* fine level-three modular scheme, and that the group
morphisms relating them are not injective on rational points.

Non-injectivity of a group morphism is, however, **not** a proof that the two
generic Shimura varieties differ: the whole point of Va3's toric-part
replacement is that the enlarged target has the *same* Shimura variety.  This
module isolates, at the exact production level, the arithmetic content that
decides the toric pair, so that the audit distinguishes the two identifications
instead of lumping them together.

## What is proved here

* `toricTarget_torusComponent_h_eq_trivialTorusH` — the `Gₘ`-component of the
  Deligne homomorphism of the target datum is the *trivial* homomorphism.  Hence
  the Hodge domain of `(G₂,X₂)` is that of `(G₁,X₁)`, and the toric factor
  contributes to `Sh_{H₂}(G₂,X₂)` only through its class set
  `ℚ^× \ 𝔸_f^× / H₂^{tor}`.
* `toricTargetLevel_eq_inf` and `toricTargetLevel_torusComponent` — the finite
  adelic level actually used by the production is the product level: the
  preimage of the `GL₂`-level `H_p K^p(3)` intersected with the preimage of the
  assembled principal level-three subgroup of the ideles.
* `toCover_pointsMap_surjective_on_levels` — the projection carries the toric
  level *onto* the `GL₂` level, so the toric factor does not shrink the level
  either.
* `units_zmod_three_eq_one_or_neg_one` and
  `zmod_three_unit_eq_globalUnit` — the level-three unit group `(ℤ/3)ˣ` is
  exhausted by the images of the *global* units `±1` of `ℚ`.  This is exactly
  the computation that makes the toric class set
  `ℚ^× \ 𝔸_f^× / H₂^{tor}` trivial, `ℚ` having class number one.

## What follows, and what does not

Classically, the four facts above say that the projection
`Sh_{H₂}(GL₂ × Gₘ, X × {pt}) → Sh_{H₁}(GL₂, X)` is an *isomorphism* of
canonical models over the common reflex field `ℚ`: the fibres of the induced
map on complex points are the toric class set, which is trivial.  Interpreting
the two indices by the same scheme is therefore a legitimate implementation of
canonically isomorphic objects, not the collapse of two genuinely different
Shimura varieties.

This module does **not** prove that scheme-level isomorphism: the repository has
no canonical-model functor, and the double-coset computation
`𝔸_f^× = ℚ^× · Ẑ^×` (class number one for `ℚ`) is not formalized here.  What is
proved is the level-three and Hodge-theoretic input to it, at the exact
production index.

The situation at the *adjoint* index is left undetermined.  The morphism
relating the Hodge cover to the adjoint object is the central quotient
`GL₂ ⟶ PGL₂`, whose restriction to the derived group has the nontrivial central
kernel `μ₂` (`ModularCurveToricTarget.mem_kernel_points_iff_mu2`).  The
non-injectivity recorded in `StandardModularFixedBoundaryLevelAudit` does not by
itself make the identification there defective — that is precisely the inference
this module refutes at the toric pair — but no analogue of the computation above
is carried out for it either: doing so would need the adjoint level `H^{ad}`,
the `π₀`/positivity bookkeeping of `GL₂(ℚ)⁺` against `PGL₂(ℚ)⁺`, and the
canonical models themselves.  That the fixed boundary attaches the same scheme
at the adjoint index therefore remains a stipulation, neither justified nor
refuted here.  Va3 Lemma 6.2.3's component comparison does not consume the
adjoint index, so the construction of its field `C` in
`StandardModularVa3ExactComponentComparison` is unaffected.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularToricTargetGenericIdentificationAudit

open ModularCurveLiteralSemantics

/-! ## The toric factor of the target Shimura datum -/

/-- **The `Gₘ`-component of the target datum's Deligne homomorphism is
trivial.**

Informal source: Va3 §3.2.7(3); in this repository the target Hodge morphism is
`ModularCurveToricTarget.h = (h_{GL₂}, trivial)`.  Consequently the Hodge domain
`X₂` of the toric target is the modular Hodge domain `X₁`, and the toric factor
can only contribute connected components, never moduli. -/
theorem toricTarget_torusComponent_h_eq_trivialTorusH :
    AffineGroupHopf.Hom.comp
        (AffineGroupHopf.directProductSnd ModularCurveShimura.realBaseChange
          (AffineGroupHopf.multiplicativeGroup ℝ)) ModularCurveToricTarget.h =
      ModularCurveToricTarget.trivialTorusH :=
  AffineGroupHopf.snd_comp_pair _ _ _ _

/-! ## The exact production level of the toric target -/

variable (p : ℕ) (hp : p.Prime) (c : ModularPrincipalLevelIndex p)

/-- **The toric-target production level is the product level.**

It is the intersection of the preimage of the `GL₂` level `H_p K^p(3)` under the
projection with the preimage, under the torus projection, of the assembled
principal level-three subgroup of the ideles. -/
theorem toricTargetLevel_eq_inf :
    (toricTargetPrimeToPFiniteAdelicLevel p hp c).subgroup =
      Subgroup.comap
          (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
            ModularCurveToricTarget.toCover)
          (standardModularCoverPrimeToPFiniteAdelicLevel p hp c).subgroup ⊓
        Subgroup.comap
          (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
            ModularCurveToricTarget.toTorus)
          (multiplicativePrimeToPAssembledPrincipalSubgroup p hp c.1) :=
  rfl

/-- **The toric component of the production level** is the assembled principal
level-`c` subgroup of the finite ideles: integral at every place, and congruent
to `1` modulo `c` away from `p`. -/
theorem toricTargetLevel_torusComponent :
    multiplicativePrimeToPAssembledPrincipalSubgroup p hp c.1 =
      multiplicativeFiniteAdeleIntegralSubgroup ⊓
        Subgroup.comap (multiplicativeFiniteAdeleAwayRestrictionPointHom p hp)
          (multiplicativeAwayFromPPrincipalSubgroup p hp c.1) :=
  rfl

/-- **The projection carries the toric production level onto the `GL₂`
production level.**

Together with `toricTargetPrimeToPFiniteAdelicLevel_mapsTo_cover` this says the
toric level *is* the `GL₂` level times its toric component: the extra factor
neither shrinks nor enlarges the level in the `GL₂` direction. -/
theorem toCover_pointsMap_surjective_on_levels
    (x : ModularCurveShimura.rationalGroup.Points RationalFiniteAdeleRing)
    (hx : x ∈ (standardModularCoverPrimeToPFiniteAdelicLevel p hp c).subgroup) :
    ∃ y ∈ (toricTargetPrimeToPFiniteAdelicLevel p hp c).subgroup,
      AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
        ModularCurveToricTarget.toCover y = x := by
  set e := AffineGroupHopf.pointsDirectProductEquiv
    (G := ModularCurveShimura.rationalGroup)
    (H := AffineGroupHopf.multiplicativeGroup ℚ) (A := RationalFiniteAdeleRing) with he
  set y : ModularCurveToricTarget.group.Points RationalFiniteAdeleRing :=
    e.symm (x, 1) with hy
  have hcover : AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
      ModularCurveToricTarget.toCover y = x := by
    show (e y).1 = x
    rw [hy, he]
    simp
  have htorus : AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
      ModularCurveToricTarget.toTorus y = 1 := by
    show (e y).2 = 1
    rw [hy, he]
    simp
  refine ⟨y, ?_, hcover⟩
  rw [toricTargetLevel_eq_inf]
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [Subgroup.mem_comap, hcover]
    exact hx
  · rw [Subgroup.mem_comap, htorus]
    exact one_mem _

/-! ## The level-three unit group is generated by the global units -/

/-- **Every unit modulo three is `±1`.**

Informal source: the toric class set `ℚ^× \ 𝔸_f^× / H₂^{tor}` occurring in
Va3 §3.2.7(3) at the production level.  Modulo the class-number-one
decomposition `𝔸_f^× = ℚ^×_{>0} · Ẑ^×` this class set is
`Ẑ^× / ({±1}·(1 + 3Ẑ)) = (ℤ/3)ˣ / {±1}`, and the present computation shows that
quotient is trivial: the level-three unit group is already exhausted by the
images of the global units `±1` of `ℚ`. -/
theorem units_zmod_three_eq_one_or_neg_one (u : (ZMod 3)ˣ) : u = 1 ∨ u = -1 := by
  revert u
  decide

/-- The same statement on residues: a nonzero residue class mod `3` is the
reduction of the global unit `1` or of the global unit `-1` of `ℚ`. -/
theorem zmod_three_ne_zero_eq_globalUnit (a : ZMod 3) (ha : a ≠ 0) :
    a = ((1 : ℤ) : ZMod 3) ∨ a = ((-1 : ℤ) : ZMod 3) := by
  revert a
  decide

end StandardModularToricTargetGenericIdentificationAudit
end VasiuICM
