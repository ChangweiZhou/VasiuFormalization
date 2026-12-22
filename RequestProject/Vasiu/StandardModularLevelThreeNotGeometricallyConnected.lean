import RequestProject.Vasiu.StandardModularLevelThreeGenericComponent
import RequestProject.Vasiu.StandardModularVa3K0ComponentConnectedness

/-!
# The fine level-three modular base is *not* geometrically connected over `ℚ`

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: *"each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*.
* `Va3_src/Va3_2003.tex`, line 664: `K₀ = W(𝔽)[1/p]`.

This module supplies the *negative* half of the audit of the fixed modular
model-geometry boundary.  Two facts already in the repository sit on either
side of the question:

* the fine level-three base `Spec CoordinateRing` is connected over `ℚ`
  (`StandardModularLevelThreeGenericComponent.connectedSpace_levelThreeScheme`,
  from irreducibility of its coordinate ring); and
* its base change to Va3's comparison base `K₀` genuinely splits
  (`StandardModularVa3ComparisonBase.not_preconnectedSpace_base_K0`).

Consequently:

* `not_geometricallyConnected_levelThreeBase` — the structure morphism
  `Spec CoordinateRing ⟶ Spec ℚ` is *not* geometrically connected;
* `not_geometricallyConnected_of_component` — neither is the composite with the
  inclusion of *any* represented connected component, in particular of the
  canonical component `levelThreeCanonicalComponent` selected at the standard
  Hodge/CM base point.

The consequence for the formalization is precise and load-bearing.  The
convenience constructors
`Va3GenericComponentComparison.ofGeometricallyConnected` and
`Va3GenericComponentComparison.ofGeometricallyConnectedOfIsIso` both require the
selected target component to be geometrically connected *over the target reflex
field*, which at the modular indices is `ℚ`.  The theorems below show that this
hypothesis is unsatisfiable there, so those routes cannot be used to produce the
field `C` of `Va3Lemma623SourceData` at the modular production index: Va3's
clause has to be taken where Va3 states it, namely over `K₀`, where it is
proved in `StandardModularVa3K0ComponentConnectedness`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry

namespace VasiuICM
namespace StandardModularLevelThreeGenericComponent

open StandardModularFineLevelThreeScheme StandardModularVa3ComparisonBase
open scoped TensorProduct

variable {p : ℕ} [hpf : Fact p.Prime]

/-- **The base change of the fine level-three base to Va3's `K₀` is
disconnected as a scheme.**

Informal source: the splitting of the fine level-three base over a field
containing `ζ₃` (Va3 6.2.3, line 4712, and §8.1 of
`Vasiu_integral_models_streamlined.tex`).  This is
`StandardModularVa3ComparisonBase.not_preconnectedSpace_base_K0` transported
along the canonical identification of the fibre product with
`Spec (K₀ ⊗_ℚ CoordinateRing)`. -/
theorem not_connectedSpace_pullback_K0 (hp3 : p ≠ 3) :
    ¬ ConnectedSpace (Limits.pullback (C := Scheme.{0})
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p))))) := by
  intro h
  refine not_preconnectedSpace_base_K0 (p := p) hp3 ?_
  set e := pullbackBaseChangeIso ℚ CoordinateRing (wittFractionField p) with he
  have hsurj : Function.Surjective e.hom.base := by
    intro y
    refine ⟨e.inv.base y, ?_⟩
    simp
  have hcont : Continuous e.hom.base := e.hom.base.hom.continuous
  refine ⟨?_⟩
  have hpre := (isPreconnected_univ
      (α := (Limits.pullback (C := Scheme.{0})
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p))))))).image
      e.hom.base hcont.continuousOn
  rw [Set.image_univ, hsurj.range_eq] at hpre
  exact hpre

/-- **The fine level-three modular base is not geometrically connected over
`ℚ`.**

Informal source: the geometric-connectedness clause of Va3 Lemma 6.2.3 (line
4712) is stated over `K₀`, not over the target reflex field.  At the modular
indices the target reflex field is `ℚ`, and the clause is *false* there: the
witness field is `K₀ = Frac(W(𝔽̄_p))` itself, over which the base splits into
its two cyclotomic components. -/
theorem not_geometricallyConnected_levelThreeBase (hp3 : p ≠ 3) :
    ¬ geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing))) := by
  intro hgeo
  refine not_connectedSpace_pullback_K0 (p := p) hp3 ?_
  exact hgeo (K := wittFractionField p)
    (Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p))))
    (Limits.pullback.fst _ _) (Limits.pullback.snd _ _)
    (IsPullback.of_hasPullback _ _)

/-- **No represented connected component of the fine level-three modular base
is geometrically connected over `ℚ` either.**

Informal source: the same clause of Va3 Lemma 6.2.3.  Since the base is
connected over `ℚ` (its coordinate ring is a domain), every represented
component is the whole base, so geometric connectedness of a component is
equivalent to geometric connectedness of the base — which fails.

This is exactly the obstruction to using
`Va3GenericComponentComparison.ofGeometricallyConnected` at the modular
production index: its hypothesis `hC` is unsatisfiable there. -/
theorem not_geometricallyConnected_of_component (hp3 : p ≠ 3)
    (Z : SchemeConnectedComponent (Spec (CommRingCat.of CoordinateRing))) :
    ¬ geometrically (fun W : Scheme.{0} => ConnectedSpace W)
      (Z.inclusion ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing))) := by
  intro hgeo
  haveI : IsOpenImmersion Z.inclusion := Z.isOpenImmersion
  haveI : IsIso Z.inclusion :=
    isIso_of_isOpenImmersion_of_range_eq_connectedComponent Z.inclusion Z.point
      Z.range_eq_connectedComponent
  refine not_geometricallyConnected_levelThreeBase (p := p) hp3 ?_
  have := MorphismProperty.RespectsIso.precomp
    (P := geometrically (fun W : Scheme.{0} => ConnectedSpace W))
    (inv Z.inclusion) (Z.inclusion ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing)))
    hgeo
  simpa using! this

/-- **The canonical component selected at the standard Hodge/CM base point is
not geometrically connected over `ℚ`.**

Informal source: Va3 Lemma 6.2.3, line 4712.  This is the regression that
pins the audit: Va3's chosen component is constructed canonically here
(`levelThreeCanonicalComponent`), and even so its geometric-connectedness
clause can only be taken at `K₀`. -/
theorem not_geometricallyConnected_canonicalComponent (hp3 : p ≠ 3) :
    ¬ geometrically (fun W : Scheme.{0} => ConnectedSpace W)
      (levelThreeCanonicalComponent.inclusion ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ CoordinateRing))) :=
  not_geometricallyConnected_of_component (p := p) hp3 _

end StandardModularLevelThreeGenericComponent
end VasiuICM
