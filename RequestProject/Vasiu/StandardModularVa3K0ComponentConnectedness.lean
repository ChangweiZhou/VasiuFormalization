import RequestProject.Conditional.Va3SplitComponentGeometricConnectedness
import RequestProject.Vasiu.StandardModularVa3GeometricBase

/-!
# Va3 6.2.3's geometric-connectedness clause at Va3's actual comparison base `K₀`

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: *"each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*.
* `Va3_src/Va3_2003.tex`, line 664: `K₀ = W(𝔽)[1/p]`, the fraction field of the
  Witt ring of an algebraically closed field of characteristic `p`.
* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up` (*Tame going-up criterion*), component step.

`RequestProject/Vasiu/StandardModularLevelThreeSplitComponents.lean` proves the
clause for the actual fine level-three base of this repository over *an
arbitrary* characteristic-zero field `K` containing a primitive cube root of
unity, and `RequestProject/Conditional/Va3SplitComponentGeometricConnectedness.lean`
states it for the represented components.  What was still missing is the
specialization to the field Va3 actually uses, namely `K₀ = Frac(W(𝔽̄_p))`:
that field is constructed in `StandardModularVa3ComparisonBase`, and is proved
there to contain a primitive cube root of unity for every `p ≠ 3`.  This module
performs that specialization, so the component clause of Va3 Lemma 6.2.3 is now
available at Va3's own comparison base rather than at an abstract field.

Main results.

* `VasiuICM.StandardModularVa3ComparisonBase.geometrically_connectedSpace_component_K0`
  — every connected component of `Spec (K₀ ⊗_ℚ CoordinateRing)` is geometrically
  connected over `K₀`;
* `VasiuICM.StandardModularVa3ComparisonBase.geometricallyConnected_component_levelThreeBase_K0`
  — the same statement for the represented components
  (`SchemeConnectedComponent`) used throughout this development;
* `VasiuICM.StandardModularVa3ComparisonBase.geometrically_connectedSpace_component_baseChange_K0`
  — the pullback form, for the base change of `Spec CoordinateRing` along
  `Spec K₀ ⟶ Spec ℚ`;
* `VasiuICM.StandardModularVa3ComparisonBase.not_preconnectedSpace_base_K0` — the
  base itself is genuinely disconnected over `K₀`, so the clause really does have
  to be proved componentwise.

No comparison of components across the finite Shimura morphism is asserted here.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry

namespace VasiuICM.StandardModularVa3ComparisonBase

variable {p : ℕ} [hpf : Fact p.Prime]

/-- Va3's primitive cube root of unity inside `K₀ = Frac(W(𝔽̄_p))`, for `p ≠ 3`
(`exists_primitive_cube_root`). -/
def cubeRootK0 (hp3 : p ≠ 3) : wittFractionField p :=
  (exists_primitive_cube_root (p := p) hp3).choose

theorem cubeRootK0_relation (hp3 : p ≠ 3) :
    cubeRootK0 (p := p) hp3 ^ 2 + cubeRootK0 (p := p) hp3 + 1 = 0 :=
  (exists_primitive_cube_root (p := p) hp3).choose_spec.2.2

theorem cubeRootK0_ne_one (hp3 : p ≠ 3) : cubeRootK0 (p := p) hp3 ≠ 1 :=
  (exists_primitive_cube_root (p := p) hp3).choose_spec.1

/-- **Every connected component of the fine level-three base, extended to Va3's
comparison base `K₀`, is geometrically connected over `K₀`.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of Va3
Lemma 6.2.3 (line 4712), for the actual fine level-three base of this repository
and Va3's own comparison base `K₀ = W(𝔽)[1/p]` (line 664).

This is `LevelThreeComponentCurveGeneric.geometrically_connectedSpace_component_baseK`
specialized to `K = K₀`, which is legitimate because `K₀` has characteristic zero
and contains a primitive cube root of unity for `p ≠ 3`. -/
theorem geometrically_connectedSpace_component_K0 (hp3 : p ≠ 3)
    {W : Scheme.{0}}
    (incl : W ⟶ Spec (CommRingCat.of
      (LevelThreeComponentCurveGeneric.Base (wittFractionField p))))
    [IsOpenImmersion incl] (pt : W)
    (hrange : Set.range incl.base = connectedComponent (incl.base pt)) :
    geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (incl ≫ Spec.map (CommRingCat.ofHom (algebraMap (wittFractionField p)
        (LevelThreeComponentCurveGeneric.Base (wittFractionField p))))) :=
  LevelThreeComponentCurveGeneric.geometrically_connectedSpace_component_baseK
    (cubeRootK0_relation (p := p) hp3) incl pt hrange

/-- **The represented form of the previous theorem**: every
`SchemeConnectedComponent` of the fine level-three base extended to Va3's
comparison base `K₀` is geometrically connected over `K₀`.

Informal source: Va3 Lemma 6.2.3, line 4712. -/
theorem geometricallyConnected_component_levelThreeBase_K0 (hp3 : p ≠ 3)
    (Z : SchemeConnectedComponent (Spec (CommRingCat.of
      (LevelThreeComponentCurveGeneric.Base (wittFractionField p))))) :
    geometrically (fun W : Scheme.{0} => ConnectedSpace W)
      (Z.inclusion ≫ Spec.map (CommRingCat.ofHom (algebraMap (wittFractionField p)
        (LevelThreeComponentCurveGeneric.Base (wittFractionField p))))) :=
  geometricallyConnected_component_levelThreeBase (K := wittFractionField p)
    (cubeRootK0_relation (p := p) hp3) Z

/-- **The pullback form at Va3's comparison base**: every connected component of
the base change of the fine level-three base `Spec CoordinateRing` along
`Spec K₀ ⟶ Spec ℚ` is geometrically connected over `K₀`.

Informal source: Va3 Lemma 6.2.3, line 4712. -/
theorem geometrically_connectedSpace_component_baseChange_K0 (hp3 : p ≠ 3)
    {W : Scheme.{0}}
    (incl : W ⟶ Limits.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ
        StandardModularFineLevelThreeScheme.CoordinateRing)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p)))))
    [IsOpenImmersion incl] (pt : W)
    (hrange : Set.range incl.base = connectedComponent (incl.base pt)) :
    geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (incl ≫ Limits.pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ
          StandardModularFineLevelThreeScheme.CoordinateRing)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p))))) :=
  LevelThreeComponentCurveGeneric.geometrically_connectedSpace_component_baseChange
    (cubeRootK0_relation (p := p) hp3) incl pt hrange

/-- **The fine level-three base genuinely splits over Va3's comparison base
`K₀`.**

Informal source: the same clause of Va3 Lemma 6.2.3 (line 4712) — this is the
reason the clause has to be established componentwise at the modular indices:
`Spec (K₀ ⊗_ℚ CoordinateRing)` is *not* connected, it is the disjoint union of
its two cyclotomic components. -/
theorem not_preconnectedSpace_base_K0 (hp3 : p ≠ 3) :
    ¬ PreconnectedSpace (PrimeSpectrum
      (LevelThreeComponentCurveGeneric.Base (wittFractionField p))) :=
  LevelThreeComponentCurveGeneric.not_preconnectedSpace_base
    (cubeRootK0_relation (p := p) hp3)

end VasiuICM.StandardModularVa3ComparisonBase
