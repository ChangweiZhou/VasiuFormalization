import RequestProject.Conditional.Va3ComponentGeometricConnectedness
import RequestProject.Vasiu.StandardModularLevelThreeSplitComponents

/-!
# Va3 6.2.3's geometric-connectedness clause for a base that splits

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: *"each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*, carried
  in this repository by the field
  `VasiuICM.Va3GenericComponentComparison.coverComponentOverK0_geometricallyConnected`.
* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up` (*Tame going-up criterion*).

`RequestProject/Conditional/Va3ComponentGeometricConnectedness.lean` discharges
that clause from geometric connectedness of the cover *over the generic base*.
That hypothesis is unavailable exactly when the cover splits over `K₀` — which
is what happens for the fine level-three modular base of this repository, whose
scalar extension to a field containing a primitive cube root of unity is a
product of two components.  This module supplies the clause in that situation
instead:

* `VasiuICM.coverComponentOverK0_geometricallyConnected_of_split` — if the
  `K₀`-base change of the cover is isomorphic, over `K₀`, to the spectrum of a
  product of two factors with preconnected spectra which are geometrically
  connected over `K₀`, then *every* connected component of that base change is
  geometrically connected over `K₀`;
* `VasiuICM.geometricallyConnected_component_levelThreeBase` — the resulting
  statement for the actual fine level-three base of this repository.
-/

namespace VasiuICM

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

/-- **Va3 6.2.3's geometric-connectedness clause for a cover that splits over
`K₀`.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of
Va3 Lemma 6.2.3 (line 4712), equivalently the component step in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`).

Unlike `coverComponentOverK0_geometricallyConnected_of_geometricallyConnected`,
this version does not assume that the cover stays connected over `K₀`: it
assumes only that the base change is, over `K₀`, the spectrum of a product of
two factors, each of which has preconnected spectrum and is geometrically
connected over `K₀`.  This is the situation of the fine level-three modular base
of this repository, which genuinely splits into two cyclotomic components. -/
theorem coverComponentOverK0_geometricallyConnected_of_split
    {O : Type} [CommRing O] (Kb : Va3GeometricComparisonBase O)
    {X : Scheme.{0}} (f : X ⟶ ICMGeometry.genericBase O)
    (R S : Type) [CommRing R] [CommRing S] [Algebra Kb.K0 R] [Algebra Kb.K0 S]
    (e : Kb.pullbackAlong f ≅ Spec (CommRingCat.of (R × S)))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Kb.K0 (R × S))) = Kb.structMap f)
    (hRc : PreconnectedSpace (PrimeSpectrum R)) (hSc : PreconnectedSpace (PrimeSpectrum S))
    (hR : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap Kb.K0 R))))
    (hS : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap Kb.K0 S)))) :
    ∀ Z : SchemeConnectedComponent (Kb.pullbackAlong f),
      geometrically (fun W : Scheme.{0} => ConnectedSpace W)
        (Z.inclusion ≫ Kb.structMap f) := by
  intro Z
  have hZ := geometrically_connectedSpace_component_of_prod Kb.K0 R S hRc hSc hR hS
    (Z.transport e.hom).inclusion (Z.transport e.hom).point
    (Z.transport e.hom).range_eq_connectedComponent
  have hincl : (Z.transport e.hom).inclusion = Z.inclusion ≫ e.hom := rfl
  rw [hincl, Category.assoc, he] at hZ
  exact hZ

/-- **Va3's comparison base attached to a field extension of the generic base.**

Informal source: the comparison base `K₀ = W(F)[1/p]` of Va3 Lemma 6.2.3, in the
case — the only one this repository uses — where the structure morphism
`Spec K₀ ⟶ Spec Frac(O)` is the spectrum of an actual ring homomorphism. -/
@[simps]
def comparisonBaseOfAlgebra (O : Type) [CommRing O] (K0 : Type) [Field K0]
    [Algebra (FractionRing O) K0] : Va3GeometricComparisonBase O where
  K0 := K0
  toGenericBase := Spec.map (CommRingCat.ofHom (algebraMap (FractionRing O) K0))

open scoped TensorProduct in
/-- **Va3 6.2.3's geometric-connectedness clause for an affine cover whose base
change to `K₀` splits.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of
Va3 Lemma 6.2.3 (line 4712).

This is the ready-to-use form: the cover is `Spec A` for a `Frac(O)`-algebra `A`,
the comparison base is the spectrum of a field extension `K₀` of `Frac(O)`, and
the only input is a splitting of the base change `K₀ ⊗ A` into two factors with
preconnected spectra which are geometrically connected over `K₀`.  No
connectedness of the cover itself is assumed — the fine level-three modular cover
of this repository genuinely splits. -/
theorem coverComponentOverK0_geometricallyConnected_of_affine_split
    (O : Type) [CommRing O] [IsDomain O] (K0 : Type) [Field K0] [Algebra (FractionRing O) K0]
    (A : Type) [CommRing A] [Algebra (FractionRing O) A]
    (R S : Type) [CommRing R] [CommRing S] [Algebra K0 R] [Algebra K0 S]
    (e : (K0 ⊗[FractionRing O] A) ≃ₐ[K0] R × S)
    (hRc : PreconnectedSpace (PrimeSpectrum R)) (hSc : PreconnectedSpace (PrimeSpectrum S))
    (hR : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K0 R))))
    (hS : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K0 S)))) :
    ∀ Z : SchemeConnectedComponent ((comparisonBaseOfAlgebra O K0).pullbackAlong
        (Spec.map (CommRingCat.ofHom (algebraMap (FractionRing O) A)))),
      geometrically (fun W : Scheme.{0} => ConnectedSpace W)
        (Z.inclusion ≫ (comparisonBaseOfAlgebra O K0).structMap
          (Spec.map (CommRingCat.ofHom (algebraMap (FractionRing O) A)))) :=
  fun Z =>
    geometrically_connectedSpace_component_pullback_of_algEquiv_prod (FractionRing O) A K0 R S
      e hRc hSc hR hS Z.inclusion Z.point Z.range_eq_connectedComponent

/-- **Every connected component of the split fine level-three base is
geometrically connected over the base field, in represented form.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of
Va3 Lemma 6.2.3 (line 4712), for the *actual* fine level-three base of this
repository over a characteristic-zero field `K` containing a primitive cube root
of unity `w` — for instance Va3's comparison base `K₀`, which is proved in
`StandardModularVa3ComparisonBase` to contain such a root.

This is `LevelThreeComponentCurveGeneric.geometrically_connectedSpace_component_baseK`
stated for the represented components `SchemeConnectedComponent` used throughout
this development. -/
theorem geometricallyConnected_component_levelThreeBase {K : Type} [Field K] [CharZero K]
    [Algebra ℚ K] {w : K} (hw : w ^ 2 + w + 1 = 0)
    (Z : SchemeConnectedComponent
      (Spec (CommRingCat.of (LevelThreeComponentCurveGeneric.Base K)))) :
    geometrically (fun W : Scheme.{0} => ConnectedSpace W)
      (Z.inclusion ≫ Spec.map (CommRingCat.ofHom
        (algebraMap K (LevelThreeComponentCurveGeneric.Base K)))) :=
  LevelThreeComponentCurveGeneric.geometrically_connectedSpace_component_baseK hw
    Z.inclusion Z.point Z.range_eq_connectedComponent

end

end VasiuICM
