import RequestProject.Vasiu.StandardModularGenericBaseRational
import RequestProject.Vasiu.StandardModularVa3K0ComponentConnectedness

/-!
# Va3's `K₀` component clause at the fixed modular generic scheme

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: *"each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*.
* `Va3_src/Va3_2003.tex`, line 664: `K₀ = W(𝔽)[1/p]`.
* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up`, component step.

`StandardModularVa3ComparisonBase.geometrically_connectedSpace_component_baseChange_K0`
proves the clause for the base change of the fine level-three base
`Spec CoordinateRing` along `Spec K₀ ⟶ Spec ℚ`.  Va3's own index is different:
the fixed modular generic Shimura variety
(`StandardModularLevelThreeGenericScheme.fixedGenericShimuraVariety`) lives over
the *arithmetic* generic base `Spec Frac(O_(v))`, and the comparison base is
reached by `Spec K₀ ⟶ Spec Frac(O_(v))`.  This module performs the transport,
using that the arithmetic generic base is `Spec ℚ`
(`StandardModularGenericBaseRational`).

Contents.

* `pullbackIsoOfIsoSquare` — a base change is unchanged, over the new base, when
  the two legs of the cospan are replaced by isomorphic ones;
* `range_eq_connectedComponent_comp_iso` — being a topological connected
  component is preserved by composing with an isomorphism of schemes;
* `geometrically_connectedSpace_component_fixedGeneric_K0` — **the source clause
  at the fixed modular generic scheme**: every connected component of the base
  change of the fixed modular generic Shimura variety along
  `Spec K₀ ⟶ Spec Frac(O_(v))` is geometrically connected over `K₀`.

Nothing here selects a component, compares components across the finite Shimura
morphism, or constructs a model.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry Limits

namespace VasiuICM
namespace StandardModularFixedGenericK0Components

open ModularCurveLiteralSemantics StandardModularLevelThreeGenericScheme
open StandardModularVa3ComparisonBase StandardModularGenericBaseRational

/-! ## Two general transport lemmas -/

/-- **A base change only depends on its cospan up to isomorphism.**

If the two legs `f₁ : X₁ ⟶ S₁` and `k₁ : T ⟶ S₁` of a cospan are identified
with `f₂ : X₂ ⟶ S₂` and `k₂ : T ⟶ S₂` by isomorphisms `e : X₁ ≅ X₂` and
`s : S₁ ≅ S₂` fixing `T`, then the two base changes are isomorphic over `T`.
This is the bookkeeping needed to state Va3 6.2.3's `K₀` clause at the
arithmetic generic base rather than at `Spec ℚ`. -/
def pullbackIsoOfIsoSquare {X₁ X₂ S₁ S₂ T : Scheme.{0}} (e : X₁ ≅ X₂) (s : S₁ ≅ S₂)
    {f₁ : X₁ ⟶ S₁} {f₂ : X₂ ⟶ S₂} {k₁ : T ⟶ S₁} {k₂ : T ⟶ S₂}
    (hf : f₁ ≫ s.hom = e.hom ≫ f₂) (hk : k₁ ≫ s.hom = k₂) :
    pullback f₁ k₁ ≅ pullback f₂ k₂ where
  hom :=
    pullback.lift (pullback.fst f₁ k₁ ≫ e.hom) (pullback.snd f₁ k₁) (by
      rw [Category.assoc, ← hf, ← Category.assoc, pullback.condition, Category.assoc, hk])
  inv :=
    pullback.lift (pullback.fst f₂ k₂ ≫ e.inv) (pullback.snd f₂ k₂) (by
      apply (cancel_mono s.hom).mp
      calc ((pullback.fst f₂ k₂ ≫ e.inv) ≫ f₁) ≫ s.hom
          = pullback.fst f₂ k₂ ≫ e.inv ≫ (f₁ ≫ s.hom) := by simp
        _ = pullback.fst f₂ k₂ ≫ f₂ := by
            rw [hf]
            simp
        _ = pullback.snd f₂ k₂ ≫ k₂ := pullback.condition
        _ = (pullback.snd f₂ k₂ ≫ k₁) ≫ s.hom := by rw [Category.assoc, hk])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem pullbackIsoOfIsoSquare_hom_snd {X₁ X₂ S₁ S₂ T : Scheme.{0}} (e : X₁ ≅ X₂) (s : S₁ ≅ S₂)
    {f₁ : X₁ ⟶ S₁} {f₂ : X₂ ⟶ S₂} {k₁ : T ⟶ S₁} {k₂ : T ⟶ S₂}
    (hf : f₁ ≫ s.hom = e.hom ≫ f₂) (hk : k₁ ≫ s.hom = k₂) :
    (pullbackIsoOfIsoSquare e s hf hk).hom ≫ pullback.snd f₂ k₂ = pullback.snd f₁ k₁ := by
  simp [pullbackIsoOfIsoSquare]

/-- **Composing with an isomorphism preserves being a connected component.**

If the range of `incl` is the topological connected component of the image of a
point, the same holds after composing with an isomorphism of schemes. -/
theorem range_eq_connectedComponent_comp_iso {W X Y : Scheme.{0}} (incl : W ⟶ X) (φ : X ≅ Y)
    (pt : W) (h : Set.range incl.base = connectedComponent (incl.base pt)) :
    Set.range (incl ≫ φ.hom).base = connectedComponent ((incl ≫ φ.hom).base pt) := by
  have hcomp : Set.range (incl ≫ φ.hom).base = φ.hom.base '' Set.range incl.base := by
    simp [Set.range_comp]
  have himg : φ.hom.homeomorph '' connectedComponent (incl.base pt)
      = connectedComponent (φ.hom.homeomorph (incl.base pt)) := by
    have := (φ.hom.homeomorph).image_connectedComponentIn (s := Set.univ)
      (x := incl.base pt) (Set.mem_univ _)
    simpa [connectedComponentIn_univ, Set.image_univ, (φ.hom.homeomorph).surjective.range_eq]
      using this
  rw [hcomp, h]
  exact himg

/-! ## The clause at the fixed modular generic scheme -/

variable (p : ℕ) (hp : p.Prime) [Fact p.Prime]

omit [Fact p.Prime] in
/-- The fixed modular generic scheme is the fine level-three base, over `Spec ℚ`,
pushed to Va3's arithmetic generic base along the isomorphism
`Spec ℚ ≅ Spec Frac(O_(v))`. -/
theorem fixedGenericStructureMorphism_eq :
    fixedGenericStructureMorphism p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ
        StandardModularFineLevelThreeScheme.CoordinateRing)) ≫ ratToGenericBase p hp :=
  rfl

/-- `Spec ℚ` *is* Va3's arithmetic generic base at the modular reflex prime:
the canonical structure morphism is an isomorphism, and this is its inverse
viewed as an isomorphism of schemes. -/
def genericBaseRatIso :
    ICMGeometry.genericBase ((basePrime p hp).localRing) ≅ Spec (CommRingCat.of ℚ) :=
  (asIso (ratToGenericBase p hp)).symm

omit [Fact p.Prime] in
@[reassoc (attr := simp)]
theorem ratToGenericBase_comp_genericBaseRatIso_hom :
    ratToGenericBase p hp ≫ (genericBaseRatIso p hp).hom = 𝟙 _ := by
  simp [genericBaseRatIso]

/-- **Va3 6.2.3's `K₀` clause at the fixed modular generic scheme.**

Every connected component of the base change of the fixed modular generic
Shimura variety along Va3's comparison base map
`Spec K₀ ⟶ Spec Frac(O_(v))` is geometrically connected over `K₀`.  The proof
identifies that base change with the base change of `Spec CoordinateRing` along
`Spec K₀ ⟶ Spec ℚ`, for which the statement is
`StandardModularVa3ComparisonBase.geometrically_connectedSpace_component_baseChange_K0`. -/
theorem geometrically_connectedSpace_component_fixedGeneric_K0 (hp3 : p ≠ 3)
    {W : Scheme.{0}}
    (incl : W ⟶ pullback (fixedGenericStructureMorphism p hp)
      (Spec.map (CommRingCat.ofHom (genericBaseToK0 p hp))))
    [IsOpenImmersion incl] (pt : W)
    (hrange : Set.range incl.base = connectedComponent (incl.base pt)) :
    geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (incl ≫ pullback.snd (fixedGenericStructureMorphism p hp)
        (Spec.map (CommRingCat.ofHom (genericBaseToK0 p hp)))) := by
  have hf : fixedGenericStructureMorphism p hp ≫ (genericBaseRatIso p hp).hom =
      (Iso.refl _).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ
        StandardModularFineLevelThreeScheme.CoordinateRing)) := by
    rw [fixedGenericStructureMorphism_eq, Iso.refl_hom, Category.id_comp, Category.assoc,
      ratToGenericBase_comp_genericBaseRatIso_hom, Category.comp_id]
  have hk : Spec.map (CommRingCat.ofHom (genericBaseToK0 p hp)) ≫ (genericBaseRatIso p hp).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p))) := by
    rw [specMap_genericBaseToK0_eq, Category.assoc,
      ratToGenericBase_comp_genericBaseRatIso_hom, Category.comp_id]
  set φ := pullbackIsoOfIsoSquare (Iso.refl _) (genericBaseRatIso p hp) hf hk with hφ
  have hsnd : incl ≫ pullback.snd (fixedGenericStructureMorphism p hp)
        (Spec.map (CommRingCat.ofHom (genericBaseToK0 p hp))) =
      (incl ≫ φ.hom) ≫ pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ
          StandardModularFineLevelThreeScheme.CoordinateRing)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p)))) := by
    rw [Category.assoc, hφ, pullbackIsoOfIsoSquare_hom_snd]
  rw [hsnd]
  exact geometrically_connectedSpace_component_baseChange_K0 hp3 (incl ≫ φ.hom) pt
    (range_eq_connectedComponent_comp_iso incl φ pt hrange)

end StandardModularFixedGenericK0Components
end VasiuICM
