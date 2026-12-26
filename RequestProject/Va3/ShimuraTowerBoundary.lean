import RequestProject.Conditional.CorrectedPreabelianTransferBase

/-!
# The Shimura tower boundary: level changes and complex uniformization ([De2, 5.4])

`ModelGeometryBoundary` records the generic Shimura varieties `Sh_H(G,X)` and the
morphisms induced by finite maps of quadruples, but no maps between levels of one
group and no complex uniformization tied to them.  The step "Deligne 1.15" of Va3
3.2.14 needs both.  This file adds them as **stated inputs**, in a new structure
extending `ModelGeometryBoundary` (which is left unchanged):

* `hodgeDomain`, `hodgeDomainMap`: the represented `X` with its `G(ℚ)`-action, and the
  equivariant map of domains induced by a map of Shimura pairs;
* `levelChange`: the degeneracy morphisms `Sh_H(G,X) → Sh_{H'}(G,X)` for `H ⊆ H'`;
* `basePoint`: the complex point `Spec ℂ → Spec Frac(O_(v))` given by `E ⊂ ℂ`, with
  compatibility along `E(G₂,X₂) ⊆ E(G₁,X₁)`;
* `uniformization`: `G(ℚ)\(X × G(𝔸_f)/H) ≃ Sh_H(G,X)(ℂ)` over that point;
* compatibility of the uniformization with `levelChange` and with
  `finiteMapFunctoriality`.

These are the canonical-model facts of [De2, Cor. 5.4] and [De2, 2.1–2.5]; they are
inputs here, not proved.
-/

noncomputable section

namespace VasiuICM

universe v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The map of adelic double quotients induced by a group morphism `φ`, an equivariant
map of domains and a compatibility of levels. -/
def adelicDoubleQuotientMapOfHom
    {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} (D₁ : RationalHodgeDomain G₁)
    (D₂ : RationalHodgeDomain G₂) (φ : AffineGroupHopf.Hom G₁ G₂)
    (ψ : D₁.carrier → D₂.carrier)
    (hψ : ∀ (q : G₁.Points ℚ) (x : D₁.carrier),
      ψ (q • x) = AffineGroupHopf.Hom.pointsMap φ q • ψ x)
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂} (hH : H₁.MapsTo H₂ φ) :
    AdelicDoubleQuotient G₁ D₁ H₁ → AdelicDoubleQuotient G₂ D₂ H₂ :=
  Quotient.map (fun a ↦ (ψ a.1, AffineGroupHopf.Hom.pointsMap φ a.2)) (by
    rintro a b ⟨q, h, hD, hA⟩
    refine ⟨AffineGroupHopf.Hom.pointsMap φ q,
      ⟨AffineGroupHopf.Hom.pointsMap φ h.1, hH ⟨h.1, h.2, rfl⟩⟩, ?_, ?_⟩
    · change ψ b.1 = _
      rw [hD, hψ]
    · change AffineGroupHopf.Hom.pointsMap φ b.2 = _
      rw [hA, map_mul, map_mul]
      rfl)

/-- **The Shimura tower boundary.**  Every field is an input taken from [De2, 5.4] and
[De2, 2.1–2.5] (canonical models: complex uniformization, functoriality in the level
and in the group). -/
structure ShimuraTowerBoundary (S : ShimuraDatumBoundary.{v}) extends
    ModelGeometryBoundary S where
  hodgeDomain : (G : AffineGroupHopf.{0, v} ℚ) → S.Datum → RationalHodgeDomain G
  hodgeDomainMap : ∀ {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} {X₁ X₂ : S.Datum},
    ShimuraPairMap S G₁ G₂ X₁ X₂ → (hodgeDomain G₁ X₁).carrier → (hodgeDomain G₂ X₂).carrier
  hodgeDomainMap_equivariant : ∀ {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} {X₁ X₂ : S.Datum}
    (f : ShimuraPairMap S G₁ G₂ X₁ X₂) (q : G₁.Points ℚ) (x : (hodgeDomain G₁ X₁).carrier),
    hodgeDomainMap f (q • x) = AffineGroupHopf.Hom.pointsMap f.hom q • hodgeDomainMap f x
  /-- The degeneracy morphism `Sh_H(G,X) → Sh_{H'}(G,X)` for `H ⊆ H'`. -/
  levelChange : ∀ (G : AffineGroupHopf.{0, v} ℚ) (X : S.Datum)
    (w : ReflexPrimeDatum (S.reflexField X)) {H H' : FiniteAdelicLevel G},
    H.subgroup ≤ H'.subgroup →
      ((toModelGeometryBoundary.genericShimuraVariety G H X _ w).carrier ⟶
        (toModelGeometryBoundary.genericShimuraVariety G H' X _ w).carrier)
  levelChange_over : ∀ (G : AffineGroupHopf.{0, v} ℚ) (X : S.Datum)
    (w : ReflexPrimeDatum (S.reflexField X)) {H H' : FiniteAdelicLevel G}
    (hH : H.subgroup ≤ H'.subgroup),
    levelChange G X w hH ≫
        (toModelGeometryBoundary.genericShimuraVariety G H' X _ w).structureMorphism =
      (toModelGeometryBoundary.genericShimuraVariety G H X _ w).structureMorphism
  /-- The complex point of `Spec Frac(O_(v))` given by the embedding `E ⊂ ℂ`. -/
  basePoint : ∀ {E : ReflexNumberField} (w : ReflexPrimeDatum E),
    Spec (CommRingCat.of ℂ) ⟶ ICMGeometry.genericBase w.localRing
  basePoint_compat : ∀ {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} {X₁ X₂ : S.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂),
    basePoint v₁ ≫ f.genericBaseMap = basePoint v₂
  /-- Complex uniformization `G(ℚ)\(X × G(𝔸_f)/H) ≃ Sh_H(G,X)(ℂ)`. -/
  uniformization : ∀ (G : AffineGroupHopf.{0, v} ℚ) (H : FiniteAdelicLevel G) (X : S.Datum)
    (w : ReflexPrimeDatum (S.reflexField X)),
    AdelicDoubleQuotient G (hodgeDomain G X) H ≃
      (toModelGeometryBoundary.genericShimuraVariety G H X _ w).ComplexPointsOver (basePoint w)
  /-- Uniformization commutes with level changes. -/
  uniformization_levelChange : ∀ (G : AffineGroupHopf.{0, v} ℚ) (X : S.Datum)
    (w : ReflexPrimeDatum (S.reflexField X)) {H H' : FiniteAdelicLevel G}
    (hH : H.subgroup ≤ H'.subgroup) (q : AdelicDoubleQuotient G (hodgeDomain G X) H),
    (uniformization G H' X w (adelicDoubleQuotientMapOfLE G (hodgeDomain G X) hH q)).1 =
      (uniformization G H X w q).1 ≫ levelChange G X w hH
  /-- Uniformization commutes with the morphism induced by a finite map of quadruples. -/
  uniformization_finiteMap : ∀ {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} {X₁ X₂ : S.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂)
    (q : AdelicDoubleQuotient G₁ (hodgeDomain G₁ X₁) H₁),
    (uniformization G₁ H₁ X₁ v₁ q).1 ≫
        (toModelGeometryBoundary.finiteMapFunctoriality f).hom ≫ pullback.fst _ _ =
      (uniformization G₂ H₂ X₂ v₂
        (adelicDoubleQuotientMapOfHom _ _ f.tripleMap.pairMap.hom
          (hodgeDomainMap f.tripleMap.pairMap)
          (hodgeDomainMap_equivariant f.tripleMap.pairMap)
          f.tripleMap.levelCompatibility q)).1

end VasiuICM
