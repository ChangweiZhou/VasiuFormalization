import RequestProject.Bridge.TauCetiLevelThreeProduct
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.LevelThreeNormalForm

/-! # The level-three scheme is a fine moduli scheme for arbitrary families

Roadmap step 2. Let `R` be a ring in which `3` is a unit. `existsUnique_levelThree`: for every
scheme `S` over `Spec R`, every elliptic curve `E` over `S`, and every pair of sections `P`, `Q` of
`E` which are a basis of the `3`-torsion on every fibre, there is exactly one morphism from `S` to
this project's level-three scheme `Spec (CoordinateRing R)` over `Spec R`, together with exactly one
cartesian morphism from `E` to this project's universal curve, carrying the zero section to the zero
section and `P`, `Q` to the two level-three sections `(0, 0)`, `(c, b + c)`.

The universal property itself is TauCeti's (`EllipticCurveGeom.existsUnique_levelThreeNormalForm`).
Proved here: this project's scheme, curve and sections are the base change to `R` of TauCeti's.
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry WeierstrassCurve

namespace VasiuICM.TauCetiBridge

open LevelThreeParameter StandardModularIntegralLevelThree TauCeti.AlgebraicGeometry

instance (R : Type) [CommRing R] : (universalCurve R).IsElliptic := universalCurve_isElliptic R

/-- The projective models of two Weierstrass curves related by a ring homomorphism `φ` and a scaling
`u` form a cartesian square over `Spec φ`, compatible with zero sections and affine points. -/
theorem exists_projModel_square {A B : Type} [CommRing A] [CommRing B] (W : WeierstrassCurve B)
    (V : WeierstrassCurve A) (φ : A →+* B) (u : Bˣ)
    (hC : (⟨u, 0, 0, 0⟩ : VariableChange B) • W = V.map φ) :
    ∃ G : W.projModel ⟶ V.projModel,
      IsPullback G W.projModelOver V.projModelOver (Spec.map (CommRingCat.ofHom φ)) ∧
      W.projModelZero ≫ G = Spec.map (CommRingCat.ofHom φ) ≫ V.projModelZero ∧
      ∀ {x y : A} (h : V.toAffine.Equation x y) {x' y' : B} (h' : W.toAffine.Equation x' y'),
        x' = (u : B) ^ 2 * φ x → y' = (u : B) ^ 3 * φ y →
          W.projModelAffinePoint h' ≫ G =
            Spec.map (CommRingCat.ofHom φ) ≫ V.projModelAffinePoint h := by
  -- the base change square, read on a curve equal to `V.map φ`
  have key : ∀ W₁ : WeierstrassCurve B, V.map φ = W₁ →
      ∃ G₁ : W₁.projModel ⟶ V.projModel,
        IsPullback G₁ W₁.projModelOver V.projModelOver (Spec.map (CommRingCat.ofHom φ)) ∧
        W₁.projModelZero ≫ G₁ = Spec.map (CommRingCat.ofHom φ) ≫ V.projModelZero ∧
        ∀ {x y : A} (h : V.toAffine.Equation x y), ∃ h₁ : W₁.toAffine.Equation (φ x) (φ y),
          W₁.projModelAffinePoint h₁ ≫ G₁ =
            Spec.map (CommRingCat.ofHom φ) ≫ V.projModelAffinePoint h := by
    rintro _ rfl
    exact ⟨V.projModelBaseChange φ, V.isPullback_projModelBaseChange φ,
      V.projModelZero_projModelBaseChange φ,
      fun h => ⟨h.map φ, V.projModelAffinePoint_projModelBaseChange φ h⟩⟩
  obtain ⟨G₁, hG, hG₀, hGp⟩ := key _ hC.symm
  let C : VariableChange B := ⟨u, 0, 0, 0⟩
  let i := W.projModelVariableChangeIso C
  have hi : i.hom ≫ W.projModelOver = (C • W).projModelOver :=
    W.projModelVariableChangeIso_hom_projModelOver C
  refine ⟨i.inv ≫ G₁, ?_, ?_, ?_⟩
  · have hsq : IsPullback i.inv W.projModelOver (C • W).projModelOver (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq, hi]⟩
    simpa using hsq.paste_horiz hG
  · have hz : W.projModelZero ≫ i.inv = (C • W).projModelZero :=
      (Iso.comp_inv_eq i).mpr (W.projModelZero_projModelVariableChangeIso_hom C).symm
    rw [← Category.assoc, hz]
    exact hG₀
  · intro x y h x' y' h' hx hy
    obtain ⟨h₁, hp⟩ := hGp h
    have hz : W.projModelAffinePoint h' ≫ i.inv = (C • W).projModelAffinePoint h₁ := by
      refine (Iso.comp_inv_eq i).mpr ?_
      refine Eq.trans ?_ (W.projModelAffinePoint_projModelVariableChangeIso_hom C h₁).symm
      refine (W.projModelAffinePoint_inj h').mpr ⟨?_, ?_⟩
      · simp [C, hx]
      · simp [C, hy]
    rw [← Category.assoc, hz]
    exact hp

variable (R : Type) [CommRing R]

/-- **Comparison of the universal families.** A single ring homomorphism `φ` from TauCeti's
universal ring makes this project's level-three scheme the product with `Spec R`, and its universal
curve with the zero section and the two level-three sections the pullback of TauCeti's. -/
theorem exists_universalFamily_comparison (h3 : IsUnit (3 : R)) :
    ∃ (φ : ULift.{0} UniversalLevelThree.Ring →+* CoordinateRing R)
      (G : (universalCurve R).projModel ⟶ UniversalLevelThree.curveULift.projModel),
      (∀ {S : Scheme.{0}} (q : S ⟶ Spec (.of R))
        (f : S ⟶ Spec (.of (ULift.{0} UniversalLevelThree.Ring))),
        ∃! f' : S ⟶ Spec (.of (CoordinateRing R)),
          f' ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) = q ∧
            f' ≫ Spec.map (CommRingCat.ofHom φ) = f) ∧
      IsPullback G (universalCurve R).projModelOver UniversalLevelThree.curveULift.projModelOver
        (Spec.map (CommRingCat.ofHom φ)) ∧
      (universalCurve R).projModelZero ≫ G =
        Spec.map (CommRingCat.ofHom φ) ≫ UniversalLevelThree.curveULift.projModelZero ∧
      (universalCurve R).projModelAffinePoint (firstLevelPoint_onCurve R) ≫ G =
        Spec.map (CommRingCat.ofHom φ) ≫ UniversalLevelThree.firstPoint ∧
      (universalCurve R).projModelAffinePoint (secondLevelPoint_onCurve R) ≫ G =
        Spec.map (CommRingCat.ofHom φ) ≫ UniversalLevelThree.secondPoint := by
  obtain ⟨φ, hn, hrel, hprod⟩ := exists_classifyingHom R h3
  have h3C : IsUnit (3 : CoordinateRing R) := by
    simpa [map_ofNat] using h3.map (algebraMap R (CoordinateRing R))
  obtain ⟨u, -, hC, hc, hbc⟩ := exists_scaling hrel hn h3C
  have hW : (⟨3 * cCoord R - 1, 0, -3 * cCoord R ^ 2 - bCoord R - 3 * bCoord R * cCoord R, 0, 0⟩ :
      WeierstrassCurve (CoordinateRing R)) = universalCurve R := by
    rw [universalCurve, a1Coord_formula, a3Coord_formula]
  rw [hW] at hC
  obtain ⟨G, hG, hG₀, hGp⟩ := exists_projModel_square (universalCurve R)
    UniversalLevelThree.curveULift.{0} φ u (hC.trans (UniversalLevelThree.map_curveULift φ).symm)
  refine ⟨φ, G, hprod, hG, hG₀, ?_, ?_⟩
  · rw [UniversalLevelThree.firstPoint_def]
    exact hGp _ _ (by simp) (by simp)
  · rw [UniversalLevelThree.secondPoint_def]
    refine hGp _ _ (hc.trans ?_) (hbc.trans ?_)
    · simp only [map_neg, map_add, map_pow, map_one]
      rfl
    · simp only [map_mul, map_sub, map_add, map_pow, map_one]
      rfl

/-- **The fine moduli property of this project's level-three scheme, for arbitrary families.** -/
theorem existsUnique_levelThree (h3 : IsUnit (3 : R)) {S : Scheme.{0}} (q : S ⟶ Spec (.of R))
    (E : EllipticCurveGeom S) {P Q : S ⟶ E.carrier}
    (hP : P ≫ E.structureMap = 𝟙 S) (hQ : Q ≫ E.structureMap = 𝟙 S)
    (hP₀ : ∀ s, P s ≠ E.zero s) (hQ₀ : ∀ s, Q s ≠ E.zero s)
    (hP₃ : P ≫ (E.mulBy 3).left = E.zero) (hQ₃ : Q ≫ (E.mulBy 3).left = E.zero)
    (hQP : ∀ s, Q s ≠ P s ∧ Q s ≠ (P ≫ E.neg) s) :
    ∃! fg : (S ⟶ Spec (.of (CoordinateRing R))) × (E.carrier ⟶ (universalCurve R).projModel),
      fg.1 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) = q ∧
      IsPullback fg.2 E.structureMap (universalCurve R).projModelOver fg.1 ∧
      E.zero ≫ fg.2 = fg.1 ≫ (universalCurve R).projModelZero ∧
      P ≫ fg.2 = fg.1 ≫ (universalCurve R).projModelAffinePoint (firstLevelPoint_onCurve R) ∧
      Q ≫ fg.2 =
        fg.1 ≫ (universalCurve R).projModelAffinePoint (secondLevelPoint_onCurve R) := by
  obtain ⟨φ, G, hprod, hG, hG₀, hG₁, hG₂⟩ := exists_universalFamily_comparison R h3
  obtain ⟨⟨f, g⟩, ⟨hg, hg₀, hgP, hgQ⟩, huniq⟩ :=
    E.existsUnique_levelThreeNormalForm hP hQ hP₀ hQ₀ hP₃ hQ₃ hQP
  obtain ⟨f', ⟨hf'q, hf'⟩, hf'uniq⟩ := hprod q f
  have hw : g ≫ UniversalLevelThree.curveULift.projModelOver =
      (E.structureMap ≫ f') ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [Category.assoc, hf']
    exact hg.w
  let g' := hG.lift g (E.structureMap ≫ f') hw
  have hg'G : g' ≫ G = g := hG.lift_fst _ _ _
  have hg'o : g' ≫ (universalCurve R).projModelOver = E.structureMap ≫ f' := hG.lift_snd _ _ _
  -- a section of `E` going to the right place in TauCeti's curve goes to the right place in ours
  have hsec : ∀ (σ : S ⟶ E.carrier) (τ : Spec (.of (CoordinateRing R)) ⟶
      (universalCurve R).projModel)
      (τ₀ : Spec (.of (ULift.{0} UniversalLevelThree.Ring)) ⟶
        UniversalLevelThree.curveULift.projModel),
      σ ≫ E.structureMap = 𝟙 S → τ ≫ (universalCurve R).projModelOver = 𝟙 _ →
      τ ≫ G = Spec.map (CommRingCat.ofHom φ) ≫ τ₀ → σ ≫ g = f ≫ τ₀ → σ ≫ g' = f' ≫ τ := by
    intro σ τ τ₀ h₁ h₂ h₃ h₄
    refine hG.hom_ext ?_ ?_
    · rw [Category.assoc, hg'G, h₄, Category.assoc, h₃, ← Category.assoc, hf']
    · rw [Category.assoc, hg'o, ← Category.assoc, h₁, Category.id_comp, Category.assoc, h₂,
        Category.comp_id]
  have hg'pb : IsPullback g' E.structureMap (universalCurve R).projModelOver f' := by
    refine IsPullback.of_right (t := hG) ?_ hg'o
    rw [hg'G, hf']
    exact hg
  refine ⟨(f', g'), ⟨hf'q, hg'pb,
    hsec _ _ _ E.zero_comp (projModelZero_projModelOver _) hG₀ hg₀,
    hsec _ _ _ hP (projModelAffinePoint_projModelOver _) hG₁ hgP,
    hsec _ _ _ hQ (projModelAffinePoint_projModelOver _) hG₂ hgQ⟩, ?_⟩
  rintro ⟨f₁, g₁⟩ ⟨h₁, h₂, h₃, h₄, h₅⟩
  dsimp only at h₁ h₂ h₃ h₄ h₅
  have h := huniq (f₁ ≫ Spec.map (CommRingCat.ofHom φ), g₁ ≫ G)
    ⟨h₂.paste_horiz hG, by rw [reassoc_of% h₃, hG₀, Category.assoc],
      by rw [reassoc_of% h₄, hG₁, Category.assoc], by rw [reassoc_of% h₅, hG₂, Category.assoc]⟩
  have hf₁ : f₁ ≫ Spec.map (CommRingCat.ofHom φ) = f := congrArg Prod.fst h
  have hg₁ : g₁ ≫ G = g := congrArg Prod.snd h
  obtain rfl : f₁ = f' := hf'uniq f₁ ⟨h₁, hf₁⟩
  refine Prod.ext rfl (hG.hom_ext (hg₁.trans hg'G.symm) ?_)
  exact h₂.w.trans hg'o.symm

end VasiuICM.TauCetiBridge
#print axioms VasiuICM.TauCetiBridge.exists_universalFamily_comparison
#print axioms VasiuICM.TauCetiBridge.existsUnique_levelThree
