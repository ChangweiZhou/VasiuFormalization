import RequestProject.Verified.FpqcMorphismDescentGeneral
import RequestProject.Crystalline.GroupSchemeOver

/-!
# Faithfully flat covers inside `Over S`, and descent of morphisms along them

The group schemes of this project live in the cartesian monoidal category `Over S`
(`RequestProject/Crystalline/GroupSchemeOver.lean`), while the descent theorem
proved in `RequestProject/Verified/FpqcMorphismDescentGeneral.lean` is stated for
morphisms of schemes.  This file bridges the two, once and for all:

* `VasiuICM.IsOverCover c` — a morphism of `Over S` whose underlying morphism of
  schemes is affine, flat and surjective, i.e. an affine fpqc cover;
* `VasiuICM.IsOverCover.epi` — such a morphism is an epimorphism of `Over S`;
* `VasiuICM.IsOverCover.descend` — **descent of morphisms in `Over S`**: a
  morphism out of the cover which takes equal values on any two points with the
  same image factors uniquely through the cover.  The hypothesis is the
  functor-of-points form of the cocycle condition, which is what the geometric
  constructions actually produce;
* closure of `IsOverCover` under composition and under the monoidal product,
  proved from `MorphismProperty.pullback_map`.

Nothing here is specific to vector extensions; it is the descent toolkit used by
`RequestProject/Crystalline/VectorExtensionContractedProductDescent.lean`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace VasiuICM

variable {S : Scheme.{u}}

/-- **An affine fpqc cover inside `Over S`**: a morphism of `S`-schemes whose
underlying morphism of schemes is affine, flat and surjective.  These are exactly
the morphisms along which `RequestProject/Verified/FpqcMorphismDescentGeneral.lean`
descends morphisms into an arbitrary target. -/
structure IsOverCover {W Y : Over S} (c : W ⟶ Y) : Prop where
  /-- The underlying morphism of schemes is affine. -/
  isAffineHom : IsAffineHom c.left
  /-- The underlying morphism of schemes is flat. -/
  flat : Flat c.left
  /-- The underlying morphism of schemes is surjective. -/
  surjective : Surjective c.left

namespace IsOverCover

variable {W Y T : Over S} {c : W ⟶ Y}

/-- An affine fpqc cover is an epimorphism of `Over S` (Stacks 02VW). -/
theorem epi (hc : IsOverCover c) : Epi c := by
  haveI := hc.flat
  haveI := hc.surjective
  refine ⟨fun {T} f₁ f₂ h => ?_⟩
  apply Over.OverMorphism.ext
  refine VasiuICM.FpqcDescent.eq_of_comp_eq c.left ?_
  exact congrArg CommaMorphism.left h

/-- Cancellation along a cover. -/
theorem eq_of_comp_eq (hc : IsOverCover c) {f₁ f₂ : Y ⟶ T} (h : c ≫ f₁ = c ≫ f₂) : f₁ = f₂ := by
  haveI := hc.epi
  exact (cancel_epi c).mp h

/-- **Descent of morphisms of `S`-schemes along an affine fpqc cover.**

If `g : W ⟶ T` takes equal values on any two points of `W` with the same image in
`Y` — the functor-of-points form of the cocycle condition — then `g` factors
uniquely through the cover.  Proved from
`VasiuICM.FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target`. -/
theorem descend (hc : IsOverCover c) (g : W ⟶ T)
    (hg : ∀ {Z : Over S} (p₁ p₂ : Z ⟶ W), p₁ ≫ c = p₂ ≫ c → p₁ ≫ g = p₂ ≫ g) :
    ∃! f : Y ⟶ T, c ≫ f = g := by
  haveI := hc.isAffineHom
  haveI := hc.flat
  haveI := hc.surjective
  -- the two projections of the actual fibre product `W ×_Y W`, as `S`-points
  set p₁ := pullback.fst c.left c.left with hp₁
  set p₂ := pullback.snd c.left c.left with hp₂
  have hcond : p₁ ≫ c.left = p₂ ≫ c.left := pullback.condition
  have hW : c.left ≫ Y.hom = W.hom := Over.w c
  have h₂ : p₂ ≫ W.hom = p₁ ≫ W.hom := by
    rw [← hW, ← Category.assoc, ← hcond, Category.assoc]
  set Z : Over S := Over.mk (p₁ ≫ W.hom) with hZ
  set P₁ : Z ⟶ W := Over.homMk p₁ rfl with hP₁
  set P₂ : Z ⟶ W := Over.homMk p₂ h₂ with hP₂
  have hPc : P₁ ≫ c = P₂ ≫ c := by
    apply Over.OverMorphism.ext
    simpa [hP₁, hP₂] using! hcond
  have hPg := hg P₁ P₂ hPc
  have hcocycle : p₁ ≫ g.left = p₂ ≫ g.left := by
    simpa [hP₁, hP₂] using! congrArg CommaMorphism.left hPg
  obtain ⟨f₀, hf₀⟩ :=
    VasiuICM.FpqcDescent.exists_descent_of_general_target c.left g.left hcocycle
  have hover : f₀ ≫ T.hom = Y.hom := by
    refine VasiuICM.FpqcDescent.eq_of_comp_eq c.left ?_
    rw [← Category.assoc, hf₀, Over.w g, ← hW]
  refine ⟨Over.homMk f₀ hover, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    simpa using! hf₀
  · intro f' hf'
    refine hc.eq_of_comp_eq (hf'.trans ?_)
    apply Over.OverMorphism.ext
    simpa using! hf₀.symm

/-- **Base change of an affine fpqc cover.**

For any morphism `h : Z ⟶ Y` there is an actual affine fpqc cover `c' : Z' ⟶ Z`
— the actual fibre product `Z ×_Y W` — together with an actual lift `l : Z' ⟶ W`
of `h` along `c`.  This is what makes it possible to *construct* points of `Y`
locally: every point of `Y` lifts to `W` after an actual faithfully flat base
change. -/
theorem baseChange {W Y Z : Over S} {c : W ⟶ Y} (hc : IsOverCover c) (h : Z ⟶ Y) :
    ∃ (Z' : Over S) (c' : Z' ⟶ Z) (l : Z' ⟶ W), IsOverCover c' ∧ l ≫ c = c' ≫ h := by
  haveI := hc.isAffineHom; haveI := hc.flat; haveI := hc.surjective
  set p₁ := pullback.fst h.left c.left with hp₁
  set p₂ := pullback.snd h.left c.left with hp₂
  have hcond : p₁ ≫ h.left = p₂ ≫ c.left := pullback.condition
  have hl : p₂ ≫ W.hom = p₁ ≫ Z.hom := by
    rw [← Over.w c, ← Category.assoc, ← hcond, Category.assoc, Over.w h]
  refine ⟨Over.mk (p₁ ≫ Z.hom), Over.homMk p₁ rfl, Over.homMk p₂ hl,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · exact MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ hc.isAffineHom
  · exact MorphismProperty.pullback_fst (P := @Flat) _ _ hc.flat
  · exact MorphismProperty.pullback_fst (P := @Surjective) _ _ hc.surjective
  · apply Over.OverMorphism.ext
    simpa using! hcond.symm

/-- Covers are stable under composition. -/
theorem comp {W Y Z : Over S} {c : W ⟶ Y} {d : Y ⟶ Z} (hc : IsOverCover c)
    (hd : IsOverCover d) : IsOverCover (c ≫ d) := by
  haveI := hc.isAffineHom; haveI := hc.flat; haveI := hc.surjective
  haveI := hd.isAffineHom; haveI := hd.flat; haveI := hd.surjective
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [Over.comp_left]; infer_instance

/-- Covers are stable under the monoidal (fibre) product of `Over S`. -/
theorem tensor {W Y W' Y' : Over S} {c : W ⟶ Y} {c' : W' ⟶ Y'} (hc : IsOverCover c)
    (hc' : IsOverCover c') : IsOverCover (c ⊗ₘ c') := by
  have hleft : (c ⊗ₘ c').left
      = pullback.map W.hom W'.hom Y.hom Y'.hom c.left c'.left (𝟙 _)
        (by simp) (by simp) := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [hleft]
  · exact MorphismProperty.pullback_map (P := @IsAffineHom) hc.isAffineHom hc'.isAffineHom
      (Over.w c).symm (Over.w c').symm
  · exact MorphismProperty.pullback_map (P := @Flat) hc.flat hc'.flat
      (Over.w c).symm (Over.w c').symm
  · exact MorphismProperty.pullback_map (P := @Surjective) hc.surjective hc'.surjective
      (Over.w c).symm (Over.w c').symm

/-- The identity is a cover. -/
theorem id (W : Over S) : IsOverCover (𝟙 W) := by
  refine ⟨?_, ?_, ?_⟩ <;> · rw [Over.id_left]; infer_instance

end IsOverCover

end VasiuICM

end
