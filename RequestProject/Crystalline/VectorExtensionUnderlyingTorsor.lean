import RequestProject.Crystalline.VectorExtensionContractedProduct
import RequestProject.Crystalline.VectorGroupFlatCover
import RequestProject.Foundations.SmoothFppfDescent

/-!
# The additive torsor underlying a vector extension

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I §2: the projection `E → A` of an extension
  `0 → K → E → A → 0` of commutative group schemes exhibits `E` as a torsor
  under `K` over `A`, and pulling the extension back along its own projection
  trivializes that torsor.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I.

## Scope of this module (round M-CRYS 6S, §11)

This module **forgets structure only**: it extracts from an extension
`X : VectorExtensionByGroup A K` the data of the additive torsor underlying it,
namely

* the actual action `K ×_S E ⟶ E`, `(k, e) ↦ i(k) · e`, with its actual unit and
  associativity identities, and the fact that it is an action *over* `A`;
* the actual torsor comparison `K ×_S E ⟶ E ×_A E`, `(k, e) ↦ (i(k) · e, e)`,
  and the fact that it is an actual isomorphism (obtained from the round 6E
  comparison `VectorExtensionByGroup.torsorCompare`);
* the transition datum of the trivialization of `E → A` over the cover
  `proj : E ⟶ A` — that is, the torsor difference — together with the Čech
  cocycle identity on the triple overlap and the effect of changing the
  trivialization by a `0`-cochain `b : E ⟶ K`, which changes the transition
  datum by exactly the corresponding coboundary.

Because `K` is a group scheme over `S` while the torsor lives over `A`, the
transition data are recorded here in the functor-of-points form:
a morphism from a test object of `Over S` into `K` is the same thing as a
morphism into the base change `K ×_S A` over `A`, so this loses nothing.  The
identification of these data with elements of the fixed-cover group
`VasiuICM.CechGa.CechH1` of
`RequestProject/Crystalline/CechH1VectorGroup.lean` would require the base
change of `K` to `A` and is deliberately **not** carried out here.

**Anti-overclaim.** Nothing in this module identifies extension classes with
cohomology classes: no statement of the form `Ext(A, K) ≃ Ȟ¹` is proved,
stated, or assumed, and no group law on the torsor is used in the torsor
statements below.

## Main declarations

* `Va3.Dieudonne.Messing.VectorExtensionByGroup.underlyingAct`,
  `underlyingAct_comp_proj`, `one_underlyingAct`, `mul_underlyingAct`.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.underlyingCompare`,
  `underlyingCompare_eq_torsorCompare`, `isIso_underlyingCompare`.
* `Va3.Dieudonne.Messing.MessingVectorExtension.smooth_selfPullback_snd` —
  the torsor projection is smooth after pullback along its own fppf cover.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.torsorDiff_cocycle`,
  `Va3.Dieudonne.Messing.VectorExtensionByGroup.torsorDiff_twist`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S} {K : LocallyFreeVectorGroup S}

namespace VectorExtensionByGroup

variable (X : VectorExtensionByGroup A K)

/-! ## 1. The underlying action of `K` on `E` over `A` -/

/-- **The action of the kernel on the total space**, `(k, e) ↦ i(k) · e`, as an
actual morphism `K ×_S E ⟶ E`.  This is the action which makes `E → A` a torsor
under `K`; no group law on `E` over `A` is used in its torsor properties. -/
def underlyingAct : K.toGroup.overObj ⊗ X.E.overObj ⟶ X.E.overObj :=
  (fst _ _ ≫ X.inclK) * (snd _ _)

/-- The action is an action **over `A`**: it does not move the image in `A`. -/
@[simp] theorem underlyingAct_comp_proj :
    X.underlyingAct ≫ X.proj = snd _ _ ≫ X.proj := by
  rw [underlyingAct, MonObj.mul_comp, Category.assoc, inclK_comp_proj, MonObj.comp_one,
    one_mul]

/-- **The unit law** `0 · e = e` of the action. -/
@[simp] theorem one_underlyingAct :
    lift (1 : X.E.overObj ⟶ K.toGroup.overObj) (𝟙 _) ≫ X.underlyingAct = 𝟙 _ := by
  rw [underlyingAct, MonObj.comp_mul, ← Category.assoc, lift_fst, MonObj.one_comp,
    lift_snd, one_mul]

/-- **The associativity law** `(k + k') · e = k · (k' · e)` of the action. -/
theorem mul_underlyingAct :
    lift ((fst _ _) * (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _) ≫ X.underlyingAct
      = lift (fst _ _) (snd _ _ ≫ X.underlyingAct) ≫ X.underlyingAct := by
  simp [underlyingAct, MonObj.comp_mul, MonObj.mul_comp, mul_assoc]

/-! ## 2. The torsor comparison -/

/-- **The torsor comparison** `K ×_S E ⟶ E ×_A E`, `(k, e) ↦ (i(k) · e, e)`, in
the orientation used by the round 6S torsor definition
`VasiuICM.CechGa.GaTorsor`. -/
def underlyingCompare : K.toGroup.overObj ⊗ X.E.overObj ⟶ X.sqOverA :=
  pullback.lift X.underlyingAct (snd _ _) (by rw [underlyingAct_comp_proj])

@[simp] theorem underlyingCompare_comp_fst :
    X.underlyingCompare ≫ pullback.fst X.proj X.proj = X.underlyingAct :=
  pullback.lift_fst _ _ _

@[simp] theorem underlyingCompare_comp_snd :
    X.underlyingCompare ≫ pullback.snd X.proj X.proj = snd _ _ :=
  pullback.lift_snd _ _ _

/-- The comparison of this module is the round 6E comparison
`VectorExtensionByGroup.torsorCompare` followed by the symmetry of the fibre
product. -/
theorem underlyingCompare_eq_torsorCompare :
    X.underlyingCompare = X.torsorCompare ≫ (pullbackSymmetry X.proj X.proj).hom := by
  refine pullback.hom_ext ?_ ?_
  · rw [underlyingCompare_comp_fst, Category.assoc, pullbackSymmetry_hom_comp_fst,
      torsorCompare_comp_snd, underlyingAct, mul_comm]
  · rw [underlyingCompare_comp_snd, Category.assoc, pullbackSymmetry_hom_comp_snd,
      torsorCompare_comp_fst]

/-- **`E → A` is an actual `K`-torsor**: the comparison `K ×_S E ⟶ E ×_A E` is an
actual isomorphism.  This is the round 6E theorem
`VectorExtensionByGroup.isIso_torsorCompare`, transported to the orientation of
the round 6S torsor definition. -/
instance isIso_underlyingCompare : IsIso X.underlyingCompare := by
  rw [underlyingCompare_eq_torsorCompare]
  haveI := X.isIso_torsorCompare
  infer_instance

/-- **The torsor projection is smooth after pullback along itself.**

The second projection `E ×_A E → E` becomes, through the actual torsor
comparison `K ×_S E ≅ E ×_A E`, the projection `K ×_S E → E`.
The latter is the base change of the smooth structure morphism of the finite
locally free vector group `K`.  This is the complete local calculation behind
fpqc descent of smoothness for `E → A`. -/
theorem smooth_selfPullback_snd :
    Smooth (pullback.snd X.proj X.proj).left := by
  haveI : IsIso X.underlyingCompare.left :=
    ⟨(inv X.underlyingCompare).left,
      by rw [← Over.comp_left, IsIso.hom_inv_id, Over.id_left],
      by rw [← Over.comp_left, IsIso.inv_hom_id, Over.id_left]⟩
  have hsnd : Smooth (snd K.toGroup.overObj X.E.overObj).left := by
    change Smooth (pullback.snd K.toGroup.hom X.E.hom)
    exact MorphismProperty.pullback_snd (P := @Smooth) _ _ K.smooth_hom
  have hcomp : X.underlyingCompare.left ≫ (pullback.snd X.proj X.proj).left
      = (snd K.toGroup.overObj X.E.overObj).left := by
    exact congrArg CommaMorphism.left X.underlyingCompare_comp_snd
  rw [← hcomp] at hsnd
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth)
    X.underlyingCompare.left _).mp hsnd

/-! ## 3. The Čech transition datum of the tautological trivialization

The projection `proj : E ⟶ A` is an fppf cover of `A`, and pulling the torsor
back along it trivializes it: on `E ×_A E` the two tautological points differ by
the torsor difference.  That difference is the transition datum, and it
satisfies the Čech cocycle identity. -/

/-- **The Čech cocycle identity on the triple overlap** for the transition datum
of the tautological trivialization: `a₁₃ = a₁₂ + a₂₃` in the multiplicative
notation of the hom-group.  (This is the round 6E additivity of the torsor
difference, read as the Čech cocycle law.) -/
theorem torsorDiff_cocycle {Z : Over S} {a b c : Z ⟶ X.E.overObj}
    (hab : a ≫ X.proj = b ≫ X.proj) (hbc : b ≫ X.proj = c ≫ X.proj) :
    X.torsorDiff (hab.trans hbc) = X.torsorDiff hab * X.torsorDiff hbc :=
  (X.torsorDiff_add hab hbc).symm

/-- Translating a point of `E` by a `0`-cochain does not move its image in
`A`. -/
@[simp] theorem translate_comp_proj (b : X.E.overObj ⟶ K.toGroup.overObj) {Z : Over S}
    (a : Z ⟶ X.E.overObj) : (a * ((a ≫ b) ≫ X.inclK)) ≫ X.proj = a ≫ X.proj := by
  rw [MonObj.mul_comp, Category.assoc, inclK_comp_proj, MonObj.comp_one, mul_one]

/-- **Changing the trivialization by a `0`-cochain changes the transition datum
by exactly the corresponding coboundary.**

Translating the two tautological points by a `0`-cochain `b : E ⟶ K` replaces
the transition datum `d` by `(a₁^*b)⁻¹ · d · (a₂^*b)`, i.e. additively by
`d + δb` with `δb = p₂^*b − p₁^*b`. -/
theorem torsorDiff_twist (b : X.E.overObj ⟶ K.toGroup.overObj) {Z : Over S}
    {a₁ a₂ : Z ⟶ X.E.overObj} (h : a₁ ≫ X.proj = a₂ ≫ X.proj) :
    X.torsorDiff (a := a₁ * ((a₁ ≫ b) ≫ X.inclK)) (b := a₂ * ((a₂ ≫ b) ≫ X.inclK))
        (by rw [X.translate_comp_proj b a₁, X.translate_comp_proj b a₂, h])
      = (a₁ ≫ b)⁻¹ * X.torsorDiff h * (a₂ ≫ b) := by
  refine (X.torsorDiff_unique _ _ ?_).symm
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
  have key : ∀ x y z w : Z ⟶ X.E.overObj, x * y * (y⁻¹ * z * w) = x * z * w := by
    intro x y z w; group
  rw [key, X.mul_torsorDiff_comp_inclK h]

end VectorExtensionByGroup

/-- For every actual Messing extension, the pullback of its projection along
itself is smooth.  This is the source-correct locally free specialization of
the torsor calculation above. -/
theorem MessingVectorExtension.smooth_selfPullback_snd
    (Y : MessingVectorExtension A) :
    Smooth (pullback.snd Y.proj Y.proj).left :=
  Y.toByGroup.smooth_selfPullback_snd

/-- **Every Messing vector-extension projection is smooth.**

The projection is an fppf cover by definition.  After pulling it back along
itself, the torsor comparison identifies it with the projection from the
product with its finite locally free vector kernel, hence it is smooth by
`smooth_selfPullback_snd`.  Smoothness then descends along the same fppf cover.
-/
theorem MessingVectorExtension.proj_smooth
    (Y : MessingVectorExtension A) : Smooth Y.proj.left := by
  apply FlatBaseChange.smooth_of_pullback_snd_of_fppf Y.proj.left Y.proj.left
  have hsquare : IsPullback
      (pullback.fst Y.proj Y.proj).left
      (pullback.snd Y.proj Y.proj).left
      Y.proj.left Y.proj.left :=
    (IsPullback.of_hasPullback Y.proj Y.proj).map (Over.forget _)
  have hsmooth := Y.smooth_selfPullback_snd
  rw [← hsquare.isoPullback_hom_snd] at hsmooth
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth)
    hsquare.isoPullback.hom _).mp hsmooth

end Messing
end Dieudonne
end Va3

end
