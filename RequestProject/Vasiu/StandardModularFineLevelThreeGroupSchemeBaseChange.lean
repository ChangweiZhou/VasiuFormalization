import RequestProject.Vasiu.StandardModularFineLevelThreeGroupScheme

/-!
# Arbitrary base change of the level-three basis morphism

`RequestProject/Vasiu/StandardModularFineLevelThreeGroupScheme.lean` constructs
the morphism

`levelBasisMorphism : (ℤ/3ℤ)²_S ⟶ E[3]`

over the fine level-three base `S`, induced by the two universal sections, and
proves it is an isomorphism.  This module proves that its formation **commutes
with arbitrary base change**: for every ring homomorphism
`φ : CoordinateRing →+* R'` the evaluation map of the base-changed family is the
base change of the evaluation map, and the resulting square of affine schemes
commutes.  The base-changed morphism is again an isomorphism.

The statements are given for an arbitrary split three-torsion datum, so they
apply to the universal family and to all of its base changes.

## Main declarations

* `VasiuICM.StandardModularFineLevelThreeScheme.genTotalPhi`: evaluation at the
  nine sections of an arbitrary split three-torsion datum;
* `VasiuICM.StandardModularFineLevelThreeScheme.genTotalPhi_bijective`;
* `VasiuICM.StandardModularFineLevelThreeScheme.totalPhi_baseChange`;
* `VasiuICM.StandardModularFineLevelThreeScheme.levelBasisMorphism_baseChange_square`.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open ThreeTorsionSplitAlgebra CategoryTheory AlgebraicGeometry

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 800000

variable {R : Type*} [CommRing R] (D : TorsionData R)

/-! ## Evaluation at the nine sections of an arbitrary split torsion datum -/

/-- The coordinate algebra of the three-torsion subscheme attached to `D`: the
zero section together with the affine part. -/
abbrev genTotalAlgebra : Type _ := R × D.Alg

/-- Evaluation of a function on the three-torsion subscheme at the nine
sections. -/
def genTotalPhiFun (z : genTotalAlgebra D) : (ZMod 3 × ZMod 3) → R := fun g =>
  match toIdx g with
  | Sum.inl _ => z.1
  | Sum.inr i => D.evalPt i z.2

/-- Evaluation at the nine sections, as a ring homomorphism. -/
def genTotalPhi : genTotalAlgebra D →+* ((ZMod 3 × ZMod 3) → R) where
  toFun := genTotalPhiFun D
  map_one' := by
    funext g
    show genTotalPhiFun D 1 g = 1
    simp only [genTotalPhiFun]
    cases toIdx g with
    | inl _ => rfl
    | inr i => show D.evalPt i 1 = 1; rw [map_one]
  map_mul' z w := by
    funext g
    show genTotalPhiFun D (z * w) g = genTotalPhiFun D z g * genTotalPhiFun D w g
    simp only [genTotalPhiFun]
    cases toIdx g with
    | inl _ => rfl
    | inr i => show D.evalPt i (z.2 * w.2) = _; rw [map_mul]
  map_zero' := by
    funext g
    show genTotalPhiFun D 0 g = 0
    simp only [genTotalPhiFun]
    cases toIdx g with
    | inl _ => rfl
    | inr i => show D.evalPt i 0 = 0; rw [map_zero]
  map_add' z w := by
    funext g
    show genTotalPhiFun D (z + w) g = genTotalPhiFun D z g + genTotalPhiFun D w g
    simp only [genTotalPhiFun]
    cases toIdx g with
    | inl _ => rfl
    | inr i => show D.evalPt i (z.2 + w.2) = _; rw [map_add]

theorem genTotalPhi_apply_inl (z : genTotalAlgebra D) (g : ZMod 3 × ZMod 3)
    (h : toIdx g = Sum.inl ()) : genTotalPhi D z g = z.1 := by
  show genTotalPhiFun D z g = z.1
  simp only [genTotalPhiFun, h]

theorem genTotalPhi_apply_inr (z : genTotalAlgebra D) (g : ZMod 3 × ZMod 3)
    (i : Fin 4 × Bool) (h : toIdx g = Sum.inr i) :
    genTotalPhi D z g = D.evalPt i z.2 := by
  show genTotalPhiFun D z g = _
  simp only [genTotalPhiFun, h]

theorem genTotalPhi_injective : Function.Injective (genTotalPhi D) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro z hz
  have h0 : z.1 = 0 := by
    have h := congrFun hz (ofIdx (Sum.inl ()))
    rwa [genTotalPhi_apply_inl D z _ (toIdx_ofIdx (Sum.inl ()))] at h
  have h1 : z.2 = 0 := by
    refine D.Phi_injective ?_
    funext i
    have h := congrFun hz (ofIdx (Sum.inr i))
    rw [genTotalPhi_apply_inr D z _ i (toIdx_ofIdx (Sum.inr i))] at h
    simpa using! h
  exact Prod.ext h0 h1

theorem genTotalPhi_surjective : Function.Surjective (genTotalPhi D) := by
  intro f
  obtain ⟨w, hw⟩ := D.Phi_surjective fun i => f (ofIdx (Sum.inr i))
  refine ⟨(f (ofIdx (Sum.inl ())), w), ?_⟩
  funext g
  rcases hi : toIdx g with u | i
  · rw [genTotalPhi_apply_inl _ _ g hi]
    have hg : ofIdx (Sum.inl ()) = g := by
      rw [← hi]; cases u; exact ofIdx_toIdx g
    rw [hg]
  · rw [genTotalPhi_apply_inr _ _ g i hi]
    have hg : ofIdx (Sum.inr i) = g := by rw [← hi]; exact ofIdx_toIdx g
    have h := congrFun hw i
    rw [← hg]
    exact h

theorem genTotalPhi_bijective : Function.Bijective (genTotalPhi D) :=
  ⟨genTotalPhi_injective D, genTotalPhi_surjective D⟩

/-- The nine sections split the three-torsion algebra of an arbitrary split
torsion datum. -/
def genTotalEquiv : genTotalAlgebra D ≃+* ((ZMod 3 × ZMod 3) → R) :=
  RingEquiv.ofBijective (genTotalPhi D) (genTotalPhi_bijective D)

theorem genTotalPhi_universal :
    genTotalPhi universalTorsionData = totalPhi := rfl

/-! ## Arbitrary base change -/

section BaseChange

variable {R' : Type*} [CommRing R'] (φ : R →+* R')

/-- Base change of the three-torsion algebra along an arbitrary ring
homomorphism. -/
def genTotalBaseChange :
    genTotalAlgebra D →+* genTotalAlgebra (D.mapData φ) :=
  (φ.comp (RingHom.fst R D.Alg)).prod ((D.baseChange φ).comp (RingHom.snd R D.Alg))

@[simp] theorem genTotalBaseChange_apply (z : genTotalAlgebra D) :
    genTotalBaseChange D φ z = (φ z.1, D.baseChange φ z.2) := rfl

/-- **Arbitrary base change compatibility of the level-three evaluation map.**
Evaluating at the nine universal sections and then transporting along `φ` is the
same as transporting first and evaluating at the nine sections of the
base-changed family. -/
theorem genTotalPhi_baseChange (z : genTotalAlgebra D) :
    genTotalPhi (D.mapData φ) (genTotalBaseChange D φ z)
      = fun g => φ (genTotalPhi D z g) := by
  funext g
  rcases hi : toIdx g with u | i
  · rw [genTotalPhi_apply_inl _ _ g hi, genTotalPhi_apply_inl _ _ g hi]
    rfl
  · rw [genTotalPhi_apply_inr _ _ g i hi, genTotalPhi_apply_inr _ _ g i hi]
    exact D.evalPt_baseChange φ i z.2

end BaseChange

/-! ## The universal family -/

section Universal

variable {R' : Type*} [CommRing R'] (φ : CoordinateRing →+* R')

/-- **The universal level-three evaluation map commutes with arbitrary base
change.** -/
theorem totalPhi_baseChange (z : threeTorsionAlgebra) :
    genTotalPhi (universalTorsionData.mapData φ)
        (genTotalBaseChange universalTorsionData φ z)
      = fun g => φ (totalPhi z g) :=
  genTotalPhi_baseChange universalTorsionData φ z

/-- The comparison of function algebras induced by `φ`. -/
def levelFunctionsMap :
    ((ZMod 3 × ZMod 3) → CoordinateRing) →+* ((ZMod 3 × ZMod 3) → R') :=
  Pi.ringHom fun g => φ.comp (Pi.evalRingHom _ g)

/-- **The base-change square of evaluation maps commutes.** -/
theorem totalPhi_baseChange_square :
    (genTotalPhi (universalTorsionData.mapData φ)).comp
        (genTotalBaseChange universalTorsionData φ)
      = (levelFunctionsMap φ).comp totalPhi := by
  refine RingHom.ext fun z => ?_
  simpa only [RingHom.coe_comp, Function.comp_apply] using! totalPhi_baseChange φ z

end Universal

/-! ## The base-change square of affine schemes -/

section UniversalScheme

variable {R' : Type} [CommRing R'] (φ : CoordinateRing →+* R')

/-- The base-changed three-torsion scheme. -/
def baseChangedThreeTorsionScheme : Scheme :=
  Spec (CommRingCat.of (genTotalAlgebra (universalTorsionData.mapData φ)))

/-- The constant group scheme `(ℤ/3ℤ)²` over an arbitrary base ring. -/
def constantLevelGroupSchemeOver (R' : Type) [CommRing R'] : Scheme :=
  Spec (CommRingCat.of ((ZMod 3 × ZMod 3) → R'))

/-- The base change of the universal level-three basis morphism. -/
def baseChangedLevelBasisMorphism :
    constantLevelGroupSchemeOver R' ⟶ baseChangedThreeTorsionScheme φ :=
  Spec.map (CommRingCat.ofHom (genTotalPhi (universalTorsionData.mapData φ)))

instance genTotalPhi_baseChanged_ringCat_isIso :
    IsIso (CommRingCat.ofHom (genTotalPhi (universalTorsionData.mapData φ))) := by
  have h : CommRingCat.ofHom (genTotalPhi (universalTorsionData.mapData φ))
      = (RingEquiv.toCommRingCatIso
          (genTotalEquiv (universalTorsionData.mapData φ))).hom := rfl
  rw [h]
  infer_instance

/-- **The base-changed universal basis is again an isomorphism.** -/
instance baseChangedLevelBasisMorphism_isIso :
    IsIso (baseChangedLevelBasisMorphism φ) := by
  unfold baseChangedLevelBasisMorphism
  infer_instance

/-- **The base-change square of schemes commutes.**  The universal level-three
basis morphism pulls back to the level-three basis morphism of the base-changed
family. -/
theorem levelBasisMorphism_baseChange_square :
    Spec.map (CommRingCat.ofHom (levelFunctionsMap φ)) ≫ levelBasisMorphism
      = baseChangedLevelBasisMorphism φ
        ≫ Spec.map (CommRingCat.ofHom
            (genTotalBaseChange universalTorsionData φ)) := by
  unfold levelBasisMorphism baseChangedLevelBasisMorphism
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg CommRingCat.ofHom (totalPhi_baseChange_square φ).symm

end UniversalScheme


end

end StandardModularFineLevelThreeScheme
end VasiuICM
