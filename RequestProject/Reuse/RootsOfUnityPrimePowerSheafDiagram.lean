import RequestProject.Reuse.RootsOfUnityPowerTransitionNaturality
import Mathlib.CategoryTheory.Category.Preorder

/-! The coherent prime-power diagram and its natural downward power morphism in internal group sheaves. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- Literal root inclusions are identities at equal exponents. -/
theorem rootsUnityInclusionOver_refl (a : ℕ) [NeZero a] :
    rootsUnityInclusionOver R (dvd_refl a) = 𝟙 (rootsUnityCommGroupScheme R a).overObj := by
  let Y := (rootsUnityCommGroupScheme R a).overObj
  apply (rootsUnitySchemePointEquiv R a Y).injective
  apply rootsOfUnity.coe_injective
  dsimp only
  have h := rootsUnityInclusion_point_value R (dvd_refl a) Y (𝟙 Y)
  rw [Category.id_comp] at h
  exact h

/-- Literal root inclusions compose without changing coordinates. -/
theorem rootsUnityInclusionOver_trans {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (hab : a ∣ b) (hbc : b ∣ c) :
    rootsUnityInclusionOver R hab ≫ rootsUnityInclusionOver R hbc =
      rootsUnityInclusionOver R (hab.trans hbc) := by
  let Y := (rootsUnityCommGroupScheme R a).overObj
  apply (rootsUnitySchemePointEquiv R c Y).injective
  apply rootsOfUnity.coe_injective
  dsimp only
  rw [rootsUnityInclusion_point_value]
  have h₁ := rootsUnityInclusion_point_value R hab Y (𝟙 Y)
  have h₂ := rootsUnityInclusion_point_value R (hab.trans hbc) Y (𝟙 Y)
  rw [Category.id_comp] at h₁ h₂
  exact h₁.trans h₂.symm

/-- Bundle each actual divisibility inclusion with its already derived group compatibility. -/
def rootsUnityOriginalGroupInclusion {a b : ℕ} [NeZero a] [NeZero b] (hab : a ∣ b) :
    rootsUnityOriginalCommGrp R a ⟶ rootsUnityOriginalCommGrp R b := by
  letI := rootsUnityInclusionOver_isMonHom R hab
  exact InducedCategory.homMk (Grp.homMk (rootsUnityInclusionOver R hab))

/-- All stages and all transition maps are fixed by the literal roots-of-unity construction. -/
def rootsUnityOriginalPrimePowerDiagram (p : ℕ) [NeZero p] :
    ℕ ⥤ CommGrp (Over (Spec (CommRingCat.of R))) where
  obj r := rootsUnityOriginalCommGrp R (p ^ r)
  map f := rootsUnityOriginalGroupInclusion R (Nat.pow_dvd_pow p (leOfHom f))
  map_id r := by
    apply CommGrp.hom_ext
    exact rootsUnityInclusionOver_refl R (p ^ r)
  map_comp f g := by
    apply CommGrp.hom_ext
    exact (rootsUnityInclusionOver_trans R
      (Nat.pow_dvd_pow p (leOfHom f)) (Nat.pow_dvd_pow p (leOfHom g))).symm

/-- Adjacent arrows are exactly the transitions stored in the existing finite-stage tower. -/
theorem rootsUnityOriginalPrimePowerDiagram_transition (p : ℕ) [NeZero p] (r : ℕ) :
    (CommGrp.forget _).map ((rootsUnityOriginalPrimePowerDiagram R p).map (homOfLE r.le_succ)) =
      rootsUnityPrimePowerTower_transitionOver R p r := rfl

/-- The successor reindexing of the existing natural-number category. -/
def rootsUnityNatSuccessor : ℕ ⥤ ℕ :=
  (show Monotone (fun r : ℕ => r + 1) from fun _ _ h => Nat.succ_le_succ h).functor

/-- Downward maps commute with every transition, not just adjacent ones. -/
theorem rootsUnityPrimePowerDown_naturality (p : ℕ) [NeZero p] {r s : ℕ} (hrs : r ≤ s) :
    rootsUnityInclusionOver R (Nat.pow_dvd_pow p (Nat.succ_le_succ hrs)) ≫
        rootsUnityPrimePowerDown R p s =
      rootsUnityPrimePowerDown R p r ≫ rootsUnityInclusionOver R (Nat.pow_dvd_pow p hrs) := by
  let Y := (rootsUnityCommGroupScheme R (p ^ (r + 1))).overObj
  apply (rootsUnitySchemePointEquiv R (p ^ s) Y).injective
  apply rootsOfUnity.coe_injective
  dsimp only
  rw [rootsUnityPrimePowerDown_point_value, rootsUnityInclusion_point_value]
  have h₁ := rootsUnityInclusion_point_value R
    (Nat.pow_dvd_pow p (Nat.succ_le_succ hrs)) Y (𝟙 Y)
  rw [Category.id_comp] at h₁
  rw [h₁]
  have h₂ := rootsUnityPrimePowerDown_point_value R p r Y (𝟙 Y)
  rw [Category.id_comp] at h₂
  exact h₂.symm

/-- The literal downward maps form a natural transformation of the original group diagrams. -/
def rootsUnityOriginalPrimePowerDown (p : ℕ) [NeZero p] :
    rootsUnityNatSuccessor ⋙ rootsUnityOriginalPrimePowerDiagram R p ⟶
      rootsUnityOriginalPrimePowerDiagram R p where
  app r := by
    letI := rootsUnityPrimePowerDown_isMonHom R p r
    exact InducedCategory.homMk (Grp.homMk (rootsUnityPrimePowerDown R p r))
  naturality := by
    intro X Y f
    apply CommGrp.hom_ext
    exact rootsUnityPrimePowerDown_naturality R p (leOfHom f)

/-- The same fixed diagram in internal commutative groups on the unchanged Type-sheaf site. -/
def rootsUnityPrimePowerSheafDiagram (p : ℕ) [NeZero p] :
    ℕ ⥤ CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) :=
  rootsUnityOriginalPrimePowerDiagram R p ⋙ rootsUnityCommGroupSheafFunctor R

/-- Its stage is exactly the existing sheafified roots-of-unity group. -/
theorem rootsUnityPrimePowerSheafDiagram_obj (p : ℕ) [NeZero p] (r : ℕ) :
    (rootsUnityPrimePowerSheafDiagram R p).obj r = rootsUnityCommGroupSheaf R (p ^ r) := rfl

/-- Every diagram arrow is the same left-exact image of the literal divisibility inclusion. -/
theorem rootsUnityPrimePowerSheafDiagram_map (p : ℕ) [NeZero p] {r s : ℕ} (hrs : r ≤ s) :
    (CommGrp.forget _).map ((rootsUnityPrimePowerSheafDiagram R p).map (homOfLE hrs)) =
      (rootsUnityLeftExactSheafification R).1.map
        (rootsUnityInclusionOver R (Nat.pow_dvd_pow p hrs)) := rfl

/-- Sheafification carries the actual natural downward power maps, with no new choices. -/
def rootsUnityPrimePowerSheafDown (p : ℕ) [NeZero p] :
    rootsUnityNatSuccessor ⋙ rootsUnityPrimePowerSheafDiagram R p ⟶
      rootsUnityPrimePowerSheafDiagram R p :=
  Functor.whiskerRight (rootsUnityOriginalPrimePowerDown R p) (rootsUnityCommGroupSheafFunctor R)

/-- The component is literally the image of the stored downward tower map. -/
theorem rootsUnityPrimePowerSheafDown_app (p : ℕ) [NeZero p] (r : ℕ) :
    (CommGrp.forget _).map ((rootsUnityPrimePowerSheafDown R p).app r) =
      (rootsUnityLeftExactSheafification R).1.map (rootsUnityPrimePowerDown R p r) := rfl
end VasiuICM
