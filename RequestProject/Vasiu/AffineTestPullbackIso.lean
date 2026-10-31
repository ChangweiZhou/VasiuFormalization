import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Convert a proved affine-test universal property into the actual scheme
pullback iso. Only the actual pullback's affineness is used. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
variable (f : Spec (.of B) ⟶ Spec (.of C)) (g : Spec (.of D) ⟶ Spec (.of C))
variable (k : Spec (.of A) ⟶ Spec (.of B)) (t : Spec (.of A) ⟶ Spec (.of D))
variable (hk : k ≫ f = t ≫ g)
variable [IsAffine (pullback f g)]
variable (H : ∀ (T : Type) [CommRing T] (u : Spec (.of T) ⟶ Spec (.of B))
    (v : Spec (.of T) ⟶ Spec (.of D)), u ≫ f = v ≫ g →
    ∃! l : Spec (.of T) ⟶ Spec (.of A), l ≫ k = u ∧ l ≫ t = v)

def affineTestPullbackIso : Spec (.of A) ≅ pullback f g := by
  let P := pullback f g
  let e := P.isoSpec
  let w := H (Γ(P, ⊤))
    (e.inv ≫ pullback.fst f g) (e.inv ≫ pullback.snd f g)
    (by rw [Category.assoc, pullback.condition, Category.assoc])
  let l := Classical.choose w
  have hl := (Classical.choose_spec w).1
  let a := pullback.lift k t hk
  let b := e.hom ≫ l
  have hb1 : b ≫ k = pullback.fst f g := by
    dsimp only [b]
    rw [Category.assoc, hl.1, Iso.hom_inv_id_assoc]
  have hb2 : b ≫ t = pullback.snd f g := by
    dsimp only [b]
    rw [Category.assoc, hl.2, Iso.hom_inv_id_assoc]
  refine ⟨a, b, ?_, ?_⟩
  · obtain ⟨z, hz, hu⟩ := H A k t hk
    apply (hu (a ≫ b) ?_).trans (hu (𝟙 _) ?_).symm
    · constructor
      · rw [Category.assoc, hb1, pullback.lift_fst]
      · rw [Category.assoc, hb2, pullback.lift_snd]
    · simp
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hb1, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, hb2, Category.id_comp]

@[reassoc] theorem affineTestPullbackIso_hom_fst :
    (affineTestPullbackIso f g k t hk H).hom ≫ pullback.fst f g = k := by
  simp [affineTestPullbackIso]

@[reassoc] theorem affineTestPullbackIso_hom_snd :
    (affineTestPullbackIso f g k t hk H).hom ≫ pullback.snd f g = t := by
  simp [affineTestPullbackIso]
end VasiuICM
#print axioms VasiuICM.affineTestPullbackIso
#print axioms VasiuICM.affineTestPullbackIso_hom_fst
#print axioms VasiuICM.affineTestPullbackIso_hom_snd
