import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! Transport modeled triple intersections to the literal pullback domains
required by native GlueData. This does not assert a gluing datum exists:
its open-immersion and finite-diagram premises remain separate producers. -/
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {ι : Type w} (U : ι → C) (V : ι → ι → C)
variable (f : ∀ i j, V i j ⟶ U i)
variable (T : ι → ι → ι → C)
variable (a : ∀ i j k, T i j k ⟶ V i j)
variable (b : ∀ i j k, T i j k ⟶ V i k)
variable (H : ∀ i j k, IsPullback (a i j k) (b i j k) (f i j) (f i k))
variable (e : ∀ i j k, T i j k ≅ T j k i)

/-- The literal domain conversion for native GlueData.t'. -/
def glueTriplePullbackMap (i j k : ι) :
    pullback (f i j) (f i k) ⟶ pullback (f j k) (f j i) :=
  (H i j k).isoPullback.inv ≫ (e i j k).hom ≫ (H j k i).isoPullback.hom

/-- A modeled triple leg equation becomes the exact native t_fac equation. -/
theorem glueTriplePullbackMap_fac (t : ∀ i j, V i j ⟶ V j i)
    (he : ∀ i j k, (e i j k).hom ≫ b j k i = a i j k ≫ t i j)
    (i j k : ι) :
    glueTriplePullbackMap U V f T a b H e i j k ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ t i j := by
  simp only [glueTriplePullbackMap,Category.assoc,IsPullback.isoPullback_hom_snd]
  rw [he]
  simp

/-- The proved modeled triple cocycle survives all pullback-domain transports.
No source-cover substitute is used for this native gluing equation. -/
theorem glueTriplePullbackMap_cocycle
    (he : ∀ i j k, (e i j k).hom ≫ (e j k i).hom ≫ (e k i j).hom = 𝟙 _)
    (i j k : ι) :
    glueTriplePullbackMap U V f T a b H e i j k ≫
      glueTriplePullbackMap U V f T a b H e j k i ≫
      glueTriplePullbackMap U V f T a b H e k i j = 𝟙 _ := by
  calc
    _ = (H i j k).isoPullback.inv ≫
        ((e i j k).hom ≫ (e j k i).hom ≫ (e k i j).hom) ≫
        (H i j k).isoPullback.hom := by simp [glueTriplePullbackMap,Category.assoc]
    _ = 𝟙 _ := by rw [he]; simp

end VasiuICM
#print axioms VasiuICM.glueTriplePullbackMap_fac
#print axioms VasiuICM.glueTriplePullbackMap_cocycle
