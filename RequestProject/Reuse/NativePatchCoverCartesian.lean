import Mathlib.AlgebraicGeometry.Pullbacks
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {Z Ba S : Scheme} (U : Z.OpenCover) (a : U.I₀)
  (pa : U.X a ⟶ Ba) (p : Z ⟶ S) (ka : Ba ⟶ S)
  (N : U.I₀ → Scheme) (f : ∀ b, N b ⟶ U.X a) (g : ∀ b, N b ⟶ U.X b)
  (hn : ∀ b, IsPullback (f b) (g b) (U.f a) (U.f b))
  (hl : ∀ b, IsPullback (g b) (f b ≫ pa) (U.f b ≫ p) ka)
include hn hl
 theorem nativePatchCoverCartesian : IsPullback (U.f a) pa p ka := by
  apply Scheme.isPullback_of_openCover (U.f a) pa p ka U
  intro b
  change IsPullback (pullback.snd (U.f a) (U.f b))
    (pullback.fst (U.f a) (U.f b) ≫ pa) (U.f b ≫ p) ka
  exact (hl b).of_iso (hn b).isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using! (hn b).isoPullback_hom_snd.symm)
    (by simp only [Iso.refl_hom, Category.comp_id, ← Category.assoc,
      (hn b).isoPullback_hom_fst])
    (by simp) (by simp)
end VasiuICM
