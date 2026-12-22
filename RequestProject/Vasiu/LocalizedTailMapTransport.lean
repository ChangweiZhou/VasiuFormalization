import RequestProject.Vasiu.ActualLocalizedBaseChangeSquares

/-! A thin two-square adapter: maps descended over the original stage are
read on the genuine localized pullback, with both ground and full readbacks. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D C LF LS KF KS X Y : Scheme}
variable (u : C ⟶ D) (cF : LF ⟶ D) (cS : LS ⟶ D)
  (aF : KF ⟶ LF) (bF : KF ⟶ C) (aS : KS ⟶ LS) (bS : KS ⟶ C)
  (HF : IsPullback aF bF cF u) (HS : IsPullback aS bS cS u)
  (t : KF ⟶ KS) (r : LF ⟶ LS)
  (ht : t ≫ bS = bF) (ha : t ≫ aS = aF ≫ r)
  (p : X ⟶ C)

/-- Canonical map between the genuine localized base changes. -/
def localizedTailPullbackMap : pullback p bF ⟶ pullback p bS :=
  pullback.map p bF p bS (𝟙 X) t (𝟙 C) (by simp) (by simpa using! ht.symm)

include ha in
/-- Naturality against any original-tail projection retaining its two legs. -/
theorem localizedTailComparison_naturality
    (P : pullback (p ≫ u) cF ⟶ pullback (p ≫ u) cS)
    (hPfst : P ≫ pullback.fst _ _ = pullback.fst _ _)
    (hPsnd : P ≫ pullback.snd _ _ = pullback.snd _ _ ≫ r) :
    (localizedObjectBaseChangeIso aF bF cF u HF p).hom ≫ P =
      localizedTailPullbackMap bF bS t ht p ≫
        (localizedObjectBaseChangeIso aS bS cS u HS p).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, hPfst, localizedObjectBaseChangeIso_fst,
      localizedObjectBaseChangeIso_fst_assoc, localizedTailPullbackMap,
      pullback.map, pullback.lift_fst, Category.comp_id]
  · simp only [Category.assoc, hPsnd, localizedObjectBaseChangeIso_snd_assoc,
      localizedObjectBaseChangeIso_snd, localizedTailPullbackMap,
      pullback.map, pullback.lift_snd, pullback.lift_snd_assoc]
    simp only [← Category.assoc, ha, Category.assoc]

/-- Upgrade an original-stage fixed-target map, leaving the target unchanged. -/
def localizedTailFixedMap (g : pullback (p ≫ u) cS ⟶ Y) : pullback p bS ⟶ Y :=
  (localizedObjectBaseChangeIso aS bS cS u HS p).hom ≫ g

theorem localizedTailFixedMap_over (q : Y ⟶ C)
    (g : pullback (p ≫ u) cS ⟶ Y)
    (hg : g ≫ q = pullback.fst _ _ ≫ p) :
    localizedTailFixedMap u cS aS bS HS p g ≫ q = pullback.fst p bS ≫ p := by
  simp only [localizedTailFixedMap, Category.assoc, hg,
    localizedObjectBaseChangeIso_fst_assoc]

include ha in
/-- Exact full readback after transport; no new equality premise on the local map. -/
theorem localizedTailFixedMap_full_readback
    (P : pullback (p ≫ u) cF ⟶ pullback (p ≫ u) cS)
    (hPfst : P ≫ pullback.fst _ _ = pullback.fst _ _)
    (hPsnd : P ≫ pullback.snd _ _ = pullback.snd _ _ ≫ r)
    (g : pullback (p ≫ u) cS ⟶ Y) (f : pullback p bF ⟶ Y)
    (hread : (localizedObjectBaseChangeIso aF bF cF u HF p).hom ≫ P ≫ g = f) :
    localizedTailPullbackMap bF bS t ht p ≫
      localizedTailFixedMap u cS aS bS HS p g = f := by
  rw [localizedTailFixedMap, ← Category.assoc,
    ← localizedTailComparison_naturality u cF cS aF bF aS bS HF HS t r ht ha p P hPfst hPsnd]
  simpa only [Category.assoc] using! hread

end VasiuICM
#print axioms VasiuICM.localizedTailComparison_naturality
#print axioms VasiuICM.localizedTailFixedMap_over
#print axioms VasiuICM.localizedTailFixedMap_full_readback
