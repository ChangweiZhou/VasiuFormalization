import RequestProject.Reuse.AtPrimeNativeGlobalSpecRange
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]

theorem atPrimeNativeGlobalSpec_isPullback :
    let A := CommRingCat.of (Localization.AtPrime q)
    IsPullback D.toSpecΓ g
      (nativeGlobalSpecMap A (g ≫ (pairOpen A x y).ι)) (pairOpen A x y).ι := by
  let A := CommRingCat.of (Localization.AtPrime q)
  letI := finitePairSource_quasiAffine A x y g
  exact (IsOpenImmersion.isPullback g D.toSpecΓ (pairOpen A x y).ι
    (nativeGlobalSpecMap A (g ≫ (pairOpen A x y).ι))
    (nativeGlobalToSpec_over A (g ≫ (pairOpen A x y).ι))
    (by rw [Scheme.Opens.opensRange_ι]; exact (atPrimeNativeGlobalSpec_range R q x y g).symm)).flip

/-- The original finite D is precisely the open restriction of its native global Spec model. -/
def atPrimeNativeGlobalSpecComparison :
    let A := CommRingCat.of (Localization.AtPrime q)
    D ≅ pullback (nativeGlobalSpecMap A (g ≫ (pairOpen A x y).ι)) (pairOpen A x y).ι :=
  (atPrimeNativeGlobalSpec_isPullback R q x y g).isoPullback

theorem atPrimeNativeGlobalSpecComparison_fst :
    (atPrimeNativeGlobalSpecComparison R q x y g).hom ≫ pullback.fst _ _ = D.toSpecΓ :=
  (atPrimeNativeGlobalSpec_isPullback R q x y g).isoPullback_hom_fst

theorem atPrimeNativeGlobalSpecComparison_snd :
    (atPrimeNativeGlobalSpecComparison R q x y g).hom ≫ pullback.snd _ _ = g :=
  (atPrimeNativeGlobalSpec_isPullback R q x y g).isoPullback_hom_snd
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGlobalSpec_isPullback
#print axioms VasiuICM.atPrimeNativeGlobalSpecComparison
#print axioms VasiuICM.atPrimeNativeGlobalSpecComparison_fst
#print axioms VasiuICM.atPrimeNativeGlobalSpecComparison_snd
