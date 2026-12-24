import RequestProject.Vasiu.IntrinsicBasisCyclicTranslation
import RequestProject.Vasiu.NativeGroupTranslationComposition

/-! Actual cyclic group action by native translations of the first generator. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable (n : ℕ) [NeZero n]
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (hP : (schemeHomOverToOverHom P)^n=1)
variable (hQ : (schemeHomOverToOverHom Q)^n=1)

theorem cyclicBasisTranslation_zero :
    (G.cyclicBasisTranslation n P Q hP hQ 0).hom = 𝟙 _ := by
  let F := G.drinfeldIndexHom (𝟙 _) P Q hP hQ
  have hz : F (Multiplicative.ofAdd (0,0)) = 1 := F.map_one
  have hh := congrArg (fun f : G.overObj ⟶ G.overObj => f.left)
    (native_mulRight_hom_one (G := G.overObj))
  change (GrpObj.mulRight
    (schemeHomOverToOverHom (overHomToSchemeHomOver
      (F (Multiplicative.ofAdd (0,0)))))).hom.left = 𝟙 _
  rw [schemeHomOverToOverHom_overHomToSchemeHomOver, hz]
  exact hh

@[reassoc] theorem cyclicBasisTranslation_comp (a b : ZMod n) :
    (G.cyclicBasisTranslation n P Q hP hQ a).hom ≫
      (G.cyclicBasisTranslation n P Q hP hQ b).hom =
        (G.cyclicBasisTranslation n P Q hP hQ (a+b)).hom := by
  let F := G.drinfeldIndexHom (𝟙 _) P Q hP hQ
  have hm : F (Multiplicative.ofAdd (a,0)) * F (Multiplicative.ofAdd (b,0)) =
      F (Multiplicative.ofAdd (a+b,0)) := by
    rw [← map_mul]
    congr 1
    change (a,(0 : ZMod n)) + (b,0) = (a+b,0)
    exact Prod.ext rfl (zero_add 0)
  have hh := congrArg (fun f : G.overObj ⟶ G.overObj => f.left)
    (native_mulRight_hom_mul (F (Multiplicative.ofAdd (a,0)))
      (F (Multiplicative.ofAdd (b,0))))
  rw [hm] at hh
  simpa only [cyclicBasisTranslation, sectionTranslationIso,
    schemeHomOverToOverHom_overHomToSchemeHomOver] using! hh

def cyclicBasisTranslationAction : Multiplicative (ZMod n) →* Aut G.carrier where
  toFun c := Aut.of (G.cyclicBasisTranslation n P Q hP hQ c.toAdd)
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    exact G.cyclicBasisTranslation_zero n P Q hP hQ
  map_mul' a b := by
    apply Aut.ext
    apply Iso.ext
    change (G.cyclicBasisTranslation n P Q hP hQ (a.toAdd+b.toAdd)).hom =
      (G.cyclicBasisTranslation n P Q hP hQ b.toAdd).hom ≫
        (G.cyclicBasisTranslation n P Q hP hQ a.toAdd).hom
    rw [G.cyclicBasisTranslation_comp, add_comm]

#print axioms cyclicBasisTranslationAction
end VasiuICM.CommGroupSchemeOver
