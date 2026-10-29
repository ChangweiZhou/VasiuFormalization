import RequestProject.Vasiu.SourceChartOverlapDirectCover
import RequestProject.Vasiu.OriginalMarkedCartesianOverlap
import Mathlib.AlgebraicGeometry.Cover.Open

/-! Actual local marked Cartesian family maps automatically satisfy the
compatibility required by scheme gluing. The test cover and ring maps on
base overlaps are produced here, not supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic

theorem markedCartesianLocalMaps_compatible
    {R : Type u} [CommRing R] {X S : Scheme.{u}}
    (p : X ⟶ S) (M : MarkedPresentation R) (F : S ⟶ Spec (.of R))
    (C : S.OpenCover) (f : ∀ i : C.I₀, pullback p (C.f i) ⟶ projectiveScheme M.curve)
    (H : ∀ i, IsPullback (f i) (pullback.snd p (C.f i)) (structureMorphism M.curve) (C.f i ≫ F))
    (s0 s1 s2 : S ⟶ X)
    (hs0 : s0 ≫ p = 𝟙 _) (hs1 : s1 ≫ p = 𝟙 _) (hs2 : s2 ≫ p = 𝟙 _)
    (h0 : ∀ i, sectionBaseChangeLift p s0 hs0 (C.f i) ≫ f i = (C.f i ≫ F) ≫ yOriginSection M.curve)
    (h1 : ∀ i, sectionBaseChangeLift p s1 hs1 (C.f i) ≫ f i = (C.f i ≫ F) ≫ M.firstSection)
    (h2 : ∀ i, sectionBaseChangeLift p s2 hs2 (C.f i) ≫ f i = (C.f i ≫ F) ≫ M.secondSection) :
    ∀ i j, pullback.fst (pullback.fst p (C.f i)) (pullback.fst p (C.f j)) ≫ f i =
      pullback.snd (pullback.fst p (C.f i)) (pullback.fst p (C.f j)) ≫ f j := by
  intro i j
  let V := (pullback (C.f i) (C.f j)).affineOpenCover
  have hbase (k : V.I₀) : (V.f k ≫ pullback.fst (C.f i) (C.f j)) ≫ C.f i =
      (V.f k ≫ pullback.snd (C.f i) (C.f j)) ≫ C.f j := by
    simp only [Category.assoc,pullback.condition]
  apply sourceChartOverlap_hom_ext_of_direct_cover p (C.f i) (C.f j)
    V.openCover (f i) (f j) hbase
  intro k
  obtain ⟨rho,hrho⟩ := Spec.map_surjective
    ((V.f k ≫ pullback.fst (C.f i) (C.f j)) ≫ (C.f i ≫ F))
  have hr : (V.f k ≫ pullback.snd (C.f i) (C.f j)) ≫ (C.f j ≫ F) = Spec.map rho := by
    calc
      _ = ((V.f k ≫ pullback.snd (C.f i) (C.f j)) ≫ C.f j) ≫ F := (Category.assoc _ _ _).symm
      _ = ((V.f k ≫ pullback.fst (C.f i) (C.f j)) ≫ C.f i) ≫ F :=
        congrArg (fun z => z ≫ F) (hbase k).symm
      _ = _ := (Category.assoc _ _ _).trans hrho.symm
  exact originalMarkedCartesian_overlap p (C.f i) (C.f j) M (C.f i ≫ F) (C.f j ≫ F)
    (f i) (f j) (H i) (H j) s0 s1 s2 hs0 hs1 hs2
    (h0 i) (h0 j) (h1 i) (h1 j) (h2 i) (h2 j)
    (V.f k ≫ pullback.fst (C.f i) (C.f j)) (V.f k ≫ pullback.snd (C.f i) (C.f j))
    (hbase k) rho.hom hrho.symm hr

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.markedCartesianLocalMaps_compatible
