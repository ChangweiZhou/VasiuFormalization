import RequestProject.Vasiu.SurjectiveDominantSchemeHomEpi
import RequestProject.Verified.FpqcMorphismDescentGeneral

/-! Glue supplied local descents along a surjective,
quasi-compact, schematically dominant map. Flatness of q and separatedness
of the target are NOT premises. Only open-immersion base changes are used;
these are flat and hence preserve schematic dominance. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe u v

 theorem exists_descent_of_openLocal_descents
    {Y' Y Z : Scheme.{u}} (q : Y' ⟶ Y)
    [Surjective q] [QuasiCompact q] [IsSchemeTheoreticallyDominant q]
    (g : Y' ⟶ Z) {ι : Type v} (U : ι → Y.Opens)
    (hcover : TopologicalSpace.IsOpenCover U)
    (hlocal : ∀ i, ∃ fi : (U i : Scheme.{u}) ⟶ Z,
      (q ∣_ U i) ≫ fi = (q ⁻¹ᵁ U i).ι ≫ g) :
    ∃ f : Y ⟶ Z, q ≫ f = g := by
  choose fi hfi using hlocal
  set 𝒰 := Y.openCoverOfIsOpenCover U hcover with h𝒰
  -- the local descents agree on overlaps
  have hcompat : ∀ i j, pullback.fst (U i).ι (U j).ι ≫ fi i =
      pullback.snd (U i).ι (U j).ι ≫ fi j := by
    intro i j
    haveI : QuasiCompact (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) :=
      MorphismProperty.pullback_snd _ _ ‹_›
    haveI : IsSchemeTheoreticallyDominant
        (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) := inferInstance
    haveI : Surjective (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) :=
      MorphismProperty.pullback_snd _ _ ‹_›
    letI : Epi (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) :=
      surjectiveDominantSchemeHom_epi _
    apply (cancel_epi (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι))).mp
    have hPi : (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
          pullback.fst (U i).ι (U j).ι) ≫ (U i).ι =
        pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫ q := by
      rw [Category.assoc]; exact pullback.condition.symm
    have hPj : (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
          pullback.snd (U i).ι (U j).ι) ≫ (U j).ι =
        pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫ q := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      exact hPi
    have hi := (isPullback_morphismRestrict q (U i)).lift_fst
      (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
        pullback.fst (U i).ι (U j).ι)
      (pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) hPi
    have hi' := (isPullback_morphismRestrict q (U i)).lift_snd
      (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
        pullback.fst (U i).ι (U j).ι)
      (pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) hPi
    have hj := (isPullback_morphismRestrict q (U j)).lift_fst
      (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
        pullback.snd (U i).ι (U j).ι)
      (pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) hPj
    have hj' := (isPullback_morphismRestrict q (U j)).lift_snd
      (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
        pullback.snd (U i).ι (U j).ι)
      (pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) hPj
    calc pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
          pullback.fst (U i).ι (U j).ι ≫ fi i
        = pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫ g := by
          rw [← Category.assoc, ← hi, Category.assoc, hfi i, ← Category.assoc, hi']
      _ = pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
          pullback.snd (U i).ι (U j).ι ≫ fi j := by
          rw [← Category.assoc, ← hj, Category.assoc, hfi j, ← Category.assoc, hj']
  refine ⟨𝒰.glueMorphisms fi hcompat, ?_⟩
  refine (Precoverage.ZeroHypercover.pullback₁ q 𝒰).hom_ext (fun i => ?_)
  show pullback.fst q (U i).ι ≫ q ≫ 𝒰.glueMorphisms fi hcompat = pullback.fst q (U i).ι ≫ g
  have hcond : pullback.snd q (U i).ι ≫ (U i).ι = pullback.fst q (U i).ι ≫ q :=
    pullback.condition.symm
  have h1 := (isPullback_morphismRestrict q (U i)).lift_fst
    (pullback.snd q (U i).ι) (pullback.fst q (U i).ι) hcond
  have h2 := (isPullback_morphismRestrict q (U i)).lift_snd
    (pullback.snd q (U i).ι) (pullback.fst q (U i).ι) hcond
  have hglue : (U i).ι ≫ 𝒰.glueMorphisms fi hcompat = fi i :=
    𝒰.ι_glueMorphisms fi hcompat i
  rw [← Category.assoc, ← hcond, Category.assoc, hglue, ← h1, Category.assoc,
    hfi i, ← Category.assoc, h2]

 theorem unique_descent_of_openLocal_descents
    {Y' Y Z : Scheme.{u}} (q : Y' ⟶ Y)
    [Surjective q] [QuasiCompact q] [IsSchemeTheoreticallyDominant q]
    (g : Y' ⟶ Z) {ι : Type v} (U : ι → Y.Opens)
    (hcover : TopologicalSpace.IsOpenCover U)
    (hlocal : ∀ i, ∃ fi : (U i : Scheme.{u}) ⟶ Z,
      (q ∣_ U i) ≫ fi = (q ⁻¹ᵁ U i).ι ≫ g) :
    ∃! f : Y ⟶ Z, q ≫ f = g := by
  obtain ⟨f, hf⟩ := exists_descent_of_openLocal_descents q g U hcover hlocal
  refine ⟨f, hf, ?_⟩
  intro f' hf'
  exact surjectiveDominantSchemeHom_hom_ext q f' f (hf'.trans hf.symm)

end VasiuICM
#print axioms VasiuICM.exists_descent_of_openLocal_descents
#print axioms VasiuICM.unique_descent_of_openLocal_descents
