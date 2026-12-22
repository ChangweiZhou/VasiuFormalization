import RequestProject.Vasiu.IntrinsicBasisCyclicAffineAction
import RequestProject.Vasiu.NativeSchemeTranslationGraphDisjoint

/-! Actual graphs of the restricted translations have pairwise disjoint ranges. -/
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
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable (n : ℕ) [NeZero n] [Etale (G.torsion n).hom]
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (hP : (schemeHomOverToOverHom P)^n=1)
variable (hQ : (schemeHomOverToOverHom Q)^n=1) (b : ZMod n)

def cyclicCosetTranslationGraph (c : ZMod n) :
    (G.cyclicCosetComplement n P Q b).toScheme ⟶
      pullback ((G.cyclicCosetComplement n P Q b).ι ≫ G.hom)
        ((G.cyclicCosetComplement n P Q b).ι ≫ G.hom) :=
  pullback.lift (𝟙 _) (G.cyclicCosetTranslationMap n P Q hP hQ b c)
    (by rw [Category.id_comp, G.cyclicCosetTranslationMap_over])

@[reassoc] theorem cyclicCosetTranslationGraph_fst (c : ZMod n) :
    G.cyclicCosetTranslationGraph n P Q hP hQ b c ≫ pullback.fst _ _ = 𝟙 _ :=
  pullback.lift_fst _ _ _
@[reassoc] theorem cyclicCosetTranslationGraph_snd (c : ZMod n) :
    G.cyclicCosetTranslationGraph n P Q hP hQ b c ≫ pullback.snd _ _ =
      G.cyclicCosetTranslationMap n P Q hP hQ b c := pullback.lift_snd _ _ _

def cyclicCosetProductInclusion :
    pullback ((G.cyclicCosetComplement n P Q b).ι ≫ G.hom)
      ((G.cyclicCosetComplement n P Q b).ι ≫ G.hom) ⟶ pullback G.hom G.hom :=
  pullback.lift (pullback.fst _ _ ≫ (G.cyclicCosetComplement n P Q b).ι)
    (pullback.snd _ _ ≫ (G.cyclicCosetComplement n P Q b).ι)
    (by simpa only [Category.assoc] using! (pullback.condition (f :=
      (G.cyclicCosetComplement n P Q b).ι ≫ G.hom) (g :=
      (G.cyclicCosetComplement n P Q b).ι ≫ G.hom)))

theorem cyclicCosetTranslationGraph_into_ambient (c : ZMod n) :
    G.cyclicCosetTranslationGraph n P Q hP hQ b c ≫
      G.cyclicCosetProductInclusion n P Q b =
    (G.cyclicCosetComplement n P Q b).ι ≫
      G.sectionTranslationGraph (overHomToSchemeHomOver
        (G.drinfeldIndexHom (𝟙 _) P Q hP hQ (Multiplicative.ofAdd (c,0)))) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, cyclicCosetProductInclusion, pullback.lift_fst,
      G.cyclicCosetTranslationGraph_fst_assoc, Category.id_comp,
      G.sectionTranslationGraph_fst, Category.comp_id]
  · simp only [Category.assoc, cyclicCosetProductInclusion, pullback.lift_snd,
      G.cyclicCosetTranslationGraph_snd_assoc, G.sectionTranslationGraph_snd]
    exact G.cyclicCosetTranslationMap_ι n P Q hP hQ b c

theorem cyclicCosetTranslationGraph_pairwise_disjoint
    (hb : G.IsDrinfeldBasisOver n (𝟙 _) P Q) :
    Pairwise fun c d : ZMod n =>
      Disjoint (Set.range (G.cyclicCosetTranslationGraph n P Q hP hQ b c))
        (Set.range (G.cyclicCosetTranslationGraph n P Q hP hQ b d)) := by
  intro c d hcd
  let s (c : ZMod n) := overHomToSchemeHomOver
    (G.drinfeldIndexHom (𝟙 _) P Q hP hQ (Multiplicative.ofAdd (c,0)))
  have hs : Disjoint (Set.range (s c).val) (Set.range (s d).val) := by
    have hidx : DrinfeldIndex.pairEquiv (c,(0 : ZMod n)) ≠
        DrinfeldIndex.pairEquiv (d,0) := by
      intro h
      exact hcd (congrArg Prod.fst (DrinfeldIndex.pairEquiv.injective h))
    simpa only [s, overHomToSchemeHomOver_coe, G.drinfeldIndexHom_left] using!
      hb.section_ranges_disjoint G hidx
  have hd := G.sectionTranslationGraph_ranges_disjoint (s c) (s d) hs
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy
  have hh := congrArg (G.cyclicCosetProductInclusion n P Q b) hxy
  have hcx := congrArg (fun f => f x)
    (G.cyclicCosetTranslationGraph_into_ambient n P Q hP hQ b c)
  have hdy := congrArg (fun f => f y)
    (G.cyclicCosetTranslationGraph_into_ambient n P Q hP hQ b d)
  exact Set.disjoint_iff_forall_ne.mp hd
    (Set.mem_range_self ((G.cyclicCosetComplement n P Q b).ι x))
    (Set.mem_range_self ((G.cyclicCosetComplement n P Q b).ι y))
    (hcx.symm.trans (hh.trans hdy))

#print axioms cyclicCosetTranslationGraph_pairwise_disjoint
end VasiuICM.CommGroupSchemeOver
