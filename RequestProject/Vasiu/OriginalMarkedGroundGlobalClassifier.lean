import RequestProject.Vasiu.OriginalMarkedOverlapCover
import RequestProject.Vasiu.SpectralOverBaseAlgebraMaps
import RequestProject.Vasiu.StandardModularLevelThreeLocalClassifyingGluing

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual original marked abelian curve produces its own global classifier.
The universe-zero scope is that of the existing classifier-gluing consumer.
No local equations, overlaps, equivalences, or classifier map are premises. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree

theorem exists_originalMarked_groundGlobalClassifier
    (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
    (A : AbelianSchemeCore (Spec (.of T))) [SmoothOfRelativeDimension 1 A.hom]
    (P Q : SchemeHomOver (𝟙 (Spec (.of T))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (h3 : IsUnit (3 : T)) :
    ∃ 𝒰 : Scheme.AffineOpenCover.{0} (Spec (.of T)),
      ∃ M : ∀ i : 𝒰.I₀, MarkedPresentation (𝒰.X i),
      ∃ e : ∀ i : 𝒰.I₀, (A.baseChange (𝒰.f i)).carrier ≅ projectiveScheme (M i).curve,
        (∀ i, (e i).hom ≫ structureMorphism (M i).curve = (A.baseChange (𝒰.f i)).hom) ∧
        (∀ i, (A.baseChange (𝒰.f i)).one ≫ (e i).hom = yOriginSection (M i).curve) ∧
        (∀ i, sectionBaseChangeLift A.hom P.1 P.2 (𝒰.f i) ≫ (e i).hom = (M i).firstSection) ∧
        (∀ i, sectionBaseChangeLift A.hom Q.1 Q.2 (𝒰.f i) ≫ (e i).hom = (M i).secondSection) ∧
        letI : ∀ i, Algebra R (𝒰.X i) := fun i => spectralStructureAlgebra (𝒰.f i ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)))
        ∃! F : Spec (.of T) ⟶ Spec (.of (CoordinateRing R)),
          (∀ i, 𝒰.f i ≫ F = markedClassifierMorphism R (M i)) ∧
          F ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
  classical
  obtain ⟨𝒰,M,e,he,hO,hP,hQ,𝒱,l,r,hl,hr,hEquiv⟩ :=
    A.exists_marked_spectral_overlap_data P Q hb h3
  letI : ∀ i, Algebra R (𝒰.X i) := fun i => spectralStructureAlgebra (𝒰.f i ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)))
  let s : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let b := fun (i j : 𝒰.I₀) (k : (𝒱 i j).I₀) =>
    (𝒱 i j).f k ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ s
  letI : ∀ (i j : 𝒰.I₀) (k : (𝒱 i j).I₀), Algebra R ((𝒱 i j).X k) :=
    fun i j k => spectralStructureAlgebra (b i j k)
  have hleft (i j : 𝒰.I₀) (k : (𝒱 i j).I₀) :
      Spec.map (CommRingCat.ofHom (l i j k)) ≫ (𝒰.f i ≫ s) = b i j k := by
    rw [hl]
    exact Category.assoc _ _ _
  have hright (i j : 𝒰.I₀) (k : (𝒱 i j).I₀) :
      Spec.map (CommRingCat.ofHom (r i j k)) ≫ (𝒰.f j ≫ s) = b i j k := by
    have h := congrArg (fun z => (𝒱 i j).f k ≫ z ≫ s)
      (pullback.condition (f := 𝒰.f i) (g := 𝒰.f j)).symm
    simpa only [hr,Category.assoc,b] using! h
  let lA := fun i j k => spectralOverAlgHom (𝒰.f i ≫ s) (b i j k) (l i j k) (hleft i j k)
  let rA := fun i j k => spectralOverAlgHom (𝒰.f j ≫ s) (b i j k) (r i j k) (hright i j k)
  have hlA : ∀ i j k, Spec.map (CommRingCat.ofHom (lA i j k).toRingHom) =
      (𝒱 i j).f k ≫ pullback.fst (𝒰.f i) (𝒰.f j) := hl
  have hrA : ∀ i j k, Spec.map (CommRingCat.ofHom (rA i j k).toRingHom) =
      (𝒱 i j).f k ≫ pullback.snd (𝒰.f i) (𝒰.f j) := hr
  have hEqA : ∀ i j k, MarkedPresentation.IsEquivalent
      ((M i).map (lA i j k).toRingHom) ((M j).map (rA i j k).toRingHom) := hEquiv
  let F := localMarkedClassifier R 𝒰 M 𝒱 lA rA hlA hrA hEqA
  have hF : ∀ i, 𝒰.f i ≫ F = markedClassifierMorphism R (M i) :=
    localMarkedClassifier_restrict R 𝒰 M 𝒱 lA rA hlA hrA hEqA
  have hs (i : 𝒰.I₀) : 𝒰.f i ≫ s =
      Spec.map (CommRingCat.ofHom (algebraMap R (𝒰.X i))) := by
    change 𝒰.f i ≫ s = Spec.map (Spec.preimage (𝒰.f i ≫ s))
    exact (Spec.map_preimage (𝒰.f i ≫ s)).symm
  have hover := localMarkedClassifier_over R 𝒰 M 𝒱 lA rA hlA hrA hEqA s hs
  refine ⟨𝒰,M,e,he,hO,hP,hQ,F,⟨hF,hover⟩,?_⟩
  intro G hG
  apply 𝒰.openCover.hom_ext
  intro i
  exact (hG.1 i).trans (hF i).symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_originalMarked_groundGlobalClassifier
