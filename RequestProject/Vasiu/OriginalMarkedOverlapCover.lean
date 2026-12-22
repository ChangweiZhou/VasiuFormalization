import RequestProject.Vasiu.OriginalMarkedSpectralCover
import RequestProject.Vasiu.SpectralOverlapCoefficientMaps
import RequestProject.Vasiu.OriginalNativeMarkedOverlapEquivalence

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original intrinsic marked abelian curve produces spectral local models
and actual overlap restrictions with admissible equivalence. No cover, local
model, overlap iso, or admissible coordinate change is supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree

 theorem exists_marked_spectral_overlap_data
    {R : Type u} [CommRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom)
    (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
    (h3 : IsUnit (3 : R)) :
    ∃ 𝒰 : Scheme.AffineOpenCover.{u} (Spec (.of R)),
      ∃ M : ∀ i : 𝒰.I₀, MarkedPresentation (𝒰.X i),
      ∃ e : ∀ i : 𝒰.I₀, (A.baseChange (𝒰.f i)).carrier ≅ projectiveScheme (M i).curve,
        (∀ i, (e i).hom ≫ structureMorphism (M i).curve = (A.baseChange (𝒰.f i)).hom) ∧
        (∀ i, (A.baseChange (𝒰.f i)).one ≫ (e i).hom = yOriginSection (M i).curve) ∧
        (∀ i, sectionBaseChangeLift A.hom P.1 P.2 (𝒰.f i) ≫ (e i).hom = (M i).firstSection) ∧
        (∀ i, sectionBaseChangeLift A.hom Q.1 Q.2 (𝒰.f i) ≫ (e i).hom = (M i).secondSection) ∧
        ∃ 𝒱 : ∀ i j : 𝒰.I₀, Scheme.AffineOpenCover.{u} (pullback (𝒰.f i) (𝒰.f j)),
        ∃ l : ∀ (i j : 𝒰.I₀) (k : (𝒱 i j).I₀), (𝒰.X i) →+* ((𝒱 i j).X k),
        ∃ r : ∀ (i j : 𝒰.I₀) (k : (𝒱 i j).I₀), (𝒰.X j) →+* ((𝒱 i j).X k),
          (∀ i j k, Spec.map (CommRingCat.ofHom (l i j k)) =
            (𝒱 i j).f k ≫ pullback.fst (𝒰.f i) (𝒰.f j)) ∧
          (∀ i j k, Spec.map (CommRingCat.ofHom (r i j k)) =
            (𝒱 i j).f k ≫ pullback.snd (𝒰.f i) (𝒰.f j)) ∧
          (∀ i j k, MarkedPresentation.IsEquivalent
            ((M i).map (l i j k)) ((M j).map (r i j k))) := by
  classical
  obtain ⟨𝒰,M,e,he,hO,hP,hQ⟩ := A.exists_marked_spectral_affineOpenCover P Q hb h3
  let 𝒱 := fun i j : 𝒰.I₀ => (pullback (𝒰.f i) (𝒰.f j)).affineOpenCover
  have hmaps (i j : 𝒰.I₀) (k : (𝒱 i j).I₀) :=
    exists_spectralOverlap_coefficientMaps (𝒰.f i) (𝒰.f j) ((𝒱 i j).f k)
  choose l r hl hr hbase using hmaps
  refine ⟨𝒰,M,e,he,hO,hP,hQ,𝒱,l,r,hl,hr,?_⟩
  intro i j k
  exact A.originalNativeMarkedOverlap_isEquivalent
    (𝒰.f i) (𝒰.f j) (M i) (M j) (e i) (e j) (he i) (he j) (hO i) (hO j)
    P.1 Q.1 P.2 Q.2 (hP i) (hP j) (hQ i) (hQ j) (l i j k) (r i j k) (hbase i j k)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_marked_spectral_overlap_data
