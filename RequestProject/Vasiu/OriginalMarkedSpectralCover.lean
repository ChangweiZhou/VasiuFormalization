import RequestProject.Vasiu.OriginalExistsLocalNativeMarkedModel
import RequestProject.Vasiu.OriginalLocalMarkedPresentation
import Mathlib.AlgebraicGeometry.Cover.Open

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual original marked abelian curve produces its own spectral affine
open cover and marked presentations. No charts, presentations, overlap maps,
or finiteness of the cover are supplied. Original identity and both ordered
sections are retained in every comparison. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree
variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
  (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom)
  (hb : A.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
  (h3 : IsUnit (3 : R))

include hb h3 in
theorem exists_marked_spectral_chart (s : Spec (.of R)) :
    ∃ (B : CommRingCat.{u}) (k : Spec B ⟶ Spec (.of R)),
      IsOpenImmersion k ∧ s ∈ Set.range k ∧
      ∃ M : MarkedPresentation B,
        ∃ e : (A.baseChange k).carrier ≅ projectiveScheme M.curve,
          e.hom ≫ structureMorphism M.curve = (A.baseChange k).hom ∧
          (A.baseChange k).one ≫ e.hom = yOriginSection M.curve ∧
          sectionBaseChangeLift A.hom P.1 P.2 k ≫ e.hom = M.firstSection ∧
          sectionBaseChangeLift A.hom Q.1 Q.2 k ≫ e.hom = M.secondSection := by
  obtain ⟨U,V,hs,ho,hm⟩ := A.exists_local_native_marked_model P Q hb h3 s
  let T := V.1.toScheme
  letI : IsAffine T := V.2
  let g := V.1.ι ≫ U.2.fromSpec
  letI : IsOpenImmersion g := ho
  let k := T.isoSpec.inv ≫ g
  have hsk : s ∈ Set.range k := by
    obtain ⟨x,hx⟩ := hs
    refine ⟨T.isoSpec.hom x,?_⟩
    have hi : T.isoSpec.inv (T.isoSpec.hom x) = x :=
      congrArg (fun f : T ⟶ T => f x) T.isoSpec.hom_inv_id
    change g (T.isoSpec.inv (T.isoSpec.hom x)) = s
    rw [hi]
    exact hx
  obtain ⟨M,e,he,hO,hP,hQ⟩ :=
    A.exists_markedPresentation_of_nativeMarkedLocalModel P Q h3 g hm
  exact ⟨CommRingCat.of Γ(T,⊤),k,inferInstance,hsk,M,e,he,hO,hP,hQ⟩

include hb h3 in
theorem exists_marked_spectral_affineOpenCover :
    ∃ 𝒰 : Scheme.AffineOpenCover.{u} (Spec (.of R)),
      ∃ M : ∀ i : 𝒰.I₀, MarkedPresentation (𝒰.X i),
        ∃ e : ∀ i : 𝒰.I₀, (A.baseChange (𝒰.f i)).carrier ≅ projectiveScheme (M i).curve,
          (∀ i, (e i).hom ≫ structureMorphism (M i).curve = (A.baseChange (𝒰.f i)).hom) ∧
          (∀ i, (A.baseChange (𝒰.f i)).one ≫ (e i).hom = yOriginSection (M i).curve) ∧
          (∀ i, sectionBaseChangeLift A.hom P.1 P.2 (𝒰.f i) ≫ (e i).hom = (M i).firstSection) ∧
          (∀ i, sectionBaseChangeLift A.hom Q.1 Q.2 (𝒰.f i) ≫ (e i).hom = (M i).secondSection) := by
  classical
  choose B k hk hs M e he hO hP hQ using A.exists_marked_spectral_chart P Q hb h3
  let 𝒰 : Scheme.AffineOpenCover.{u} (Spec (.of R)) :=
    { I₀ := Spec (.of R)
      X := B
      f := k
      idx := fun s => s
      covers := hs
      map_prop := hk }
  exact ⟨𝒰,M,e,he,hO,hP,hQ⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_marked_spectral_chart
#print axioms VasiuICM.AbelianSchemeCore.exists_marked_spectral_affineOpenCover
