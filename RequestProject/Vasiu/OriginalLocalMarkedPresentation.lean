import RequestProject.Vasiu.OriginalLocalNativeMarkedModel
import RequestProject.Vasiu.StandardModularLevelThreeMarkedProjectiveChange
import RequestProject.Vasiu.SectionGeometricFibreNonempty

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Bundle the actual local native marking into the existing marked-presentation
consumer, preserving the original sections and the literal coefficient ring. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic VasiuFLT.ModularCurve StandardModularIntegralLevelThree
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem localMarkedLiftSection_eq_sectionBaseChangeLift
    {B : Type u} [CommRing B] (k : Spec (.of B) ⟶ Spec (.of R))
    (P : SchemeHomOver (𝟙 (Spec (.of R))) A.hom) :
    (A.localMarkedLiftSection k P).1 = sectionBaseChangeLift A.hom P.1 P.2 k := by
  let Pk := GoodReductionJacobian.schemeHomOverComp k (Category.comp_id k) P
  apply pullback.hom_ext
  · change graphOver A.hom Pk.1 Pk.2 ≫ pullback.fst A.hom k = _
    rw [graphOver_fst,sectionBaseChangeLift_fst]
    rfl
  · change graphOver A.hom Pk.1 Pk.2 ≫ pullback.snd A.hom k = _
    rw [graphOver_snd,sectionBaseChangeLift_snd]

theorem exists_markedPresentation_of_nativeMarkedLocalModel
    (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom) (h3 : IsUnit (3 : R))
    {T : Scheme.{u}} [IsAffine T] (g : T ⟶ Spec (.of R))
    (hmodel : A.HasNativeMarkedLocalModel P Q g) :
    ∃ M : MarkedPresentation Γ(T,⊤),
      ∃ e : (A.baseChange (T.isoSpec.inv ≫ g)).carrier ≅ projectiveScheme M.curve,
        e.hom ≫ structureMorphism M.curve = (A.baseChange (T.isoSpec.inv ≫ g)).hom ∧
        (A.baseChange (T.isoSpec.inv ≫ g)).one ≫ e.hom = yOriginSection M.curve ∧
        sectionBaseChangeLift A.hom P.1 P.2 (T.isoSpec.inv ≫ g) ≫ e.hom = M.firstSection ∧
        sectionBaseChangeLift A.hom Q.1 Q.2 (T.isoSpec.inv ≫ g) ≫ e.hom = M.secondSection := by
  obtain ⟨W,hW,e,he,hO,f,h,hf,hh,hL⟩ := hmodel
  letI := hW
  let ρ : R →+* Γ(T,⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom
  have h3T : IsUnit (3 : Γ(T,⊤)) := by
    have hρ : ρ (3 : R) = (3 : Γ(T,⊤)) := map_natCast ρ 3
    exact hρ ▸ h3.map ρ
  have hu : IsUnit ((3 : Γ(T,⊤)) * W.Δ) :=
    h3T.mul ((WeierstrassCurve.isElliptic_iff W).mp hW)
  let M : MarkedPresentation Γ(T,⊤) := ⟨W,hu,affineCoordinateMarking W f h,hL⟩
  have hfirst : M.firstSection = (affineGroupSection W f).1 := by
    change affineAlgSection W (affineEquationAlgHom W hL.equation_P) = affineAlgSection W f
    congr 1
    apply affineCoordinateAlgHom_ext W <;>
      simp only [affineEquationAlgHom_X,affineEquationAlgHom_Y,affineCoordinateMarking]
  have hsecond : M.secondSection = (affineGroupSection W h).1 := by
    change affineAlgSection W (affineEquationAlgHom W hL.equation_Q) = affineAlgSection W h
    congr 1
    apply affineCoordinateAlgHom_ext W <;>
      simp only [affineEquationAlgHom_X,affineEquationAlgHom_Y,affineCoordinateMarking]
  refine ⟨M,e,he,hO,?_,?_⟩
  · rw [hfirst,hf,A.localMarkedLiftSection_eq_sectionBaseChangeLift]
  · rw [hsecond,hh,A.localMarkedLiftSection_eq_sectionBaseChangeLift]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_markedPresentation_of_nativeMarkedLocalModel
