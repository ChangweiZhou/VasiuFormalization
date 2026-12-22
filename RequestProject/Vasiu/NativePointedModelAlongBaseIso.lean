import RequestProject.Vasiu.NativeModelCoefficientRestrictionIso
import RequestProject.Vasiu.AbelianSchemeBaseChange
import RequestProject.Vasiu.WeierstrassCubicCoefficientOrigins

/-! A pointed native model after an actual isomorphism of affine bases gives
a pointed native model over the original coefficient ring. Both coefficient
map and carrier isomorphism are constructed from that same base isomorphism. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic
variable {K B : Type u} [CommRing K] [CommRing B]

 theorem exists_pointedNativeModel_of_iso_base
    (A : AbelianSchemeCore (Spec (.of K)))
    (k : Spec (.of B) ⟶ Spec (.of K)) [IsIso k]
    (W : WeierstrassCurve B) [W.IsElliptic]
    (e : (A.baseChange k).carrier ≅ projectiveScheme W)
    (he : e.hom ≫ structureMorphism W = (A.baseChange k).hom)
    (hp : (A.baseChange k).one ≫ e.hom = yOriginSection W) :
    ∃ (V : WeierstrassCurve K) (hV : V.IsElliptic),
      ∃ E : A.carrier ≅ projectiveScheme V,
        E.hom ≫ structureMorphism V = A.hom ∧
        A.one ≫ E.hom = yOriginSection V := by
  let f : B →+* K := (Spec.preimage (inv k)).hom
  have hf : Spec.map (CommRingCat.ofHom f) = inv k := Spec.map_preimage (inv k)
  let l := Spec.map (CommRingCat.ofHom f)
  letI : IsIso l := by dsimp only [l]; rw [hf]; infer_instance
  let D := (A.baseChange k).baseChange l
  let p : D.carrier ⟶ A.carrier :=
    pullback.fst (A.baseChange k).hom l ≫ pullback.fst A.hom k
  letI : IsIso p := by dsimp only [p]; infer_instance
  have hpo : p ≫ A.hom = D.hom := by
    dsimp only [p]
    rw [Category.assoc, pullback.condition (f := A.hom) (g := k)]
    change pullback.fst (A.baseChange k).hom l ≫ (A.baseChange k).hom ≫ k = D.hom
    rw [← Category.assoc, pullback.condition (f := (A.baseChange k).hom) (g := l)]
    change (D.hom ≫ l) ≫ k = D.hom
    rw [Category.assoc, show l = inv k from hf, IsIso.inv_hom_id, Category.comp_id]
  have hpp : D.one ≫ p = A.one := by
    change D.one ≫ (pullback.fst (A.baseChange k).hom l ≫ pullback.fst A.hom k) = _
    rw [← Category.assoc, (A.baseChange k).baseChange_one_comp_fst,
      Category.assoc, A.baseChange_one_comp_fst, ← Category.assoc]
    rw [show l = inv k from hf, IsIso.inv_hom_id, Category.id_comp]
  let F := nativeModelCoefficientRestrictionIso (A.baseChange k).hom W e he f
  have hFo : F.hom ≫ structureMorphism (W.map f) = D.hom :=
    nativeModelCoefficientRestrictionIso_over (A.baseChange k).hom W e he f
  have hFp : D.one ≫ F.hom = yOriginSection (W.map f) := by
    apply nativeModelCoefficientRestrictionIso_section (A.baseChange k).hom W e he f
    · exact D.one_hom
    · exact yOriginSection_over (W.map f)
    · change (D.one ≫ pullback.fst (A.baseChange k).hom l) ≫ e.hom = _
      rw [(A.baseChange k).baseChange_one_comp_fst, Category.assoc, hp,
        yOriginSection_projectiveCoefficientMap]
  let E : A.carrier ≅ projectiveScheme (W.map f) := (asIso p).symm ≪≫ F
  refine ⟨W.map f, inferInstance, E, ?_, ?_⟩
  · change (inv p ≫ F.hom) ≫ structureMorphism (W.map f) = A.hom
    rw [Category.assoc, hFo, ← hpo, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  · change A.one ≫ (inv p ≫ F.hom) = yOriginSection (W.map f)
    rw [← hpp, Category.assoc, IsIso.hom_inv_id_assoc]
    exact hFp

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_pointedNativeModel_of_iso_base
