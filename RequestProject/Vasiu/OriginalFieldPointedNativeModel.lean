import RequestProject.Vasiu.OriginalArbitrarySourceNativeWeierstrassModel
import RequestProject.Vasiu.OriginalDirectNativeModelSpecNormalization
import RequestProject.Vasiu.NativePointedModelAlongBaseIso

/-! The actual original dimension-one abelian core over a field has a global
pointed native Weierstrass model. Its produced open neighborhood contains the
unique field-spectrum point, so is an isomorphism. The coefficient and carrier
changes are the actual inverse-base-change constructions, not supplied models. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic
variable {K : Type u} [Field K]

 theorem exists_field_pointed_native_weierstrass_model
    (A : AbelianSchemeCore (Spec (.of K))) [SmoothOfRelativeDimension 1 A.hom] :
    ∃ (W : WeierstrassCurve K) (hW : W.IsElliptic),
      ∃ e : A.carrier ≅ projectiveScheme W,
        e.hom ≫ structureMorphism W = A.hom ∧
        A.one ≫ e.hom = yOriginSection W := by
  let s : (Spec (CommRingCat.of K) : Scheme.{u}) := default
  obtain ⟨U,V,hs,hopen,hm⟩ :=
    A.exists_local_pointed_native_weierstrass_model_arbitrarySource s
  letI : IsAffine V.1.toScheme := V.2
  let g : V.1.toScheme ⟶ Spec (.of K) := V.1.ι ≫ U.2.fromSpec
  letI : IsOpenImmersion g := hopen
  letI : Surjective g := by
    constructor
    intro x
    obtain ⟨t,ht⟩ := hs
    exact ⟨t, ht.trans (Subsingleton.elim s x)⟩
  letI : IsIso g :=
    (isIso_iff_isOpenImmersion_and_surjective g).mpr ⟨inferInstance,inferInstance⟩
  obtain ⟨W,hW,e,he,hp⟩ :=
    A.exists_direct_pointedNativeModel_over_section_spectrum g hm
  letI : W.IsElliptic := hW
  let k : Spec (.of Γ(V.1.toScheme,⊤)) ⟶ Spec (.of K) := V.1.toScheme.isoSpec.inv ≫ g
  letI : IsIso k := by dsimp only [k]; infer_instance
  exact A.exists_pointedNativeModel_of_iso_base k W e he hp

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_field_pointed_native_weierstrass_model
