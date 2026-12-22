import RequestProject.Vasiu.FieldBaseOpenCoefficientEquiv
import RequestProject.Vasiu.OriginalAffineStalkDifferential

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A genuine original Γ(V)-relative presentation of the SAME supplied global
section. Only native differential-map surjectivity is used; no new frame or
replacement differential sheaf is chosen. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

 theorem kaehlerMap_changeBase_then_germ
    (B K C S : Type*) [CommRing B] [CommRing K] [CommRing C] [CommRing S]
    [Algebra B K] [Algebra B C] [Algebra K C]
    [Algebra B S] [Algebra K S] [Algebra C S]
    [IsScalarTower B K C] [IsScalarTower B K S]
    [IsScalarTower B C S] [IsScalarTower K C S]
    (w : Ω[C⁄B]) :
    KaehlerDifferential.map K K C S (KaehlerDifferential.map B K C C w) =
      KaehlerDifferential.map B K C S w := by
  have h : (KaehlerDifferential.map K K C S).comp
      (KaehlerDifferential.map B K C C) = KaehlerDifferential.map B K C S := by
    apply (KaehlerDifferential.linearMapEquivDerivation B C (M := Ω[S⁄K])).injective
    ext c
    simp only [KaehlerDifferential.linearMapEquivDerivation_apply_apply,
      LinearMap.comp_apply, KaehlerDifferential.map_D,
      Algebra.algebraMap_self, RingHom.id_apply]
  exact LinearMap.congr_fun h w

 theorem originalGlobalDifferential_baseOpen_presentation
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    (U : X.affineOpens) (V : (Spec (.of K)).affineOpens)
    (hV : V.1 = ⊤) (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    (x : X) (hx : x ∈ U.1) :
    let β := fieldBaseOpenCoefficientEquiv K V.1 hV
    letI : Algebra Γ(Spec (.of K),V.1) K := β.toRingHom.toAlgebra
    letI := f.sectionsAlgebra U.1
    letI := IdentityChart.coefficientAlgebra f U V hUV
    letI : IsScalarTower Γ(Spec (.of K),V.1) K Γ(X,U.1) :=
      IsScalarTower.of_algebraMap_eq
        (fun b => (fieldBaseOpenCoefficientEquiv_scalar K f U.1 V.1 hV hUV b).symm)
    letI := X.presheaf.algebra_section_stalk ⟨x,hx⟩
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
    letI := originalSection_stalk_tower f U.1 U.2 x hx
    letI : Algebra Γ(Spec (.of K),V.1) (X.presheaf.stalk x) :=
      ((X.presheaf.germ U.1 x hx).hom.comp (f.appLE V.1 U.1 hUV).hom).toAlgebra
    letI : IsScalarTower Γ(Spec (.of K),V.1) Γ(X,U.1) (X.presheaf.stalk x) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower Γ(Spec (.of K),V.1) K (X.presheaf.stalk x) :=
      IsScalarTower.of_algebraMap_eq (fun b => by
        change X.presheaf.germ U.1 x hx ((f.appLE V.1 U.1 hUV).hom b) =
          algebraMap K (X.presheaf.stalk x) (β b)
        rw [← fieldBaseOpenCoefficientEquiv_scalar K f U.1 V.1 hV hUV]
        exact (IsScalarTower.algebraMap_apply K Γ(X,U.1) (X.presheaf.stalk x) _).symm)
    ∀ ω : Γ(f.kaehler,⊤), ∃ w : Ω[Γ(X,U.1)⁄Γ(Spec (.of K),V.1)],
      KaehlerDifferential.map Γ(Spec (.of K),V.1) K Γ(X,U.1) Γ(X,U.1) w =
        (affineKaehlerSectionsEquiv f U.1 U.2).symm
          (f.kaehler.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op ω) ∧
      KaehlerDifferential.map Γ(Spec (.of K),V.1) K Γ(X,U.1) (X.presheaf.stalk x) w =
        originalGlobalStalkDifferential f ω U.1 U.2 x hx := by
  let β := fieldBaseOpenCoefficientEquiv K V.1 hV
  letI : Algebra Γ(Spec (.of K),V.1) K := β.toRingHom.toAlgebra
  letI := f.sectionsAlgebra U.1
  letI := IdentityChart.coefficientAlgebra f U V hUV
  letI : IsScalarTower Γ(Spec (.of K),V.1) K Γ(X,U.1) :=
    IsScalarTower.of_algebraMap_eq
      (fun b => (fieldBaseOpenCoefficientEquiv_scalar K f U.1 V.1 hV hUV b).symm)
  letI := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
  letI := originalSection_stalk_tower f U.1 U.2 x hx
  letI : Algebra Γ(Spec (.of K),V.1) (X.presheaf.stalk x) :=
    ((X.presheaf.germ U.1 x hx).hom.comp (f.appLE V.1 U.1 hUV).hom).toAlgebra
  letI : IsScalarTower Γ(Spec (.of K),V.1) Γ(X,U.1) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower Γ(Spec (.of K),V.1) K (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq (fun b => by
      change X.presheaf.germ U.1 x hx ((f.appLE V.1 U.1 hUV).hom b) =
        algebraMap K (X.presheaf.stalk x) (β b)
      rw [← fieldBaseOpenCoefficientEquiv_scalar K f U.1 V.1 hV hUV]
      exact (IsScalarTower.algebraMap_apply K Γ(X,U.1) (X.presheaf.stalk x) _).symm)
  dsimp only
  intro ω
  obtain ⟨w,hw⟩ := KaehlerDifferential.map_surjective
    Γ(Spec (.of K),V.1) K Γ(X,U.1)
    ((affineKaehlerSectionsEquiv f U.1 U.2).symm
      (f.kaehler.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op ω))
  refine ⟨w,hw,?_⟩
  rw [← kaehlerMap_changeBase_then_germ Γ(Spec (.of K),V.1) K Γ(X,U.1)
    (X.presheaf.stalk x) w, hw]
  rfl
end VasiuICM
#print axioms VasiuICM.originalGlobalDifferential_baseOpen_presentation
