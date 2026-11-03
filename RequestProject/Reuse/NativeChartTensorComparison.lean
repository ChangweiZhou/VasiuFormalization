import RequestProject.Reuse.NativeLocalizationTensorIso
import RequestProject.Reuse.NativeChartValueLocalization
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
namespace VasiuICM

def nativeChartSectionAlgebra {D T : Scheme.{u}} (g : D ⟶ T)
    (V : T.Opens) (B : Type u) [CommRing B] (e : B ≃+* Γ(T,V)) :
    Algebra B Γ(D,g ⁻¹ᵁ V) := ((g.app V).hom.comp e.toRingHom).toAlgebra

/-- Comparison with the one fixed native overlap carrier and its chart action. -/
def nativeChartTensorComparison {D T : Scheme.{u}} (g : D ⟶ T) [IsFinite g]
    (V : T.affineOpens) (W : T.Opens) (hWV : W ≤ V)
    (B C : Type u) [CommRing B] [CommRing C] [Algebra B C]
    (t : B) [IsLocalization.Away t C]
    (eV : B ≃+* Γ(T,V)) (eW : C ≃+* Γ(T,W))
    (hbasic : T.basicOpen (eV t) = W)
    (hsquare : (T.presheaf.map (homOfLE hWV).op).hom.comp eV.toRingHom =
      eW.toRingHom.comp (algebraMap B C)) :
    letI := nativeChartSectionAlgebra g V B eV
    letI := nativeChartSectionAlgebra g W C eW
    C ⊗[B] Γ(D,g ⁻¹ᵁ V) ≃ₗ[C] Γ(D,g ⁻¹ᵁ W) := by
  letI := nativeChartSectionAlgebra g V B eV
  letI := nativeChartSectionAlgebra g W C eW
  letI : Algebra Γ(D,g ⁻¹ᵁ V) Γ(D,g ⁻¹ᵁ W) :=
    (D.presheaf.map (homOfLE (g.preimage_mono hWV)).op).hom.toAlgebra
  letI : Algebra B Γ(D,g ⁻¹ᵁ W) :=
    ((algebraMap C Γ(D,g ⁻¹ᵁ W)).comp (algebraMap B C)).toAlgebra
  haveI : IsScalarTower B C Γ(D,g ⁻¹ᵁ W) := .of_algebraMap_eq' rfl
  haveI : IsScalarTower B Γ(D,g ⁻¹ᵁ V) Γ(D,g ⁻¹ᵁ W) := by
    apply IsScalarTower.of_algebraMap_eq'
    ext b
    have hs := congrArg (fun k : B →+* Γ(T,W) => k b) hsquare
    have hn := congrArg (fun k : Γ(T,V) ⟶ Γ(D,g ⁻¹ᵁ W) => k (eV b))
      (g.naturality (homOfLE hWV).op)
    change (g.app W).hom (eW (algebraMap B C b)) =
      (D.presheaf.map (homOfLE (g.preimage_mono hWV)).op).hom ((g.app V).hom (eV b))
    exact (congrArg (g.app W).hom hs).symm.trans hn
  haveI : IsLocalization.Away (algebraMap B Γ(D,g ⁻¹ᵁ V) t)
      Γ(D,g ⁻¹ᵁ W) := nativeAffinePreimageValue_localization g V W hWV (eV t) hbasic
  exact nativeLocalizationTensorIso (C := C) (N := Γ(D,g ⁻¹ᵁ W)) t
theorem nativeChartTensorComparison_tmul {D T : Scheme.{u}} (g : D ⟶ T) [IsFinite g]
    (V : T.affineOpens) (W : T.Opens) (hWV : W ≤ V)
    (B C : Type u) [CommRing B] [CommRing C] [Algebra B C]
    (t : B) [IsLocalization.Away t C]
    (eV : B ≃+* Γ(T,V)) (eW : C ≃+* Γ(T,W))
    (hbasic : T.basicOpen (eV t) = W)
    (hsquare : (T.presheaf.map (homOfLE hWV).op).hom.comp eV.toRingHom =
      eW.toRingHom.comp (algebraMap B C)) :
    letI := nativeChartSectionAlgebra g V B eV
    letI := nativeChartSectionAlgebra g W C eW
    ∀ (c : C) (v : Γ(D,g ⁻¹ᵁ V)),
      nativeChartTensorComparison g V W hWV B C t eV eW hbasic hsquare
        (c ⊗ₜ[B] v) = c •
          (D.presheaf.map (homOfLE (g.preimage_mono hWV)).op).hom v := by
  intro c v
  rfl
end VasiuICM
#print axioms VasiuICM.nativeChartSectionAlgebra
#print axioms VasiuICM.nativeChartTensorComparison

#print axioms VasiuICM.nativeChartTensorComparison_tmul
