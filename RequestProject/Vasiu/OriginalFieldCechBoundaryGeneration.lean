import RequestProject.Vasiu.OriginalFieldUnitCechLift

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal field Cech cycle generation by an actual
order-one principal-parts witness. The global principal-part span hypothesis
is explicit: this does NOT assume or prove that a source generator remains
nonzero after base change. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ActualCech
variable {X S : Scheme.{u}} (p : X ⟶ S) {M N : X.Modules}

/-- Actual sheaf morphism on sections with the structural base action. -/
def sectionsHom (μ : M ⟶ N) (V : X.Opens) :
    baseSections p M V →ₗ[Γ(S,⊤)] baseSections p N V where
  toFun := Scheme.Modules.Hom.app μ V
  map_add' := fun _ _ => map_add _ _ _
  map_smul' r s := by
    dsimp only [baseSections] at s ⊢
    change Scheme.Modules.Hom.app μ V ((p.appLE ⊤ V (by simp)).hom r •
      (s : Γ(M,V))) = (p.appLE ⊤ V (by simp)).hom r • Scheme.Modules.Hom.app μ V s
    exact Scheme.Modules.Hom.app_smul μ _ _

variable {ι : Type u} (U : ι → X.Opens)
def mapZero (μ : M ⟶ N) : C0 p M U →ₗ[Γ(S,⊤)] C0 p N U :=
  LinearMap.pi fun i => (sectionsHom p μ (U i)).comp (LinearMap.proj i)
def mapOne (μ : M ⟶ N) : C1 p M U →ₗ[Γ(S,⊤)] C1 p N U :=
  LinearMap.pi fun ij => (sectionsHom p μ (U ij.1 ⊓ U ij.2)).comp (LinearMap.proj ij)

theorem mapOne_differential (μ : M ⟶ N) (a : C0 p M U) :
    mapOne p U μ (differential p M U a) = differential p N U (mapZero p U μ a) := by
  funext ij
  change Scheme.Modules.Hom.app μ _
      (M.presheaf.map (homOfLE inf_le_left).op (a ij.1) -
       M.presheaf.map (homOfLE inf_le_right).op (a ij.2)) =
    N.presheaf.map (homOfLE inf_le_left).op (Scheme.Modules.Hom.app μ _ (a ij.1)) -
      N.presheaf.map (homOfLE inf_le_right).op (Scheme.Modules.Hom.app μ _ (a ij.2))
  rw [map_sub,moduleHom_app_restrict,moduleHom_app_restrict]
end VasiuICM.ActualCech

namespace VasiuICM.AbelianSchemeCore
open ActualCech
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]

theorem field_unit_cech_cycle_boundary_generation
    {ι : Type u} (U : ι → A.carrier.Opens) (hcover : iSup U = ⊤)
    (z₀ : baseSections A.hom (A.identityPrincipalPartsModule 1) ⊤)
    (w : A.PrincipalPartsCechWitness 1 ⊤ U (fun _ => le_top) z₀)
    (hspan : ∀ p : baseSections A.hom (A.identityPrincipalPartsModule 1) ⊤,
      ∃ r : Γ(Spec (.of K),⊤), p = r • z₀)
    (z : C1 A.hom (SheafOfModules.unit A.carrier.ringCatSheaf) U)
    (hz : differentialOne A.hom (SheafOfModules.unit A.carrier.ringCatSheaf) U z = 0) :
    ∃ (r : Γ(Spec (.of K),⊤))
      (a : C0 A.hom (SheafOfModules.unit A.carrier.ringCatSheaf) U),
      z = r • PrincipalPartsCechWitness.cochain A w + differential A.hom
        (SheafOfModules.unit A.carrier.ringCatSheaf) U a := by
  classical
  let O : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let L := A.identityDivisorModule 1
  let P := A.identityPrincipalPartsModule 1
  let inc := A.unitToIdentityDivisor 1
  let π := A.identityPrincipalPartsProjection 1
  obtain ⟨b,p,hb,hp⟩ := A.field_unit_cech_cycle_divisor_lift U hcover z hz
  obtain ⟨r,hr⟩ := hspan p
  let t : C0 A.hom L U := fun i => w.localLift i
  have hπb : mapZero A.hom U π b = restrictGlobal A.hom P U p := by
    funext i
    exact hp i
  have hπt : mapZero A.hom U π t = restrictGlobal A.hom P U z₀ := by
    funext i
    exact w.projection i
  have hπv : mapZero A.hom U π (b - r • t) = 0 := by
    rw [map_sub,map_smul,hπb,hπt,hr,map_smul,sub_self]
  have ha (i : ι) : ∃ a : Γ(A.carrier,U i),
      Scheme.Modules.Hom.app inc (U i) a = (b - r • t) i := by
    apply A.identityPrincipalPartsProjection_section_kernel 1 (U i)
    exact congrFun hπv i
  choose a ha using ha
  let a₀ : C0 A.hom O U := a
  have hinca : mapZero A.hom U inc a₀ = b - r • t := by
    funext i
    exact ha i
  have hincz : mapOne A.hom U inc z = differential A.hom L U b := by
    funext ij
    exact hb ij.1 ij.2
  have hinct : mapOne A.hom U inc (PrincipalPartsCechWitness.cochain A w) =
      differential A.hom L U t := by
    funext ij
    exact w.difference ij.1 ij.2
  refine ⟨r,a₀,?_⟩
  have he : mapOne A.hom U inc z = mapOne A.hom U inc
      (r • PrincipalPartsCechWitness.cochain A w + differential A.hom O U a₀) := by
    rw [map_add,map_smul,hincz,hinct,mapOne_differential,hinca,map_sub,map_smul]
    abel
  funext ij
  exact A.unitToIdentityDivisor_app_injective 1 (U ij.1 ⊓ U ij.2) (congrFun he ij)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.field_unit_cech_cycle_boundary_generation
