import RequestProject.Vasiu.OpenIdealSheafFiniteInf
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Noetherian

/-! ONE-chart schematic closure. The closure is the actual kernel subscheme,
not a radical or set-theoretic closure. This does not compactify a scheme by
gluing independently chosen chart closures. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X U Y : Scheme.{u}} (i : X ⟶ U) (j : U ⟶ Y)
  [IsClosedImmersion i] [IsOpenImmersion j] [QuasiCompact j]

theorem oneChart_schematicClosure_restrict_kernel :
    (i ≫ j).ker.comap j = i.ker := by
  rw [← Scheme.IdealSheafData.map_ker]
  exact idealSheaf_comap_map_self_open j i.ker

theorem oneChart_schematicClosure_cartesian :
    IsPullback i (i ≫ j).toImage j (i ≫ j).imageι := by
  apply AlgebraicGeometry.isPullback_of_isClosedImmersion i (i ≫ j).imageι (i ≫ j).toImage j
  · exact (i ≫ j).toImage_imageι.symm
  · simpa only [Scheme.Hom.imageι,Scheme.IdealSheafData.ker_subschemeι] using!
      oneChart_schematicClosure_restrict_kernel i j

theorem oneChart_schematicClosure_open : IsOpenImmersion (i ≫ j).toImage := inferInstance

theorem oneChart_schematicClosure_factor : (i ≫ j).toImage ≫ (i ≫ j).imageι = i ≫ j :=
  (i ≫ j).toImage_imageι

variable {D : Type u} [CommRing D] [IsNoetherianRing D]
  (p : Y ⟶ Spec (.of D)) [IsProper p]

theorem oneChart_schematicClosure_proper : IsProper ((i ≫ j).imageι ≫ p) := inferInstance

theorem oneChart_schematicClosure_finitePresentation :
    LocallyOfFinitePresentation ((i ≫ j).imageι ≫ p) := by
  constructor
  intro V hV W hW hWV
  letI : IsNoetherianRing Γ(Spec (.of D),V) :=
    IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
  exact RingHom.FinitePresentation.of_finiteType.mp
    (((i ≫ j).imageι ≫ p).finiteType_appLE hV hW hWV)

/-- Properness supplies quasi-compactness and separatedness; the noetherian
base supplies finite presentation of this exact schematic closure. -/
theorem oneChart_schematicClosure_proper_finitelyPresented :
    IsProper ((i ≫ j).imageι ≫ p) ∧
    LocallyOfFinitePresentation ((i ≫ j).imageι ≫ p) ∧
    QuasiCompact ((i ≫ j).imageι ≫ p) ∧
    QuasiSeparated ((i ≫ j).imageι ≫ p) :=
  ⟨oneChart_schematicClosure_proper i j p,
    oneChart_schematicClosure_finitePresentation i j p,inferInstance,inferInstance⟩

end VasiuICM
#print axioms VasiuICM.oneChart_schematicClosure_cartesian
#print axioms VasiuICM.oneChart_schematicClosure_open
#print axioms VasiuICM.oneChart_schematicClosure_proper_finitelyPresented
