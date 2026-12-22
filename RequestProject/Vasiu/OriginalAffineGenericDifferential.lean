import RequestProject.Vasiu.OriginalAffineDifferentialEquiv
import RequestProject.Vasiu.OriginalGenericScalarTowers
import RequestProject.Vasiu.KaehlerMapComposition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original affine differential sections map to the SAME generic stalk
with the original structural K-action. Restriction compatibility is derived
from actual germ naturality and native differential functoriality. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]

def originalAffineGenericDifferential (f : X ⟶ Spec (.of K))
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := f.sectionsAlgebra U
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ f)).hom.toAlgebra
    letI := ProjectiveLine.originalSection_generic_tower K f U hU
    Γ(f.kaehler,U) →ₗ[Γ(X,U)] Ω[X.functionField⁄K] := by
  letI := f.sectionsAlgebra U
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ f)).hom.toAlgebra
  letI := ProjectiveLine.originalSection_generic_tower K f U hU
  exact (KaehlerDifferential.map K K Γ(X,U) X.functionField).comp
    (affineKaehlerSectionsEquiv f U hU).symm.toLinearMap

theorem originalAffineGenericDifferential_restrict (f : X ⟶ Spec (.of K))
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) [Nonempty U] [Nonempty V] (s : Γ(f.kaehler,U)) :
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ f)).hom.toAlgebra
    originalAffineGenericDifferential f V hV
      (f.kaehler.presheaf.map (homOfLE h).op s) =
        originalAffineGenericDifferential f U hU s := by
  letI := f.sectionsAlgebra U
  letI := f.sectionsAlgebra V
  letI : Algebra Γ(X,U) Γ(X,V) :=
    (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ f)).hom.toAlgebra
  letI := ProjectiveLine.originalSection_generic_tower K f U hU
  letI := ProjectiveLine.originalSection_generic_tower K f V hV
  letI : IsScalarTower K Γ(X,U) Γ(X,V) := by
    refine IsScalarTower.of_algebraMap_eq fun k => ?_
    have hn := congrArg (fun φ => φ.hom k)
      (f.constToPresheaf.naturality (homOfLE h).op)
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
      CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hn
    exact hn
  letI : IsScalarTower Γ(X,U) Γ(X,V) X.functionField := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    change X.germToFunctionField U a =
      X.germToFunctionField V (X.presheaf.map (homOfLE h).op a)
    exact (X.presheaf.germ_res_apply (homOfLE h) (genericPoint X)
      ((genericPoint_spec X).mem_open_set_iff V.isOpen |>.mpr (by simpa using! (inferInstance : Nonempty V))) a).symm
  change KaehlerDifferential.map K K Γ(X,V) X.functionField
      ((affineKaehlerSectionsEquiv f V hV).symm
        (f.kaehler.presheaf.map (homOfLE h).op s)) =
    KaehlerDifferential.map K K Γ(X,U) X.functionField
      ((affineKaehlerSectionsEquiv f U hU).symm s)
  rw [affineKaehlerSectionsEquiv_symm_res f U V hU hV h]
  exact kaehlerMap_comp K Γ(X,U) Γ(X,V) X.functionField _

end VasiuICM
#print axioms VasiuICM.originalAffineGenericDifferential
#print axioms VasiuICM.originalAffineGenericDifferential_restrict
