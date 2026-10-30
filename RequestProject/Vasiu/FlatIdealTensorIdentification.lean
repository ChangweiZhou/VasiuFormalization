import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Maps

/-! The actual extended ideal is the tensor product under flat scalar extension.
The comparison is multiplication, with no finite-generation hypothesis. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (C S : Type u) [CommRing C] [CommRing S] [Algebra C S]
variable (I : Ideal C)

def idealTensorMap : S ⊗[C] I →ₗ[S] S :=
  ((Algebra.linearMap C S).comp I.subtype).liftBaseChange S

@[simp] theorem idealTensorMap_tmul (s : S) (i : I) :
    idealTensorMap C S I (s ⊗ₜ[C] i) = s * algebraMap C S i := rfl

theorem idealTensorMap_range :
    LinearMap.range (idealTensorMap C S I) = I.map (algebraMap C S) := by
  rw [idealTensorMap,LinearMap.range_liftBaseChange]
  change Submodule.span S (Set.range ((Algebra.linearMap C S).comp I.subtype)) =
    Submodule.span S ((algebraMap C S) '' (I : Set C))
  congr 1
  ext y
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,x.property,hx⟩
  · rintro ⟨x,hx,hxy⟩
    exact ⟨⟨x,hx⟩,hxy⟩

theorem idealTensorMap_injective [Module.Flat C S] :
    Function.Injective (idealTensorMap C S I) := by
  have he : idealTensorMap C S I = (AlgebraTensorModule.rid C S S).toLinearMap.comp
      (I.subtype.baseChange S) := by
    apply LinearMap.restrictScalars_injective C
    apply TensorProduct.ext'
    intro s i
    change s * algebraMap C S i = (i : C) • s
    simp only [Algebra.smul_def,mul_comm]
  rw [he]
  exact (AlgebraTensorModule.rid C S S).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.injective_subtype)

def idealTensorToExtended : S ⊗[C] I →ₗ[S] I.map (algebraMap C S) :=
  (idealTensorMap C S I).codRestrict _ (fun x => by
    rw [← idealTensorMap_range C S I]
    exact ⟨x,rfl⟩)

def flatIdealTensorEquiv [Module.Flat C S] : S ⊗[C] I ≃ₗ[S] I.map (algebraMap C S) :=
  LinearEquiv.ofBijective (idealTensorToExtended C S I) (by
    constructor
    · intro x y h
      apply idealTensorMap_injective C S I
      exact congrArg Subtype.val h
    · intro y
      have hy : (y : S) ∈ LinearMap.range (idealTensorMap C S I) := by
        rw [idealTensorMap_range C S I]
        exact y.property
      obtain ⟨x,hx⟩ := hy
      exact ⟨x,Subtype.ext hx⟩)

@[simp] theorem flatIdealTensorEquiv_tmul [Module.Flat C S] (s : S) (i : I) :
    (flatIdealTensorEquiv C S I (s ⊗ₜ[C] i) : S) = s * algebraMap C S i := rfl

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.idealTensorMap_range
#print axioms VasiuICM.EtaleDeformation.idealTensorMap_injective
#print axioms VasiuICM.EtaleDeformation.flatIdealTensorEquiv_tmul
