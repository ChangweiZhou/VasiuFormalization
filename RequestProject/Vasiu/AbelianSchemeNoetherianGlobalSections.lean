import RequestProject.Vasiu.StructuralUnitPrimeQuotient
import RequestProject.Vasiu.StructuralUnitCechFlat
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Actual global functions on the original
abelian scheme over an affine noetherian base, with NO reducedness premise.
Prime coefficient geometry and native finite-module devissage are produced;
no proper-cohomology finiteness or H1(O)=0 is invoked. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S,⊤)]
    (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]

/-- The literal original structure map on global functions is bijective
on an arbitrary affine noetherian base, including nonreduced bases. -/
theorem appTop_bijective_of_noetherian_affine_base :
    Function.Bijective A.hom.appTop := by
  classical
  obtain ⟨I,U,η,hcover,hη,haff,hflatCharts⟩ :=
    A.exists_identityDivisor_finite_affine_framed_cover 0
  let R := Γ(S,⊤)
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let Ui := fun i : I => (U i).1
  let C₀ := C0 A.hom M Ui
  let C₁ := C1 A.hom M Ui
  let c : C₀ := fun i => unitSection (U i).1
  let δ := differential A.hom M Ui
  letI : Module.Flat R C₀ := A.structuralUnit_C0_flat U
  letI : Module.Flat R C₁ := A.structuralUnit_C1_flat U
  have hc : δ c = 0 := A.structuralUnit_differential_unit U
  have hprime (p : PrimeSpectrum R) : CoefficientH0Exact (R := R) c δ (R ⧸ p.1) :=
    A.structuralUnit_coefficientH0Exact_primeQuotient U hcover haff p
      (A.structuralUnit_C0_flat U) (A.structuralUnit_C1_flat U)
  have hR : CoefficientH0Exact (R := R) c δ R :=
    coefficientH0Exact_of_prime_quotients c δ hc hprime R
  let ES := globalSectionsKernelEquiv A.hom M Ui hcover
  have hconstant (r : R) :
      (ES (A.hom.appTop r : baseSections A.hom M ⊤)).val = r • c := by
    funext i
    change A.carrier.presheaf.map (homOfLE (show (U i).1 ≤ ⊤ from le_top)).op
        (A.hom.appTop r) =
      (A.hom.appLE ⊤ (U i).1 (by simp)).hom r • unitSection (U i).1
    rw [smul_unitSection]
    have he : A.hom.appLE ⊤ ⊤ (by simp) = A.hom.appTop := A.hom.appLE_eq_app
    rw [← he]
    exact ConcreteCategory.congr_hom (A.hom.appLE_map (by simp)
      (homOfLE (show (U i).1 ≤ ⊤ from le_top)).op) r
  constructor
  · intro a b hab
    have hid : A.hom.appTop ≫ A.one.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop,A.one_hom,Scheme.Hom.id_appTop]
    calc
      a = A.one.appTop (A.hom.appTop a) := (ConcreteCategory.congr_hom hid a).symm
      _ = A.one.appTop (A.hom.appTop b) := congrArg A.one.appTop hab
      _ = b := ConcreteCategory.congr_hom hid b
  · intro s
    let k : C₀ := (ES (s : baseSections A.hom M ⊤)).val
    have hk : δ k = 0 := (ES (s : baseSections A.hom M ⊤)).property
    have hz : δ.rTensor R (k ⊗ₜ[R] (1 : R)) = 0 := by
      rw [LinearMap.rTensor_tmul,hk,TensorProduct.zero_tmul]
    obtain ⟨r,hr⟩ := (hR.2 (k ⊗ₜ[R] (1 : R))).mp hz
    have hr' : r • c = k := by
      have h := congrArg (TensorProduct.rid R C₀) hr
      simpa only [coefficientAugmentation,TensorProduct.mk_apply,
        TensorProduct.rid_tmul,one_smul] using h
    refine ⟨r,?_⟩
    apply ES.injective
    apply Subtype.ext
    exact (hconstant r).trans hr'

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.appTop_bijective_of_noetherian_affine_base
