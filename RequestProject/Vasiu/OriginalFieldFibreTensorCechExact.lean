import RequestProject.Vasiu.FiniteCechTensorDegreeTwo
import RequestProject.Vasiu.OriginalFieldFibreCechH1
import RequestProject.Vasiu.OriginalDivisorFiniteFlatCechCover

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exactness at degree one of the literal original
positive-divisor Cech complex after tensoring to a field fibre. Coefficients
are the literal Γ(Spec K,top), with the actual g.appLE algebra. No flatness
of g, perfectness, noetherianity, or relative finiteness is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open ActualCech
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]

theorem fieldFibre_identityDivisor_tensor_cech_exact
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S) (n : ℕ)
    {ι : Type u} [Fintype ι] (U : ι → A.carrier.affineOpens)
    (hcover : (⨆ i, (U i).1) = ⊤)
    (η : ∀ i, Γ(A.identityDivisorModule (n+1),(U i).1))
    (hη : ∀ i, Scheme.Modules.IsFrameOn (η i) (U i).1) :
    letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
      (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Function.Exact
      ((differential A.hom (A.identityDivisorModule (n+1))
        (fun i => (U i).1)).baseChange Γ(Spec (.of K),⊤))
      ((differentialOne A.hom (A.identityDivisorModule (n+1))
        (fun i => (U i).1)).baseChange Γ(Spec (.of K),⊤)) := by
  classical
  letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
    (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  have haff i j := A.identityDivisor_affine_intersection (U i) (U j)
  have haff3 i j k : IsAffineOpen (((U i).1 ⊓ (U j).1) ⊓ (U k).1) :=
    A.identityDivisor_affine_intersection ⟨_,haff i j⟩ (U k)
  obtain ⟨E0,E1,E2,h0,h1⟩ := exists_finite_framed_tensor_degreeTwo
    A.hom g (A.identityDivisorModule (n+1)) U η hη haff haff3
  have hex := A.fieldFibre_identityDivisorPullback_cech_exact g n
    (fun i => (U i).1) hcover
  have h0' x := LinearMap.congr_fun h0 x
  have h1' x := LinearMap.congr_fun h1 x
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe] at h0' h1'
  intro z
  constructor
  · intro hz
    have ht := (h1' z).symm.trans ((congrArg E2 hz).trans E2.map_zero)
    obtain ⟨b,hb⟩ := (hex (E1 z)).mp ht
    refine ⟨E0.symm b,E1.injective ?_⟩
    rw [h0',E0.apply_symm_apply,hb]
  · rintro ⟨b,rfl⟩
    apply E2.injective
    rw [E2.map_zero,h1',h0']
    exact (hex _).mpr ⟨E0 b,rfl⟩

/-- The source cover and frames are produced once, independently of the field
and fibre map; all its field tensor complexes are exact at C1. -/
theorem exists_identityDivisor_finite_cover_field_tensor_cech_exact (n : ℕ) :
    ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens)
      (η : ∀ i, Γ(A.identityDivisorModule (n+1),(U i).1)),
      (⨆ i, (U i).1) = ⊤ ∧
      (∀ i, Scheme.Modules.IsFrameOn (η i) (U i).1) ∧
      ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ S),
        letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
          (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
        Function.Exact
          ((differential A.hom (A.identityDivisorModule (n+1))
            (fun i => (U i).1)).baseChange Γ(Spec (.of K),⊤))
          ((differentialOne A.hom (A.identityDivisorModule (n+1))
            (fun i => (U i).1)).baseChange Γ(Spec (.of K),⊤)) := by
  classical
  obtain ⟨s,U,η,hcover,hη,haff,hflat⟩ :=
    A.exists_identityDivisor_finite_affine_framed_cover (n+1)
  refine ⟨s,U,η,hcover,hη,?_⟩
  intro K _ g
  exact A.fieldFibre_identityDivisor_tensor_cech_exact g n U hcover η hη

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.fieldFibre_identityDivisor_tensor_cech_exact
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_finite_cover_field_tensor_cech_exact
