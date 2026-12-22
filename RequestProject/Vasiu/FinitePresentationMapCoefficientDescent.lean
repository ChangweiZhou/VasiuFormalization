import RequestProject.Vasiu.FiniteTensorElementDescent
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Eval

/-! An actual map from an explicitly finitely presented algebra into a scalar
extension descends after a finite coefficient enlargement. The map is
constructed by lifting generators and killing the finite defining relations. -/
noncomputable section
universe u v w
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} {B : Type w}
  [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B]

def tensorCoefficientMap (A : Subalgebra R S) :
    A ⊗[R] B →ₐ[R] S ⊗[R] B :=
  Algebra.TensorProduct.map A.val (AlgHom.id R B)

private theorem tensorCoefficientMap_apply (A : Subalgebra R S) (z : A ⊗[R] B) :
    tensorCoefficientMap (B := B) A z = LinearMap.rTensor B A.val.toLinearMap z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- A genuinely produced finite-stage factor of the supplied algebra map.
The existing finite coefficient algebra A is retained, and no stage map is
supplied as a premise. -/
theorem finite_presentation_map_coefficients_descend
    (n m : ℕ) (p : Fin m → MvPolynomial (Fin n) R)
    (A : Subalgebra R S) (hA : A.FG)
    (g : (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)) →ₐ[R] S ⊗[R] B) :
    ∃ (D : Subalgebra R S), A ≤ D ∧ D.FG ∧
      ∃ g₀ : (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)) →ₐ[R] D ⊗[R] B,
        (tensorCoefficientMap D).comp g₀ = g := by
  classical
  let I := Ideal.span (Set.range p)
  let q : MvPolynomial (Fin n) R →ₐ[R] (MvPolynomial (Fin n) R ⧸ I) :=
    Ideal.Quotient.mkₐ R I
  obtain ⟨C,hAC,hC,hlift⟩ := finite_tensor_elements_descend
    Finset.univ A hA (fun i : Fin n => g (q (MvPolynomial.X i)))
  choose y hy using fun i : Fin n => hlift i (Finset.mem_univ i)
  let e : MvPolynomial (Fin n) R →ₐ[R] C ⊗[R] B := MvPolynomial.aeval y
  have he : (tensorCoefficientMap C).comp e = g.comp q := by
    ext i
    simp only [AlgHom.comp_apply, e, MvPolynomial.aeval_X]
    rw [tensorCoefficientMap_apply]
    exact hy i
  have hp (i : Fin m) : LinearMap.rTensor B C.val.toLinearMap (e (p i)) =
      LinearMap.rTensor B C.val.toLinearMap 0 := by
    rw [← tensorCoefficientMap_apply, map_zero]
    have hpi : q (p i) = 0 := by
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    have hh := DFunLike.congr_fun he (p i)
    change tensorCoefficientMap C (e (p i)) = g (q (p i)) at hh
    rw [hh, hpi, map_zero]
  obtain ⟨D,hCD,hD,hkill⟩ := finite_tensor_equalities_descend
    Finset.univ C hC (fun i : Fin m => e (p i)) (fun _ => 0)
      (fun i _ => hp i)
  let v : C ⊗[R] B →ₐ[R] D ⊗[R] B :=
    Algebra.TensorProduct.map (Subalgebra.inclusion hCD) (AlgHom.id R B)
  have hv (z : C ⊗[R] B) : v z =
      LinearMap.rTensor B (Subalgebra.inclusion hCD).toLinearMap z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c b => rfl
    | add z z' hz hz' => simp only [map_add, hz, hz']
  have hk : I ≤ RingHom.ker (v.comp e).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change v (e (p i)) = 0
    rw [hv]
    simpa only [map_zero] using! hkill i (Finset.mem_univ i)
  let g₀ : (MvPolynomial (Fin n) R ⧸ I) →ₐ[R] D ⊗[R] B :=
    Ideal.Quotient.liftₐ I (v.comp e) (fun z hz => hk hz)
  refine ⟨D,hAC.trans hCD,hD,g₀,?_⟩
  apply Ideal.Quotient.algHom_ext
  have hcomp : (tensorCoefficientMap D).comp v = tensorCoefficientMap C := by
    apply AlgHom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c b => rfl
    | add z z' hz hz' => simp only [map_add, hz, hz']
  rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp]
  rw [← AlgHom.comp_assoc, hcomp]
  exact he

end VasiuICM
#print axioms VasiuICM.finite_presentation_map_coefficients_descend
