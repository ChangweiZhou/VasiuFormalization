import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! The actual tensor product over K[X] is the quotient of the tensor
product over K by the single balancing equation for the original X-image.
No quotient comparison is assumed. -/
noncomputable section
open TensorProduct
namespace VasiuICM

theorem polynomial_relativeTensor_quotient
    (K B : Type*) [CommRing K] [CommRing B]
    [Algebra K B] [Algebra (Polynomial K) B]
    [IsScalarTower K (Polynomial K) B] :
    let b := algebraMap (Polynomial K) B Polynomial.X
    let r : B ⊗[K] B := 1 ⊗ₜ[K] b - b ⊗ₜ[K] 1
    ∃ E : ((B ⊗[K] B) ⧸ Ideal.span {r}) ≃+* (B ⊗[Polynomial K] B),
      ∀ a c : B, E (Ideal.Quotient.mk (Ideal.span {r}) (a ⊗ₜ[K] c)) =
        a ⊗ₜ[Polynomial K] c := by
  let b := algebraMap (Polynomial K) B Polynomial.X
  let r : B ⊗[K] B := 1 ⊗ₜ[K] b - b ⊗ₜ[K] 1
  let I : Ideal (B ⊗[K] B) := Ideal.span {r}
  let Q := (B ⊗[K] B) ⧸ I
  letI : CommRing Q := inferInstanceAs (CommRing ((B ⊗[K] B) ⧸ I))
  let π : (B ⊗[K] B) →ₐ[K] Q := Ideal.Quotient.mkₐ K I
  let l : B →ₐ[K] Q := π.comp Algebra.TensorProduct.includeLeft
  let j : B →ₐ[K] Q := π.comp Algebra.TensorProduct.includeRight
  have hX : l b = j b := by
    have hz : π r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self r)
    change π (1 ⊗ₜ[K] b - b ⊗ₜ[K] 1) = 0 at hz
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm
  have hbalance : l.comp (IsScalarTower.toAlgHom K (Polynomial K) B) =
      j.comp (IsScalarTower.toAlgHom K (Polynomial K) B) := by
    apply Polynomial.algHom_ext
    exact hX
  let algPQ : Algebra (Polynomial K) Q :=
    (l.toRingHom.comp (algebraMap (Polynomial K) B)).toAlgebra
  letI : Algebra (Polynomial K) Q := algPQ
  letI : SMul (Polynomial K) Q := algPQ.toSMul
  letI : Module (Polynomial K) Q := @Algebra.toModule (Polynomial K) Q _ _ algPQ
  let lP : B →ₐ[Polynomial K] Q :=
    { toRingHom := l.toRingHom
      commutes' := fun _ => rfl }
  let jP : B →ₐ[Polynomial K] Q :=
    { toRingHom := j.toRingHom
      commutes' := fun p => (AlgHom.congr_fun hbalance p).symm }
  letI : IsScalarTower (Polynomial K) (Polynomial K) Q :=
    ⟨fun a b x => by
      change algebraMap (Polynomial K) Q (a*b) * x =
        algebraMap (Polynomial K) Q a * (algebraMap (Polynomial K) Q b * x)
      rw [map_mul,mul_assoc]⟩
  let back : (B ⊗[Polynomial K] B) →ₐ[Polynomial K] Q :=
    Algebra.TensorProduct.lift lP jP
      (fun x y => show lP x * jP y = jP y * lP x from mul_comm _ _)
  have hback : ∀ a c : B, back (a ⊗ₜ[Polynomial K] c) = π (a ⊗ₜ[K] c) := by
    intro a c
    change π (a ⊗ₜ[K] 1) * π (1 ⊗ₜ[K] c) = π (a ⊗ₜ[K] c)
    rw [← map_mul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let f : (B ⊗[K] B) →ₐ[K] (B ⊗[Polynomial K] B) :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft :
        B →ₐ[Polynomial K] (B ⊗[Polynomial K] B)).restrictScalars K)
      ((Algebra.TensorProduct.includeRight :
        B →ₐ[Polynomial K] (B ⊗[Polynomial K] B)).restrictScalars K)
      (fun _ _ => Commute.all _ _)
  have hf : ∀ a c : B, f (a ⊗ₜ[K] c) = a ⊗ₜ[Polynomial K] c := by
    intro a c
    change (a ⊗ₜ[Polynomial K] 1) * (1 ⊗ₜ[Polynomial K] c) =
      a ⊗ₜ[Polynomial K] c
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hfr : f r = 0 := by
    change f (1 ⊗ₜ[K] b - b ⊗ₜ[K] 1) = 0
    rw [map_sub,hf,hf,sub_eq_zero]
    change 1 ⊗ₜ[Polynomial K] (algebraMap (Polynomial K) B Polynomial.X) =
      (algebraMap (Polynomial K) B Polynomial.X) ⊗ₜ[Polynomial K] 1
    simpa only [Algebra.TensorProduct.algebraMap_apply] using!
      (Algebra.TensorProduct.algebraMap_apply'
        (R := Polynomial K) (A := B) (B := B) Polynomial.X).symm
  let forward : Q →+* (B ⊗[Polynomial K] B) :=
    Ideal.Quotient.lift I f.toRingHom (by
      change Ideal.span {r} ≤ RingHom.ker f.toRingHom
      apply Ideal.span_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact hfr)
  have hforward : ∀ x : B ⊗[K] B, forward (π x) = f x := fun _ => rfl
  have hleft : Function.LeftInverse back forward := by
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    change back (forward (π x)) = π x
    rw [hforward]
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a c => rw [hf,hback]
    | add x y hx hy => simp only [map_add,hx,hy]
  have hright : Function.RightInverse back forward := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a c => rw [hback,hforward,hf]
    | add x y hx hy => simp only [map_add,hx,hy]
  let E : Q ≃+* (B ⊗[Polynomial K] B) :=
    { forward with
      invFun := back
      left_inv := hleft
      right_inv := hright }
  exact ⟨E,fun a c => (hforward (a ⊗ₜ[K] c)).trans (hf a c)⟩

end VasiuICM
#print axioms VasiuICM.polynomial_relativeTensor_quotient

