import RequestProject.Vasiu.FiniteTypeMapEventuallySurjective

/-! A canonical multiplication map μ suffices for coefficient-surjectivity
of the SAME tensor lift; no full tensor base-change equivalence is assumed. -/
noncomputable section
universe u v w z t
open scoped TensorProduct
namespace VasiuICM
variable {K : Type u} {S : Type v} {B : Type w} {C : Type z} {T : Type t}
  [CommRing K] [CommRing S] [CommRing B] [CommRing C] [CommRing T]
  [Algebra K S] [Algebra K B] [Algebra K C] [Algebra K T]

theorem tensorLift_leftCoefficient_surjective
    (l : B →ₐ[K] T) (r : C →ₐ[K] T)
    (h : Function.Surjective (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.map (AlgHom.id S S) l)
      (Algebra.TensorProduct.map (AlgHom.id S S) r) (fun _ _ => Commute.all _ _))) :
    Function.Surjective (Algebra.TensorProduct.map (AlgHom.id S S)
      (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _))) := by
  let θ : B ⊗[K] C →ₐ[K] T := Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
  let F := Algebra.TensorProduct.map (AlgHom.id S S) θ
  let L : S ⊗[K] B →ₐ[S] S ⊗[K] (B ⊗[K] C) :=
    Algebra.TensorProduct.map (AlgHom.id S S)
      (Algebra.TensorProduct.includeLeft : B →ₐ[K] B ⊗[K] C)
  let Q : S ⊗[K] C →ₐ[S] S ⊗[K] (B ⊗[K] C) :=
    Algebra.TensorProduct.map (AlgHom.id S S)
      (Algebra.TensorProduct.includeRight : C →ₐ[K] B ⊗[K] C)
  let μ : (S ⊗[K] B) ⊗[S] (S ⊗[K] C) →ₐ[S] S ⊗[K] (B ⊗[K] C) :=
    Algebra.TensorProduct.lift L Q (fun x y => by exact mul_comm (L x) (Q y))
  have hL : F.comp L = Algebra.TensorProduct.map (AlgHom.id S S) l := by
    apply Algebra.TensorProduct.ext'
    intro s b
    change (s ⊗ₜ[K] θ (b ⊗ₜ[K] (1 : C))) = s ⊗ₜ[K] l b
    simp only [θ,Algebra.TensorProduct.lift_tmul,map_one,mul_one]
  have hQ : F.comp Q = Algebra.TensorProduct.map (AlgHom.id S S) r := by
    apply Algebra.TensorProduct.ext'
    intro s c
    change (s ⊗ₜ[K] θ ((1 : B) ⊗ₜ[K] c)) = s ⊗ₜ[K] r c
    simp only [θ,Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  have he : F.comp μ = Algebra.TensorProduct.lift
      (Algebra.TensorProduct.map (AlgHom.id S S) l)
      (Algebra.TensorProduct.map (AlgHom.id S S) r) (fun _ _ => Commute.all _ _) := by
    apply Algebra.TensorProduct.ext'
    intro x y
    change F (L x * Q y) = _
    rw [map_mul]
    have hx : F (L x) = (Algebra.TensorProduct.map (AlgHom.id S S) l) x :=
      DFunLike.congr_fun hL x
    have hy : F (Q y) = (Algebra.TensorProduct.map (AlgHom.id S S) r) y :=
      DFunLike.congr_fun hQ y
    rw [hx,hy]
    rfl
  intro x
  obtain ⟨z,hz⟩ := h x
  exact ⟨μ z,(DFunLike.congr_fun he z).trans hz⟩

end VasiuICM
#print axioms VasiuICM.tensorLift_leftCoefficient_surjective
