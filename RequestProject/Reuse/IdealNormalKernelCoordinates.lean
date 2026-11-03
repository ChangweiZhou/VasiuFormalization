import RequestProject.Reuse.IdealNormalSubmoduleOperators

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (p : ℕ) (I K : Ideal A) (hKI : K ≤ I)
  (σ : A →+* A) (D : I →ₛₗ[σ] A) (T : K →ₛₗ[σ] K)
  (l t : Type*)
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

/-- The literal ambient vector; no scalar action is changed. -/
def idealNormalKernelVector (x : (l → K) × (t → K)) : P :=
  (fun i => (x.1 i : A), fun j => (x.2 j : A))

/-- Kernel-valued vectors lie in the same normal submodule because K is contained in I. -/
def idealNormalKernelSubmoduleVector (x : (l → K) × (t → K)) : Q :=
  idealNormalCoordinateEquiv A I l t
    (fun i => (x.1 i : A), fun j => ⟨(x.2 j : A), hKI (x.2 j).property⟩)

theorem idealNormalKernelSubmoduleVector_coe (x : (l → K) × (t → K)) :
    (idealNormalKernelSubmoduleVector A I K hKI l t x : P) =
      idealNormalKernelVector A K l t x := rfl

/-- First kernel-coordinate identity for the original literal normal divided operator. -/
theorem idealNormalSubmoduleDivided_kernel_coordinates
    (hσ : ∀ z : K, σ (z : A) = (p:A) * (T z : A))
    (hD : ∀ z : K, D ⟨(z:A), hKI z.property⟩ = (T z : A))
    (U : P ≃ₗ[A] P) (x : (l → K) × (t → K)) :
    idealNormalSubmoduleDivided A I σ D l t U
        (idealNormalKernelSubmoduleVector A I K hKI l t x) =
      U (fun i => (p:A) * (T (x.1 i) : A), fun j => (T (x.2 j) : A)) := by
  unfold idealNormalKernelSubmoduleVector
  rw [idealNormalSubmoduleDivided_coordinate]
  change U _ = U _
  apply congrArg U
  apply Prod.ext <;> funext i
  · exact hσ (x.1 i)
  · exact hD (x.2 i)

/-- The same original Frobenius operator, with theta=p; no kernel vanishing is assumed. -/
theorem idealNormalFrobenius_kernel_coordinates
    (hσ : ∀ z : K, σ (z : A) = (p:A) * (T z : A))
    (U : P ≃ₗ[A] P) (x : (l → K) × (t → K)) :
    idealNormalFrobenius A σ (p:A) l t U (idealNormalKernelVector A K l t x) =
      U (fun i => (p:A)^2 * (T (x.1 i) : A),
        fun j => (p:A) * (T (x.2 j) : A)) := by
  change U _ = U _
  apply congrArg U
  apply Prod.ext <;> funext i
  · change (p:A) * σ (x.1 i : A) = (p:A)^2 * (T (x.1 i) : A)
    rw [hσ, pow_two, mul_assoc]
  · exact hσ (x.2 i)

end VasiuICM
