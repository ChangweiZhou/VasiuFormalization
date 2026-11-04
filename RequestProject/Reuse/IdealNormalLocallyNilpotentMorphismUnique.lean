import RequestProject.Reuse.IdealNormalKernelMorphismZero
import RequestProject.Reuse.IdealNormalMorphismRepresentationForward
import RequestProject.Reuse.IdealNormalGivenRepresentationReadback
import RequestProject.Reuse.FiniteCoordinateKernelMembership

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (p : ℕ) (I : Ideal A) (hKI : RingHom.ker r ≤ I)
  (σ : A →+* A) (D : I →ₛₗ[σ] A)
  (T : RingHom.ker r →ₛₗ[σ] RingHom.ker r)
  (l t l2 t2 : Type*) [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
local notation "P" => ((l → A) × (t → A))
local notation "P2" => ((l2 → A) × (t2 → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
local notation "Q2" => LinearMap.range (idealNormalInclusion A I l2 t2)

/-- Equal reductions of genuine normal morphisms force equality. Kernel range and
representation compatibility of the difference are derived, not assumed. -/
theorem idealNormalLocallyNilpotent_morphism_unique
    (hσ : ∀ z : RingHom.ker r, σ (z:A) = (p:A)*(T z:A))
    (hD : ∀ z : RingHom.ker r, D ⟨(z:A),hKI z.property⟩ = (T z:A))
    (hT : ∀ z : RingHom.ker r, ∃ s : ℕ, T^[s] z = 0)
    (U : P ≃ₗ[A] P) (U2 : P2 ≃ₗ[A] P2)
    (f1 f2 : P →ₗ[A] P2) (fq1 fq2 : Q →ₗ[A] Q2)
    (hc1 : ∀ q : Q, (fq1 q : P2) = f1 (q:P))
    (hc2 : ∀ q : Q, (fq2 q : P2) = f2 (q:P))
    (hD1 : f1.comp (idealNormalSubmoduleDivided A I σ D l t U) =
      (idealNormalSubmoduleDivided A I σ D l2 t2 U2).comp fq1)
    (hD2 : f2.comp (idealNormalSubmoduleDivided A I σ D l t U) =
      (idealNormalSubmoduleDivided A I σ D l2 t2 U2).comp fq2)
    (hF1 : f1.comp (idealNormalFrobenius A σ (p:A) l t U) =
      (idealNormalFrobenius A σ (p:A) l2 t2 U2).comp f1)
    (hF2 : f2.comp (idealNormalFrobenius A σ (p:A) l t U) =
      (idealNormalFrobenius A σ (p:A) l2 t2 U2).comp f2)
    (hred : ∀ v : P, finiteCoordinateReduction A B r l2 t2 (f1 v) =
      finiteCoordinateReduction A B r l2 t2 (f2 v)) :
    f1 = f2 ∧ fq1 = fq2 := by
  let d := f1-f2
  let dq := fq1-fq2
  have hcoe : ∀ q : Q, (dq q : P2) = d (q:P) := by
    intro q
    change (fq1 q : P2) - (fq2 q : P2) = f1 (q:P) - f2 (q:P)
    exact congrArg₂ (fun aa bb : P2 => aa-bb) (hc1 q) (hc2 q)
  have hker : ∀ v : P, d v ∈ RingHom.ker r • (⊤ : Submodule A P2) := by
    intro v
    apply (finiteCoordinateReduction_mem_kernel_product A B r l2 t2 (d v)).mpr
    change finiteCoordinateReduction A B r l2 t2 (f1 v-f2 v) = 0
    rw [map_sub,hred,sub_self]
  have hd : d.comp (idealNormalSubmoduleDivided A I σ D l t U) =
      (idealNormalSubmoduleDivided A I σ D l2 t2 U2).comp dq := by
    apply LinearMap.ext
    intro q
    have h1 := congrArg (fun m : Q →ₛₗ[σ] P2 => m q) hD1
    have h2 := congrArg (fun m : Q →ₛₗ[σ] P2 => m q) hD2
    change f1 (idealNormalSubmoduleDivided A I σ D l t U q) -
      f2 (idealNormalSubmoduleDivided A I σ D l t U q) =
      idealNormalSubmoduleDivided A I σ D l2 t2 U2 (fq1 q-fq2 q)
    have hs := map_sub (idealNormalSubmoduleDivided A I σ D l2 t2 U2) (fq1 q) (fq2 q)
    exact (congrArg₂ (fun aa bb : P2 => aa-bb) h1 h2).trans hs.symm
  have hf : d.comp (idealNormalFrobenius A σ (p:A) l t U) =
      (idealNormalFrobenius A σ (p:A) l2 t2 U2).comp d := by
    apply LinearMap.ext
    intro v
    have h1 := congrArg (fun m : P →ₛₗ[σ] P2 => m v) hF1
    have h2 := congrArg (fun m : P →ₛₗ[σ] P2 => m v) hF2
    change f1 (idealNormalFrobenius A σ (p:A) l t U v) -
      f2 (idealNormalFrobenius A σ (p:A) l t U v) =
      idealNormalFrobenius A σ (p:A) l2 t2 U2 (f1 v-f2 v)
    have hs := map_sub (idealNormalFrobenius A σ (p:A) l2 t2 U2) (f1 v) (f2 v)
    exact (congrArg₂ (fun aa bb : P2 => aa-bb) h1 h2).trans hs.symm
  have hr := idealNormalMorphism_representation_of_laws A I σ l t P2
    (idealNormalSubmoduleDivided A I σ D l t U)
    (idealNormalFrobenius A σ (p:A) l t U) Q2
    (idealNormalSubmoduleDivided A I σ D l2 t2 U2)
    (idealNormalFrobenius A σ (p:A) l2 t2 U2) d dq hd hf
  rw [idealNormalGivenRepresentation_normal A I σ D (p:A) l t U] at hr
  have hz := idealNormalKernelMorphism_eq_zero A p I (RingHom.ker r) hKI σ D T
    l t l2 t2 hσ hD hT U U2 d dq hcoe hker hr
  exact ⟨sub_eq_zero.mp hz.1,sub_eq_zero.mp hz.2⟩
end VasiuICM
