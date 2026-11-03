import RequestProject.Reuse.IdealNormalKernelColumnMap
import RequestProject.Reuse.IdealNormalTargetRepresentation

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (p : ℕ) (I K : Ideal A) (hKI : K ≤ I)
  (σ : A →+* A) (D : I →ₛₗ[σ] A) (T : K →ₛₗ[σ] K)
  (l t l' t' : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))
local notation "P'" => ((l' → A) × (t' → A))
local notation "KP'" => ((l' → K) × (t' → K))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
local notation "Q'" => LinearMap.range (idealNormalInclusion A I l' t')

/-- The actual normal representation of a produced kernel-column map and its restriction. -/
def idealNormalKernelColumnRepresentation (U' : P' ≃ₗ[A] P') (x : l ⊕ t → KP') :
    P →ₛₗ[σ] P' :=
  idealNormalTargetRepresentation A I σ l t P'
    ((idealNormalSubmoduleDivided A I σ D l' t' U').comp
      (idealNormalKernelColumnRestriction A I K hKI l t l' t' x))
    ((idealNormalFrobenius A σ (p:A) l' t' U').comp
      (idealNormalKernelColumnMap A K l t l' t' x))

variable (hσ : ∀ z : K, σ (z : A) = (p:A) * (T z : A))
  (hD : ∀ z : K, D ⟨(z:A), hKI z.property⟩ = (T z : A))

include hσ hD in
theorem idealNormalKernelColumnRepresentation_left
    (U' : P' ≃ₗ[A] P') (x : l ⊕ t → KP') (c : l) :
    idealNormalKernelColumnRepresentation A p I K hKI σ D l t l' t' U' x
        (((Pi.basisFun A l).prod (Pi.basisFun A t)) (Sum.inl c)) =
      U' (fun i => (p:A) * (T ((x (Sum.inl c)).1 i) : A),
        fun j => (T ((x (Sum.inl c)).2 j) : A)) := by
  have hcol := idealNormalKernelColumnMap_basis A K l t l' t' x (Sum.inl c)
  simp only [Module.Basis.prod_apply, Function.comp_apply, Sum.elim_inl, LinearMap.inl_apply] at hcol ⊢
  have he : idealNormalKernelColumnRestriction A I K hKI l t l' t' x
      (idealNormalCoordinateEquiv A I l t ((Pi.basisFun A l) c,0)) =
      idealNormalKernelSubmoduleVector A I K hKI l' t' (x (Sum.inl c)) := by
    apply Subtype.ext
    exact hcol
  change idealNormalTargetRepresentation A I σ l t P' _ _ ((Pi.basisFun A l) c,0) = _
  rw [idealNormalTargetRepresentation_left]
  change idealNormalSubmoduleDivided A I σ D l' t' U'
    (idealNormalKernelColumnRestriction A I K hKI l t l' t' x
      (idealNormalCoordinateEquiv A I l t ((Pi.basisFun A l) c,0))) = _
  have hd := congrArg (idealNormalSubmoduleDivided A I σ D l' t' U') he
  exact hd.trans (idealNormalSubmoduleDivided_kernel_coordinates A p I K hKI σ D T l' t'
    hσ hD U' (x (Sum.inl c)))

include hσ in
 theorem idealNormalKernelColumnRepresentation_right
    (U' : P' ≃ₗ[A] P') (x : l ⊕ t → KP') (c : t) :
    idealNormalKernelColumnRepresentation A p I K hKI σ D l t l' t' U' x
        (((Pi.basisFun A l).prod (Pi.basisFun A t)) (Sum.inr c)) =
      U' (fun i => (p:A)^2 * (T ((x (Sum.inr c)).1 i) : A),
        fun j => (p:A) * (T ((x (Sum.inr c)).2 j) : A)) := by
  have hcol := idealNormalKernelColumnMap_basis A K l t l' t' x (Sum.inr c)
  simp only [Module.Basis.prod_apply, Function.comp_apply, Sum.elim_inr, LinearMap.inr_apply] at hcol ⊢
  change idealNormalTargetRepresentation A I σ l t P' _ _ (0,(Pi.basisFun A t) c) = _
  rw [idealNormalTargetRepresentation_right]
  change idealNormalFrobenius A σ (p:A) l' t' U'
    (idealNormalKernelColumnMap A K l t l' t' x (0,(Pi.basisFun A t) c)) = _
  have hf := congrArg (idealNormalFrobenius A σ (p:A) l' t' U') hcol
  exact hf.trans (idealNormalFrobenius_kernel_coordinates A p K σ T l' t'
    hσ U' (x (Sum.inr c)))

end VasiuICM
