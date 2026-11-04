import RequestProject.Reuse.IdealNormalFeedbackValue

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (p : ℕ) (I K : Ideal A) (hKI : K ≤ I)
  (σ : A →+* A) (D : I →ₛₗ[σ] A) (T : K →ₛₗ[σ] K)
  (l t l' t' : Type*) [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
local notation "P" => ((l → A) × (t → A))
local notation "P'" => ((l' → A) × (t' → A))
local notation "b" => Module.Basis.prod (Pi.basisFun A l) (Pi.basisFun A t)
local notation "b'" => Module.Basis.prod (Pi.basisFun A l') (Pi.basisFun A t')
local notation "C" => l ⊕ t
local notation "R" => l' ⊕ t'

def idealNormalKernelMapCoordinates (d : P →ₗ[A] P')
    (hd : ∀ j i, (b').repr (d (b j)) i ∈ K) : C × R → K :=
  fun ji => ⟨(b').repr (d (b ji.1)) ji.2, hd ji.1 ji.2⟩

theorem idealNormalKernelColumnMap_repr (x : C × R → K) (j : C) (i : R) :
    (b').repr (idealNormalKernelColumnMap A K l t l' t'
      (idealNormalFeedbackColumns A K l t l' t' x) (b j)) i = (x (j,i):A) := by
  rw [idealNormalKernelColumnMap_basis]
  cases i <;> simp [idealNormalKernelVector, idealNormalFeedbackColumns, Pi.basisFun_repr]

variable (hσ : ∀ z : K, σ (z:A) = (p:A)*(T z:A))
  (hD : ∀ z : K, D ⟨(z:A),hKI z.property⟩ = (T z:A))

include hσ hD in
/-- A coordinate correction equation implies an equality of the original linear maps on all inputs. -/
theorem idealNormalFeedback_reconstruction
    (U : P ≃ₗ[A] P) (U' : P' ≃ₗ[A] P') (d : P →ₗ[A] P')
    (hd : ∀ j i, (b').repr (d (b j)) i ∈ K) (x : C × R → K)
    (hx : x - idealNormalFeedbackValue A p K σ T l t l' t' U U' x =
      idealNormalKernelMapCoordinates A K l t l' t' d hd) :
    idealNormalKernelColumnMap A K l t l' t' (idealNormalFeedbackColumns A K l t l' t' x) -
      idealNormalFeedbackLinearMap A p I K hKI σ D l t l' t' U U' x = d := by
  apply (b).ext
  intro j
  apply (b').repr.injective
  ext i
  have he := congrArg (fun z : K => (z:A)) (congrFun hx (j,i))
  change (x (j,i):A) - (idealNormalFeedbackValue A p K σ T l t l' t' U U' x (j,i):A) =
    (b').repr (d (b j)) i at he
  have hc := idealNormalKernelColumnMap_repr A K l t l' t' x j i
  have hf := idealNormalFeedbackValue_coe A p I K hKI σ D T l t l' t' hσ hD U U' x j i
  calc
    _ = (b').repr (idealNormalKernelColumnMap A K l t l' t'
          (idealNormalFeedbackColumns A K l t l' t' x) (b j)) i -
        (b').repr (idealNormalFeedbackLinearMap A p I K hKI σ D l t l' t' U U' x (b j)) i := by
      simp only [LinearMap.sub_apply, map_sub, Finsupp.sub_apply]
    _ = (x (j,i):A) - (idealNormalFeedbackValue A p K σ T l t l' t' U U' x (j,i):A) :=
      congrArg₂ (fun aa bb : A => aa-bb) hc hf.symm
    _ = (b').repr (d (b j)) i := he

end VasiuICM
