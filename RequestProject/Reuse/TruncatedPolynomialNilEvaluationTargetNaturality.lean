import RequestProject.Reuse.TruncatedPolynomialNilEvaluation

/-! M1907 compiler-free draft. Naturality for an actual target algebra morphism.
Both explicit target bounds are supplied independently. No target bound is
inferred from a morphism, and no ideal generator-ext axiom is introduced. -/
noncomputable section
namespace VasiuICM.TruncatedPolynomialNilEvaluation
open TruncatedPolynomialNilAlgebra
universe uA uσ uX uY
variable (A : Type uA) [CommRing A] (σ : Type uσ)
  (X : AugmentationNilAlgebra.{uA,uX} A)
  (Y : AugmentationNilAlgebra.{uA,uY} A)
  (φ : X →ₙₐ[A] Y)

/-- Literal native Unitization lift, retaining the original target product and action. -/
def unitizationMap : Unitization A X →ₐ[A] Unitization A Y :=
  Unitization.lift ((Unitization.inrNonUnitalAlgHom A Y).comp φ)

theorem unitizationMap_apply (z : Unitization A X) :
    unitizationMap A X Y φ z =
      algebraMap A (Unitization A Y) z.fst + (φ z.snd : Unitization A Y) := rfl

@[simp] theorem unitizationMap_inr (x : X) :
    unitizationMap A X Y φ (x : Unitization A X) = (φ x : Unitization A Y) := by
  rw [unitizationMap_apply]
  simp only [Unitization.fst_inr, Unitization.snd_inr, map_zero, zero_add]

@[simp] theorem unitizationMap_snd (z : Unitization A X) :
    (unitizationMap A X Y φ z).snd = φ z.snd := by
  rw [unitizationMap_apply]
  simp only [Unitization.snd_add, Unitization.algebraMap_eq_inl,
    Unitization.snd_inl, Unitization.snd_inr, zero_add]

variable (v : σ → X)

/-- Polynomial naturality is the native aeval composition theorem. -/
theorem polynomialEval_natural :
    (unitizationMap A X Y φ).comp (polynomialEval A σ X v) =
      polynomialEval A σ Y (fun i => φ (v i)) := by
  unfold polynomialEval
  rw [MvPolynomial.comp_aeval]
  simp only [unitizationMap_inr]

variable (n : ℕ)
  (hX : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X)) ^ (n + 1) = ⊥)
  (hY : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y)) ^ (n + 1) = ⊥)

theorem ambientEval_natural_apply (q : quotient A σ n) :
    unitizationMap A X Y φ (ambientEval A σ X v n hX q) =
      ambientEval A σ Y (fun i => φ (v i)) n hY q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact DFunLike.congr_fun (polynomialEval_natural A σ X Y φ v) p

theorem ambientEval_natural :
    (unitizationMap A X Y φ).comp (ambientEval A σ X v n hX) =
      ambientEval A σ Y (fun i => φ (v i)) n hY := by
  apply DFunLike.ext
  intro q
  exact ambientEval_natural_apply A σ X Y φ v n hX hY q

/-- Taking snd is justified by the literal lifted map's readback, not global injectivity. -/
theorem evaluation_natural_apply (x : object A σ n) :
    φ (evaluation A σ X v n hX x) =
      evaluation A σ Y (fun i => φ (v i)) n hY x := by
  have h := congrArg (fun x : Unitization _ _ => x.snd)
    (ambientEval_natural_apply A σ X Y φ v n hX hY (x : quotient A σ n))
  rw [unitizationMap_snd] at h
  exact h

theorem evaluation_natural :
    φ.comp (evaluation A σ X v n hX) =
      evaluation A σ Y (fun i => φ (v i)) n hY := by
  apply DFunLike.ext
  intro x
  exact evaluation_natural_apply A σ X Y φ v n hX hY x

end VasiuICM.TruncatedPolynomialNilEvaluation

set_option pp.universes true
set_option pp.explicit true
#check @VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap
#check @VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap_inr
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap_inr
#check @VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap_snd
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.unitizationMap_snd
#check @VasiuICM.TruncatedPolynomialNilEvaluation.polynomialEval_natural
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.polynomialEval_natural
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_natural_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_natural_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_natural
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.ambientEval_natural
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_natural_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_natural_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_natural
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_natural
