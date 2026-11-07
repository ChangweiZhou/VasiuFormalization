import RequestProject.Reuse.TruncatedPolynomialNilEvaluationTargetNaturality
import RequestProject.Reuse.AugmentationNilAlgebraProduct
import RequestProject.Reuse.AnnihilatedIdealAddition

/-!
Bounded evaluation and addition along an annihilated image, in the actual
nonunital algebras. All evaluations use one explicit truncation degree. The
product bound is derived from the two original bounds at that same exponent.
No Vasiu G-object, coordinate fiber identity, representation theorem, supplied
evaluation identity, injectivity of ι, or zero-multiplication replacement occurs.
-/
noncomputable section
namespace VasiuICM.TruncatedPolynomialNilEvaluation
open TruncatedPolynomialNilAlgebra AugmentationNilAlgebra
universe uA uσ uN uI
variable (A : Type uA) [CommRing A] (σ : Type uσ)
  (N : AugmentationNilAlgebra.{uA,uN} A)
  (I : AugmentationNilAlgebra.{uA,uI} A)

/-- The same explicit augmentation exponent suffices for the genuine product.
The native Unitization projections jointly detect zero; neither is injective. -/
theorem productBound (n : ℕ)
    (hN : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)) ^ (n + 1) = ⊥)
    (hI : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A I)) ^ (n + 1) = ⊥) :
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (product N I))) ^ (n + 1) = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  apply Ideal.mem_bot.mpr
  apply VasiuNilpotentSplitTest.product_joint_zero A N I z
  · apply Ideal.mem_bot.mp
    rw [← hN]
    exact VasiuNilpotentSplitTest.augmentation_power_image_le A (N × I) N
      (NonUnitalAlgHom.fst A N I) (n + 1) (Ideal.mem_map_of_mem _ hz)
  · apply Ideal.mem_bot.mp
    rw [← hI]
    exact VasiuNilpotentSplitTest.augmentation_power_image_le A (N × I) I
      (NonUnitalAlgHom.snd A N I) (n + 1) (Ideal.mem_map_of_mem _ hz)

variable (x : σ → N) (i : σ → I) (n : ℕ)
  (hP : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (product N I))) ^ (n + 1) = ⊥)
  (hN : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)) ^ (n + 1) = ⊥)
  (hI : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A I)) ^ (n + 1) = ⊥)

/-- First projection of actual product evaluation, as equality of native homs. -/
theorem evaluation_product_fst :
    (productFst N I).comp
        (evaluation A σ (product N I) (fun j => (x j, i j)) n hP) =
      evaluation A σ N x n hN :=
  evaluation_natural A σ (product N I) N (productFst N I)
    (fun j => (x j, i j)) n hP hN

/-- Second projection of actual product evaluation, as equality of native homs. -/
theorem evaluation_product_snd :
    (productSnd N I).comp
        (evaluation A σ (product N I) (fun j => (x j, i j)) n hP) =
      evaluation A σ I i n hI :=
  evaluation_natural A σ (product N I) I (productSnd N I)
    (fun j => (x j, i j)) n hP hI

theorem evaluation_product_fst_apply (p : object A σ n) :
    (evaluation A σ (product N I) (fun j => (x j, i j)) n hP p).1 =
      evaluation A σ N x n hN p :=
  DFunLike.congr_fun (evaluation_product_fst A σ N I x i n hP hN) p

theorem evaluation_product_snd_apply (p : object A σ n) :
    (evaluation A σ (product N I) (fun j => (x j, i j)) n hP p).2 =
      evaluation A σ I i n hI p :=
  DFunLike.congr_fun (evaluation_product_snd A σ N I x i n hP hI) p

variable (ι : I →ₙₐ[A] N) (h : ∀ a b, a * ι b = 0)

/-- The main identity is an equality of actual NonUnitalAlgHom values.
It is a specialization of checked target naturality to the actual addition map. -/
theorem evaluation_annihilated_addition :
    evaluation A σ N (fun j => x j + ι (i j)) n hN =
      (annihilatedIdealAddition A N I ι h).comp
        (evaluation A σ (product N I) (fun j => (x j, i j)) n hP) :=
  (evaluation_natural A σ (product N I) N
    (annihilatedIdealAddition A N I ι h) (fun j => (x j, i j)) n hP hN).symm

theorem evaluation_annihilated_addition_apply (p : object A σ n) :
    evaluation A σ N (fun j => x j + ι (i j)) n hN p =
      annihilatedIdealAddition A N I ι h
        (evaluation A σ (product N I) (fun j => (x j, i j)) n hP p) :=
  DFunLike.congr_fun (evaluation_annihilated_addition A σ N I x i n hP hN ι h) p

include hP h in
/-- Native projection readbacks identify the two separate evaluations.
This is a consequence, not an assumption used to construct the addition map. -/
theorem evaluation_annihilated_addition_components (p : object A σ n) :
    evaluation A σ N (fun j => x j + ι (i j)) n hN p =
      evaluation A σ N x n hN p + ι (evaluation A σ I i n hI p) := by
  rw [evaluation_annihilated_addition_apply A σ N I x i n hP hN ι h p]
  change (evaluation A σ (product N I) (fun j => (x j, i j)) n hP p).1 +
    ι (evaluation A σ (product N I) (fun j => (x j, i j)) n hP p).2 = _
  rw [evaluation_product_fst_apply A σ N I x i n hP hN p,
    evaluation_product_snd_apply A σ N I x i n hP hI p]

/-- No separate product bound is required when both original bounds are explicit. -/
theorem evaluation_annihilated_addition_commonBound :
    evaluation A σ N (fun j => x j + ι (i j)) n hN =
      (annihilatedIdealAddition A N I ι h).comp
        (evaluation A σ (product N I) (fun j => (x j, i j)) n
          (productBound A N I n hN hI)) :=
  evaluation_annihilated_addition A σ N I x i n (productBound A N I n hN hI) hN ι h

end VasiuICM.TruncatedPolynomialNilEvaluation
