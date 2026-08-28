import RequestProject.Verified.FourFactorTensorPermutation

/-!
# Four-factor permutation action compatibility

This proves the generic permutation compatibility needed to reorder the four carrier
factors of `π₀`, `B`, and `B*` in §3.2 of
`Vasiu_integral_models_streamlined.tex`.
-/

open TensorProduct

universe uK uA uB uC uD
variable (k : Type uK) [CommRing k]
variable (A : Type uA) [AddCommGroup A] [Module k A]
variable (B : Type uB) [AddCommGroup B] [Module k B]
variable (C : Type uC) [AddCommGroup C] [Module k C]
variable (D : Type uD) [AddCommGroup D] [Module k D]

/-- Leibniz sum of two endomorphisms on an ordinary tensor product. -/
noncomputable def tensorPairAction (f : Module.End k A) (g : Module.End k B) :
    Module.End k (TensorProduct k A B) :=
  LinearMap.rTensorHom B f + LinearMap.lTensorHom A g

/-- Pure-tensor formula for the ordinary two-factor Leibniz action. -/
@[simp] theorem tensorPairAction_tmul (f : Module.End k A) (g : Module.End k B)
    (a : A) (b : B) :
    tensorPairAction k A B f g (a ⊗ₜ[k] b) = f a ⊗ₜ[k] b + a ⊗ₜ[k] g b := by rfl

/-- **The grouped tensor commutor used by the Killing carrier in §3.2 is equivariant.**
It exchanges the two factors together with their Leibniz actions. -/
theorem tensorProductComm_action_compatible
    (fA : Module.End k A) (fB : Module.End k B)
    (z : TensorProduct k A B) :
    TensorProduct.comm k A B (tensorPairAction k A B fA fB z) =
      tensorPairAction k B A fB fA (TensorProduct.comm k A B z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorPairAction_tmul]; abel
  | add x y hx hy => simp [hx, hy]

#print axioms tensorProductComm_action_compatible

/-- The four-factor interchange in §3.2 permutes the corresponding slot actions. -/
theorem tensorFourInterchangeEquiv_action_compatible
    (fA : Module.End k A) (fB : Module.End k B)
    (fC : Module.End k C) (fD : Module.End k D)
    (z : TensorProduct k (TensorProduct k A B) (TensorProduct k C D)) :
    tensorFourInterchangeEquiv k A B C D
      (tensorPairAction k (TensorProduct k A B) (TensorProduct k C D)
        (tensorPairAction k A B fA fB) (tensorPairAction k C D fC fD) z) =
    tensorPairAction k (TensorProduct k A C) (TensorProduct k B D)
      (tensorPairAction k A C fA fC) (tensorPairAction k B D fB fD)
      (tensorFourInterchangeEquiv k A B C D z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul c d =>
        simp [tensorPairAction_tmul, tensorFourInterchangeEquiv_tmul]
        simp only [LinearEquiv.map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
        simp [tensorFourInterchangeEquiv_tmul]
        abel
      | add x' y' hx' hy' =>
        conv_lhs => rw [show (a ⊗ₜ[k] b) ⊗ₜ[k] (x' + y') = (a ⊗ₜ[k] b) ⊗ₜ[k] x' + (a ⊗ₜ[k] b) ⊗ₜ[k] y' from TensorProduct.tmul_add _ _ _]
        simp only [LinearMap.map_add]
        conv_rhs => rw [show (a ⊗ₜ[k] b) ⊗ₜ[k] (x' + y') = (a ⊗ₜ[k] b) ⊗ₜ[k] x' + (a ⊗ₜ[k] b) ⊗ₜ[k] y' from TensorProduct.tmul_add _ _ _]
        simp only [LinearEquiv.map_add]
        rw [hx', hy']
        simp only [LinearMap.map_add]
    | add x' y' hx' hy' =>
        conv_lhs => rw [show (x' + y') ⊗ₜ[k] y = x' ⊗ₜ[k] y + y' ⊗ₜ[k] y from TensorProduct.add_tmul _ _ _]
        simp only [LinearMap.map_add]
        conv_rhs => rw [show (x' + y') ⊗ₜ[k] y = x' ⊗ₜ[k] y + y' ⊗ₜ[k] y from TensorProduct.add_tmul _ _ _]
        simp only [LinearEquiv.map_add]
        rw [hx', hy']
        simp only [LinearMap.map_add]
  | add x y hx hy => simp [hx, hy]

/-- The projector's outer/inner permutation in §3.2 permutes its slot actions. -/
theorem tensorFourOuterInnerEquiv_action_compatible
    (fA : Module.End k A) (fB : Module.End k B)
    (fC : Module.End k C) (fD : Module.End k D)
    (z : TensorProduct k (TensorProduct k A B) (TensorProduct k C D)) :
    tensorFourOuterInnerEquiv k A B C D
      (tensorPairAction k (TensorProduct k A B) (TensorProduct k C D)
        (tensorPairAction k A B fA fB) (tensorPairAction k C D fC fD) z) =
    tensorPairAction k (TensorProduct k A D) (TensorProduct k B C)
      (tensorPairAction k A D fA fD) (tensorPairAction k B C fB fC)
      (tensorFourOuterInnerEquiv k A B C D z) := by
  have heq : ∀ (a : A) (b : B) (c : C) (d : D),
      tensorFourOuterInnerEquiv k A B C D
        (tensorPairAction k (TensorProduct k A B) (TensorProduct k C D)
          (tensorPairAction k A B fA fB) (tensorPairAction k C D fC fD) ((a ⊗ₜ[k] b) ⊗ₜ[k] (c ⊗ₜ[k] d))) =
      tensorPairAction k (TensorProduct k A D) (TensorProduct k B C)
        (tensorPairAction k A D fA fD) (tensorPairAction k B C fB fC)
        (tensorFourOuterInnerEquiv k A B C D ((a ⊗ₜ[k] b) ⊗ₜ[k] (c ⊗ₜ[k] d))) := by
    intro a b c d
    simp [tensorPairAction_tmul, tensorFourOuterInnerEquiv_tmul, add_tmul, tmul_add]
    abel
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul =>
    rename_i x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul =>
      rename_i a b ih
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul =>
        rename_i c d
        simp_all [tensorPairAction_tmul, tensorFourOuterInnerEquiv_tmul, add_tmul, tmul_add]
      | add u v hu hv =>
        rw [TensorProduct.tmul_add]
        simp_all [LinearMap.map_add]
    | add u v hu hv =>
        rw [TensorProduct.add_tmul]
        simp_all [LinearMap.map_add]
  | add x y hx hy =>
        simp only [map_add]
        rw [hx, hy]
