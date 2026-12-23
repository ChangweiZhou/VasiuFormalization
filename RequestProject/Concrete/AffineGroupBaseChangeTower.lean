import RequestProject.Concrete.AffineGroupBaseChange

/-!
# Tower compatibility for affine-group base change

For a scalar tower `R -> S -> T`, iterated base change of an affine group has
coordinate Hopf algebra `T tensor[S] (S tensor[R] O(G))`.  This module records
the canonical cancellation of the intermediate base as a bialgebra
equivalence, together with the corresponding transport of base-changed Hopf
ideals and closed subgroups.
-/

namespace VasiuICM

universe uR uS uT uG

open scoped TensorProduct

namespace AffineGroupHopf

variable {R : Type uR} [CommRing R]
variable (S : Type uS) [CommRing S] [Algebra R S]
variable (T : Type uT) [CommRing T] [Algebra R T] [Algebra S T]
variable [IsScalarTower R S T]
variable (G : AffineGroupHopf.{uR, uG} R)

/-- The algebra equivalence cancelling the middle ring in a scalar tower. -/
private noncomputable def baseChangeTowerCancel :
    ((G.baseChange S).baseChange T).Coord ≃ₐ[T]
      (G.baseChange T).Coord :=
  Algebra.TensorProduct.cancelBaseChange R S T T G.Coord

/-- The map induced by tower cancellation on tensor squares. -/
private noncomputable def baseChangeTowerTensorSquareMap :
    (((G.baseChange S).baseChange T).Coord ⊗[T]
        ((G.baseChange S).baseChange T).Coord) →ₐ[T]
      ((G.baseChange T).Coord ⊗[T] (G.baseChange T).Coord) :=
  Algebra.TensorProduct.map
    (baseChangeTowerCancel S T G).toAlgHom
    (baseChangeTowerCancel S T G).toAlgHom

/-- Proof plumbing for `baseChangeTowerBialgEquiv`: cancellation preserves the
counit. -/
private theorem baseChangeTower_counit :
    (Bialgebra.counitAlgHom T (G.baseChange T).Coord).comp
        (baseChangeTowerCancel S T G).toAlgHom =
      Bialgebra.counitAlgHom T ((G.baseChange S).baseChange T).Coord := by
  refine Algebra.TensorProduct.ext (by ext) ?_
  refine AlgHom.restrictScalars_injective S ?_
  refine Algebra.TensorProduct.ext (by ext) (by
    ext; simp [baseChangeTowerCancel, Algebra.smul_def, IsScalarTower.algebraMap_apply R S T])

/-- Tensor-square calculation used by `baseChangeTower_comul`.  Keeping it as
a separate declaration prevents the bialgebra compatibility proof from asking
the elaborator to normalize the full calculation under several nested extensionality
steps. -/
private theorem baseChangeTower_tensorSquare
    (q : G.Coord ⊗[R] G.Coord) :
    (Algebra.TensorProduct.map
        (Algebra.TensorProduct.cancelBaseChange R S T T G.Coord).toAlgHom
        (Algebra.TensorProduct.cancelBaseChange R S T T G.Coord).toAlgHom)
      ((TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
          S T S T T T
          (S ⊗[R] G.Coord) (S ⊗[R] G.Coord))
        (((1 : T) ⊗ₜ[T] (1 : T)) ⊗ₜ[S]
          ((TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
              R S R S S S G.Coord G.Coord)
            (((1 : S) ⊗ₜ[S] (1 : S)) ⊗ₜ[R] q)))) =
      (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
          R T R T T T G.Coord G.Coord)
        (((1 : T) ⊗ₜ[T] (1 : T)) ⊗ₜ[R] q) := by
  induction q using TensorProduct.induction_on with
  | zero => rfl
  | tmul a b =>
    rw [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      Algebra.TensorProduct.map_tmul]
    change
      (Algebra.TensorProduct.cancelBaseChange R S T T G.Coord
          ((1 : T) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] a))) ⊗ₜ[T]
        (Algebra.TensorProduct.cancelBaseChange R S T T G.Coord
          ((1 : T) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] b))) = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul,
      Algebra.TensorProduct.cancelBaseChange_tmul,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
    rw [one_smul]
  | add q₁ q₂ h₁ h₂ =>
    rw [TensorProduct.tmul_add]
    rw [(TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
      R S R S S S G.Coord G.Coord).map_add]
    rw [TensorProduct.tmul_add]
    rw [(TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
      S T S T T T (S ⊗[R] G.Coord) (S ⊗[R] G.Coord)).map_add]
    rw [map_add]
    rw [TensorProduct.tmul_add]
    rw [(TensorProduct.AlgebraTensorModule.tensorTensorTensorComm
      R T R T T T G.Coord G.Coord).map_add]
    rw [h₁, h₂]

set_option maxHeartbeats 200000 in
/-- Iterated affine-group base change agrees with direct base change as a
bialgebra over the final base. -/
noncomputable def baseChangeTowerBialgEquiv :
    ((G.baseChange S).baseChange T).Coord ≃ₐc[T]
      (G.baseChange T).Coord :=
  BialgEquiv.ofAlgEquiv
    (baseChangeTowerCancel S T G)
    (baseChangeTower_counit S T G)
    (by
      letI : Algebra S (G.baseChange T).Coord :=
        ((algebraMap T (G.baseChange T).Coord).comp
          (algebraMap S T)).toAlgebra
      letI : IsScalarTower S T (G.baseChange T).Coord :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      letI : IsScalarTower R S (G.baseChange T).Coord :=
        IsScalarTower.of_algebraMap_eq fun r => by
          change algebraMap R T r ⊗ₜ[R] 1 =
            algebraMap S T (algebraMap R S r) ⊗ₜ[R] 1
          rw [IsScalarTower.algebraMap_apply R S T]
      refine Algebra.TensorProduct.ext (by ext) ?_
      refine AlgHom.restrictScalars_injective S ?_
      refine Algebra.TensorProduct.ext (by ext) ?_
      ext x
      simpa [baseChangeTowerCancel, baseChangeTowerTensorSquareMap] using!
        (baseChangeTower_tensorSquare S T G (Coalgebra.comul (R := R) x)))

@[simp]
theorem baseChangeTowerBialgEquiv_tmul
    (t : T) (s : S) (a : G.Coord) :
    baseChangeTowerBialgEquiv S T G (t ⊗ₜ[S] (s ⊗ₜ[R] a)) =
      (algebraMap S T s * t) ⊗ₜ[R] a := by
  change baseChangeTowerCancel S T G (t ⊗ₜ[S] (s ⊗ₜ[R] a)) = _
  simp [baseChangeTowerCancel, Algebra.smul_def, mul_comm]

end AffineGroupHopf

end VasiuICM

#print axioms VasiuICM.AffineGroupHopf.baseChangeTowerBialgEquiv
#print axioms VasiuICM.AffineGroupHopf.baseChangeTowerBialgEquiv_tmul
