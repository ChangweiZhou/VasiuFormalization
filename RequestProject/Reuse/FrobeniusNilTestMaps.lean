import RequestProject.Reuse.FrobeniusNilTestUnitization
noncomputable section
namespace VasiuFrobeniusNilTest
universe uA uX uY uZ
variable (A : Type uA) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (φ : X →ₙₐ[A] Y)
  (Z : Type uZ) [NonUnitalCommRing Z] [Module A Z]
  [IsScalarTower A Z Z] [SMulCommClass A Z Z]
  (ψ : Y →ₙₐ[A] Z)
local instance nilTwistMapCharX : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
local instance nilTwistMapCharY : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p

def twistHom :
  Carrier A p X →ₙₐ[A] Carrier A p Y := by
  refine {
    toFun := fun x => of A p Y (φ ((of A p X).symm x))
    map_zero' := ?_
    map_add' := ?_
    map_mul' := ?_
    map_smul' := ?_ }
  · intro a x
    change φ ((frobenius A p) a • (of A p X).symm x) = (frobenius A p) a • φ ((of A p X).symm x)
    exact φ.map_smul _ _
  · exact φ.map_zero
  · intro x y
    exact φ.map_add _ _
  · intro x y
    exact φ.map_mul _ _

omit [IsScalarTower A X X] [SMulCommClass A X X] [IsScalarTower A Y Y] [SMulCommClass A Y Y] [IsScalarTower A Z Z] [SMulCommClass A Z Z] in
theorem twistHom_apply :
  ∀ x : Carrier A p X, twistHom A p X Y φ x = of A p Y (φ ((of A p X).symm x)) := by
  intro x
  rfl

omit [IsScalarTower A X X] [SMulCommClass A X X] [IsScalarTower A Y Y] [SMulCommClass A Y Y] [IsScalarTower A Z Z] [SMulCommClass A Z Z] in
theorem twistHom_id :
  twistHom A p X X (NonUnitalAlgHom.id A X) = NonUnitalAlgHom.id A (Carrier A p X) := by
  apply NonUnitalAlgHom.ext
  intro x
  rfl

omit [IsScalarTower A X X] [SMulCommClass A X X] [IsScalarTower A Y Y] [SMulCommClass A Y Y] [IsScalarTower A Z Z] [SMulCommClass A Z Z] in
theorem twistHom_comp :
  (twistHom A p Y Z ψ).comp (twistHom A p X Y φ) = twistHom A p X Z (ψ.comp φ) := by
  apply NonUnitalAlgHom.ext
  intro x
  rfl

theorem twistHom_frobenius :
  (twistHom A p X Y φ).comp (frobeniusHom A p X) = (frobeniusHom A p Y).comp φ := by
  apply NonUnitalAlgHom.ext
  intro x
  change of A p Y (φ (frobeniusValue A p X x)) = of A p Y (frobeniusValue A p Y (φ x))
  apply congrArg (of A p Y)
  apply Unitization.inr_injective (R := A)
  calc
    (φ (frobeniusValue A p X x) : Unitization A Y) =
        VasiuNilpotentSplitTest.map A X Y φ (frobeniusValue A p X x : Unitization A X) :=
      (VasiuNilpotentSplitTest.map_inr A X Y φ _).symm
    _ = VasiuNilpotentSplitTest.map A X Y φ (frobenius (Unitization A X) p (x : Unitization A X)) :=
      congrArg (VasiuNilpotentSplitTest.map A X Y φ) (inr_frobeniusValue A p X x)
    _ = frobenius (Unitization A Y) p (VasiuNilpotentSplitTest.map A X Y φ (x : Unitization A X)) :=
      (VasiuNilpotentSplitTest.map A X Y φ).map_frobenius p _
    _ = frobenius (Unitization A Y) p (φ x : Unitization A Y) :=
      congrArg (frobenius (Unitization A Y) p) (VasiuNilpotentSplitTest.map_inr A X Y φ x)
    _ = (frobeniusValue A p Y (φ x) : Unitization A Y) :=
      (inr_frobeniusValue A p Y (φ x)).symm

theorem theta_natural :
  (theta A p Y).comp (VasiuNilpotentSplitTest.map A (Carrier A p X) (Carrier A p Y) (twistHom A p X Y φ)) = (VasiuNilpotentSplitTest.map A X Y φ).comp (theta A p X) := by
  apply RingHom.ext
  intro x
  apply Unitization.ext
  · simp only [RingHom.comp_apply, theta_fst, VasiuNilpotentSplitTest.map_fst]
  · simp only [RingHom.comp_apply, theta_snd, VasiuNilpotentSplitTest.map_snd, twistHom_apply]
    rfl

theorem phi_natural :
  (VasiuNilpotentSplitTest.map A (Carrier A p X) (Carrier A p Y) (twistHom A p X Y φ)).comp (phi A p X) = (phi A p Y).comp (VasiuNilpotentSplitTest.map A X Y φ) := by
  change (VasiuNilpotentSplitTest.map A (Carrier A p X) (Carrier A p Y) (twistHom A p X Y φ)).comp
      (VasiuNilpotentSplitTest.map A X (Carrier A p X) (frobeniusHom A p X)) =
    (VasiuNilpotentSplitTest.map A Y (Carrier A p Y) (frobeniusHom A p Y)).comp
      (VasiuNilpotentSplitTest.map A X Y φ)
  rw [VasiuNilpotentSplitTest.map_comp, VasiuNilpotentSplitTest.map_comp, twistHom_frobenius]

end VasiuFrobeniusNilTest
