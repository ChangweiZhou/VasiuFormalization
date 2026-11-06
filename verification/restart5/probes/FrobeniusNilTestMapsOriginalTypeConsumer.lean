import RequestProject.Reuse.FrobeniusNilTestMaps
set_option pp.universes true
noncomputable section
namespace VasiuFrobeniusNilTest
namespace NilTwistMapConsumer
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
local instance nilTwistMapConsumerCharX : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
local instance nilTwistMapConsumerCharY : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p

example :
  Carrier A p X →ₙₐ[A] Carrier A p Y := twistHom A p X Y φ

example :
  ∀ x : Carrier A p X, twistHom A p X Y φ x = of A p Y (φ ((of A p X).symm x)) := twistHom_apply A p X Y φ

example :
  twistHom A p X X (NonUnitalAlgHom.id A X) = NonUnitalAlgHom.id A (Carrier A p X) := twistHom_id A p X

example :
  (twistHom A p Y Z ψ).comp (twistHom A p X Y φ) = twistHom A p X Z (ψ.comp φ) := twistHom_comp A p X Y φ Z ψ

example :
  (twistHom A p X Y φ).comp (frobeniusHom A p X) = (frobeniusHom A p Y).comp φ := twistHom_frobenius A p X Y φ

example :
  (theta A p Y).comp (VasiuNilpotentSplitTest.map A (Carrier A p X) (Carrier A p Y) (twistHom A p X Y φ)) = (VasiuNilpotentSplitTest.map A X Y φ).comp (theta A p X) := theta_natural A p X Y φ

example :
  (VasiuNilpotentSplitTest.map A (Carrier A p X) (Carrier A p Y) (twistHom A p X Y φ)).comp (phi A p X) = (phi A p Y).comp (VasiuNilpotentSplitTest.map A X Y φ) := phi_natural A p X Y φ

example : twistHom A p X Y φ = {
    toFun := fun x => of A p Y (φ ((of A p X).symm x)),
    map_zero' := (twistHom A p X Y φ).map_zero,
    map_add' := (twistHom A p X Y φ).map_add,
    map_mul' := (twistHom A p X Y φ).map_mul,
    map_smul' := (twistHom A p X Y φ).map_smul } := by
  apply NonUnitalAlgHom.ext
  intro x
  rfl
example (x y : Carrier A p X) : twistHom A p X Y φ (x+y) = twistHom A p X Y φ x + twistHom A p X Y φ y := (twistHom A p X Y φ).map_add x y
example (x y : Carrier A p X) : twistHom A p X Y φ (x*y) = twistHom A p X Y φ x * twistHom A p X Y φ y := (twistHom A p X Y φ).map_mul x y
example (a : A) (x : Carrier A p X) : twistHom A p X Y φ (a • x) = a • twistHom A p X Y φ x := (twistHom A p X Y φ).map_smul a x
example : twistHom A p X Y φ 0 = 0 := (twistHom A p X Y φ).map_zero
end NilTwistMapConsumer
end VasiuFrobeniusNilTest
