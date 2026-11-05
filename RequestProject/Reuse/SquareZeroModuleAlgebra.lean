import RequestProject.Reuse.NilpotentSplitTestAlgebra
noncomputable section
namespace VasiuSquareZeroModule
universe uA uM uN uP
def Carrier (M : Type uM) : Type uM := by
  exact M
variable (A : Type uA) [CommRing A]
  (M : Type uM) [AddCommGroup M] [Module A M]
  (N : Type uN) [AddCommGroup N] [Module A N]
  (P : Type uP) [AddCommGroup P] [Module A P]

instance carrierAddCommGroup : AddCommGroup (Carrier M) := by
  exact inferInstanceAs (AddCommGroup M)

instance carrierNonUnitalCommRing : NonUnitalCommRing (Carrier M) := by
  exact { (inferInstance : AddCommGroup M) with
    mul := fun _ _ => 0
    mul_assoc := fun _ _ _ => rfl
    zero_mul := fun _ => rfl
    mul_zero := fun _ => rfl
    left_distrib := fun _ _ _ => (zero_add 0).symm
    right_distrib := fun _ _ _ => (zero_add 0).symm
    mul_comm := fun _ _ => rfl }

instance carrierModule : Module A (Carrier M) := by
  exact inferInstanceAs (Module A M)

theorem mul_eq_zero (x y : Carrier M) : x * y = 0 := by
  rfl

instance carrierTower : IsScalarTower A (Carrier M) (Carrier M) := by
  refine ⟨fun a x y => ?_⟩
  change (0 : Carrier M) = a • 0
  exact (smul_zero a).symm

instance carrierSMulComm : SMulCommClass A (Carrier M) (Carrier M) := by
  refine ⟨fun a x y => ?_⟩
  change a • (0 : Carrier M) = 0
  exact smul_zero a

def linearEquiv : Carrier M ≃ₗ[A] M := by
  exact LinearEquiv.refl A M

def ofModule (x : M) : Carrier M := by
  exact x

theorem linearEquiv_ofModule (x : M) : linearEquiv A M (ofModule M x) = x := by
  rfl

def map (f : M →ₗ[A] N) : Carrier M →ₙₐ[A] Carrier N := by
  exact {
    toFun := f
    map_zero' := f.map_zero
    map_add' := f.map_add
    map_smul' := f.map_smul
    map_mul' := fun x y => f.map_zero }

theorem map_apply (f : M →ₗ[A] N) (x : M) : map A M N f (ofModule M x) = ofModule N (f x) := by
  rfl

theorem map_id : map A M M (LinearMap.id : M →ₗ[A] M) = NonUnitalAlgHom.id A (Carrier M) := by
  rfl

theorem map_comp (f : M →ₗ[A] N) (g : N →ₗ[A] P) : map A M P (g.comp f) = (map A N P g).comp (map A M N f) := by
  rfl

theorem augmentation_square_zero : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier M)))^2 = ⊥ := by
  apply bot_unique
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro x hx y hy
  have hx0 : x.fst = 0 := hx
  have hy0 : y.fst = 0 := hy
  change x * y = 0
  apply Unitization.ext
  · simp only [Unitization.fst_mul, hx0, hy0, zero_mul, Unitization.fst_zero]
  · simp only [Unitization.snd_mul, hx0, hy0, zero_smul, mul_eq_zero, add_zero,
      Unitization.snd_zero]

end VasiuSquareZeroModule
set_option pp.universes true
#check @VasiuSquareZeroModule.Carrier
#print axioms VasiuSquareZeroModule.Carrier
#check @VasiuSquareZeroModule.carrierAddCommGroup
#print axioms VasiuSquareZeroModule.carrierAddCommGroup
#check @VasiuSquareZeroModule.carrierNonUnitalCommRing
#print axioms VasiuSquareZeroModule.carrierNonUnitalCommRing
#check @VasiuSquareZeroModule.carrierModule
#print axioms VasiuSquareZeroModule.carrierModule
#check @VasiuSquareZeroModule.mul_eq_zero
#print axioms VasiuSquareZeroModule.mul_eq_zero
#check @VasiuSquareZeroModule.carrierTower
#print axioms VasiuSquareZeroModule.carrierTower
#check @VasiuSquareZeroModule.carrierSMulComm
#print axioms VasiuSquareZeroModule.carrierSMulComm
#check @VasiuSquareZeroModule.linearEquiv
#print axioms VasiuSquareZeroModule.linearEquiv
#check @VasiuSquareZeroModule.ofModule
#print axioms VasiuSquareZeroModule.ofModule
#check @VasiuSquareZeroModule.linearEquiv_ofModule
#print axioms VasiuSquareZeroModule.linearEquiv_ofModule
#check @VasiuSquareZeroModule.map
#print axioms VasiuSquareZeroModule.map
#check @VasiuSquareZeroModule.map_apply
#print axioms VasiuSquareZeroModule.map_apply
#check @VasiuSquareZeroModule.map_id
#print axioms VasiuSquareZeroModule.map_id
#check @VasiuSquareZeroModule.map_comp
#print axioms VasiuSquareZeroModule.map_comp
#check @VasiuSquareZeroModule.augmentation_square_zero
#print axioms VasiuSquareZeroModule.augmentation_square_zero
