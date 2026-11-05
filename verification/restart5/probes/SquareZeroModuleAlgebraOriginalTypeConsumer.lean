import RequestProject.Reuse.SquareZeroModuleAlgebra
set_option pp.universes true
noncomputable section
namespace VasiuSquareZeroModule
universe uA uM uN uP
def consume_Carrier (M : Type uM) : Type uM := Carrier M
variable (A : Type uA) [CommRing A]
  (M : Type uM) [AddCommGroup M] [Module A M]
  (N : Type uN) [AddCommGroup N] [Module A N]
  (P : Type uP) [AddCommGroup P] [Module A P]

def consume_carrierAddCommGroup : AddCommGroup (Carrier M) := carrierAddCommGroup M

def consume_carrierNonUnitalCommRing : NonUnitalCommRing (Carrier M) := carrierNonUnitalCommRing M

def consume_carrierModule : Module A (Carrier M) := carrierModule A M

theorem consume_mul_eq_zero (x y : Carrier M) : x * y = 0 := mul_eq_zero M x y

def consume_carrierTower : IsScalarTower A (Carrier M) (Carrier M) := carrierTower A M

def consume_carrierSMulComm : SMulCommClass A (Carrier M) (Carrier M) := carrierSMulComm A M

def consume_linearEquiv : Carrier M ≃ₗ[A] M := linearEquiv A M

def consume_ofModule (x : M) : Carrier M := ofModule M x

theorem consume_linearEquiv_ofModule (x : M) : linearEquiv A M (ofModule M x) = x := linearEquiv_ofModule A M x

def consume_map (f : M →ₗ[A] N) : Carrier M →ₙₐ[A] Carrier N := map A M N f

theorem consume_map_apply (f : M →ₗ[A] N) (x : M) : map A M N f (ofModule M x) = ofModule N (f x) := map_apply A M N f x

theorem consume_map_id : map A M M (LinearMap.id : M →ₗ[A] M) = NonUnitalAlgHom.id A (Carrier M) := map_id A M

theorem consume_map_comp (f : M →ₗ[A] N) (g : N →ₗ[A] P) : map A M P (g.comp f) = (map A N P g).comp (map A M N f) := map_comp A M N P f g

theorem consume_augmentation_square_zero : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (Carrier M)))^2 = ⊥ := augmentation_square_zero A M
end VasiuSquareZeroModule
