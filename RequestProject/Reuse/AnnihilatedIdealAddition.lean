import Mathlib.Algebra.Algebra.NonUnitalHom

/-!
A safe, independent prerequisite for small-extension arguments. The product below
is the ordinary product of the given nonunital commutative rings. Its multiplication
and the multiplication on N are not replaced. No injectivity of ι, global zero
multiplication, or square-zero hypothesis on I is assumed.

The only special hypothesis is that N annihilates the image of the given
multiplicative A-linear map ι. Commutativity supplies the opposite cross term.
This file does not define a Vasiu G-map or prove a coordinate fiber identity.
-/
namespace VasiuICM
universe uA uN uI
variable (A : Type uA) [CommRing A]
  (N : Type uN) [NonUnitalCommRing N] [Module A N]
  (I : Type uI) [NonUnitalCommRing I] [Module A I]

/-- Addition along an annihilated image, as a genuine nonunital A-algebra map.
The scalar-tower and commuting-action instances retain the native nonunital
algebra context, although the field proofs only need the module laws. -/
def annihilatedIdealAddition
    [IsScalarTower A N N] [SMulCommClass A N N]
    [IsScalarTower A I I] [SMulCommClass A I I]
    (ι : I →ₙₐ[A] N) (h : ∀ n i, n * ι i = 0) : N × I →ₙₐ[A] N where
  toFun x := x.1 + ι x.2
  map_zero' := by simp only [Prod.fst_zero, Prod.snd_zero, map_zero, add_zero]
  map_add' x y := by
    change (x.1 + y.1) + ι (x.2 + y.2) = (x.1 + ι x.2) + (y.1 + ι y.2)
    rw [map_add, add_add_add_comm]
  map_smul' a x := by
    change a • x.1 + ι (a • x.2) = a • (x.1 + ι x.2)
    rw [ι.map_smul, MonoidHom.id_apply, smul_add]
  map_mul' x y := by
    change x.1 * y.1 + ι (x.2 * y.2) = (x.1 + ι x.2) * (y.1 + ι y.2)
    rw [map_mul, add_mul, mul_add, mul_add, h x.1 y.2,
      show ι x.2 * y.1 = 0 by rw [mul_comm, h y.1 x.2]]
    simp only [add_zero, zero_add]

variable [IsScalarTower A N N] [SMulCommClass A N N]
  [IsScalarTower A I I] [SMulCommClass A I I]
  (ι : I →ₙₐ[A] N) (h : ∀ n i, n * ι i = 0)

/-- The original pair coordinates are unchanged. -/
theorem annihilatedIdealAddition_apply (n : N) (i : I) :
    annihilatedIdealAddition A N I ι h (n, i) = n + ι i := rfl

/-- The canonical left inclusion is a section of the addition map. -/
theorem annihilatedIdealAddition_comp_inl :
    (annihilatedIdealAddition A N I ι h).comp (NonUnitalAlgHom.inl A N I) =
      NonUnitalAlgHom.id A N := by
  apply NonUnitalAlgHom.ext
  intro n
  change n + ι 0 = n
  rw [map_zero, add_zero]

/-- The canonical right inclusion recovers the given algebra map ι. -/
theorem annihilatedIdealAddition_comp_inr :
    (annihilatedIdealAddition A N I ι h).comp (NonUnitalAlgHom.inr A N I) = ι := by
  apply NonUnitalAlgHom.ext
  intro i
  change 0 + ι i = ι i
  exact zero_add _

/-- Left pure-pair readback through the native inclusion. -/
theorem annihilatedIdealAddition_inl (n : N) :
    annihilatedIdealAddition A N I ι h (NonUnitalAlgHom.inl A N I n) = n := by
  change n + ι 0 = n
  rw [map_zero, add_zero]

/-- Right pure-pair readback through the native inclusion. -/
theorem annihilatedIdealAddition_inr (i : I) :
    annihilatedIdealAddition A N I ι h (NonUnitalAlgHom.inr A N I i) = ι i := by
  change 0 + ι i = ι i
  exact zero_add _

/-- The sum of the two native pure pairs reads back as n + ι i. -/
theorem annihilatedIdealAddition_purePair (n : N) (i : I) :
    annihilatedIdealAddition A N I ι h
      (NonUnitalAlgHom.inl A N I n + NonUnitalAlgHom.inr A N I i) = n + ι i := by
  change (n + 0) + ι (0 + i) = n + ι i
  rw [add_zero, zero_add]

end VasiuICM
