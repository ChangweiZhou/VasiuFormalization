import RequestProject.Reuse.AnnihilatedIdealAddition
namespace AnnihilatedIdealAdditionOriginalTypeConsumer
open VasiuICM
universe uA uN uI
variable (A : Type uA) [CommRing A]
  (N : Type uN) [NonUnitalCommRing N] [Module A N]
  [IsScalarTower A N N] [SMulCommClass A N N]
  (I : Type uI) [NonUnitalCommRing I] [Module A I]
  [IsScalarTower A I I] [SMulCommClass A I I]
  (ι : I →ₙₐ[A] N) (h : ∀ n i, n * ι i = 0)

/-- Consume the entire original native hom type, without substituting a weaker map. -/
def originalHom : N × I →ₙₐ[A] N := annihilatedIdealAddition A N I ι h

/-- Independently reconstruct the whole constructor from the exported hom's laws.
The raw coordinate body fixes the original map rather than leaving it abstract. -/
def fullConstructor : N × I →ₙₐ[A] N where
  toFun x := x.1 + ι x.2
  map_zero' := (annihilatedIdealAddition A N I ι h).map_zero
  map_add' x y := (annihilatedIdealAddition A N I ι h).map_add x y
  map_smul' a x := (annihilatedIdealAddition A N I ι h).map_smul a x
  map_mul' x y := (annihilatedIdealAddition A N I ι h).map_mul x y

theorem fullConstructor_eq :
    fullConstructor A N I ι h = annihilatedIdealAddition A N I ι h := by
  apply NonUnitalAlgHom.ext
  intro x
  rfl

theorem originalBody (x : N × I) :
    originalHom A N I ι h x = x.1 + ι x.2 := rfl

theorem originalZero : originalHom A N I ι h 0 = 0 :=
  (originalHom A N I ι h).map_zero

theorem originalAddition (x y : N × I) :
    originalHom A N I ι h (x + y) =
      originalHom A N I ι h x + originalHom A N I ι h y :=
  (originalHom A N I ι h).map_add x y

theorem originalScalar (a : A) (x : N × I) :
    originalHom A N I ι h (a • x) = a • originalHom A N I ι h x :=
  (originalHom A N I ι h).map_smul a x

theorem originalMultiplication (x y : N × I) :
    originalHom A N I ι h (x * y) =
      originalHom A N I ι h x * originalHom A N I ι h y :=
  (originalHom A N I ι h).map_mul x y

theorem originalPair (n : N) (i : I) :
    originalHom A N I ι h (n, i) = n + ι i :=
  annihilatedIdealAddition_apply A N I ι h n i

theorem originalLeftHom :
    (originalHom A N I ι h).comp (NonUnitalAlgHom.inl A N I) =
      NonUnitalAlgHom.id A N :=
  annihilatedIdealAddition_comp_inl A N I ι h

theorem originalRightHom :
    (originalHom A N I ι h).comp (NonUnitalAlgHom.inr A N I) = ι :=
  annihilatedIdealAddition_comp_inr A N I ι h

theorem originalLeftPair (n : N) :
    originalHom A N I ι h (NonUnitalAlgHom.inl A N I n) = n :=
  annihilatedIdealAddition_inl A N I ι h n

theorem originalRightPair (i : I) :
    originalHom A N I ι h (NonUnitalAlgHom.inr A N I i) = ι i :=
  annihilatedIdealAddition_inr A N I ι h i

theorem originalPurePair (n : N) (i : I) :
    originalHom A N I ι h
      (NonUnitalAlgHom.inl A N I n + NonUnitalAlgHom.inr A N I i) = n + ι i :=
  annihilatedIdealAddition_purePair A N I ι h n i

set_option pp.universes true
#check @originalHom
#print axioms originalHom
#check @fullConstructor
#print axioms fullConstructor
#check @fullConstructor_eq
#print axioms fullConstructor_eq
#check @originalBody
#print axioms originalBody
#check @originalZero
#print axioms originalZero
#check @originalAddition
#print axioms originalAddition
#check @originalScalar
#print axioms originalScalar
#check @originalMultiplication
#print axioms originalMultiplication
#check @originalPair
#print axioms originalPair
#check @originalLeftHom
#print axioms originalLeftHom
#check @originalRightHom
#print axioms originalRightHom
#check @originalLeftPair
#print axioms originalLeftPair
#check @originalRightPair
#print axioms originalRightPair
#check @originalPurePair
#print axioms originalPurePair
end AnnihilatedIdealAdditionOriginalTypeConsumer
