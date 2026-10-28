import RequestProject.Vasiu.ProjectiveFormalFreeCochainQuotient
import RequestProject.Vasiu.OrderedLaurentWeightHomologyFinite
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! Actual coefficient-reduction maps from the native free Laurent complex,
compatible with literal adic quotient transitions. Their native homology
maps satisfy the native cycle-class naturality square. No assertion about
commuting homology with completion or an inverse limit is made. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R)

def coefficientAdicCochainProjection (C : CochainComplex (ModuleCat R) ℕ) (a : ℕ) :
    C ⟶ coefficientAdicCochainQuotient R I C a where
  f q := ModuleCat.ofHom (I ^ a • (⊤ : Submodule R (C.X q))).mkQ
  comm' q k hqk := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

@[simp] theorem coefficientAdicCochainProjection_transition
    (C : CochainComplex (ModuleCat R) ℕ) {a b : ℕ} (hab : a ≤ b) :
    coefficientAdicCochainProjection R I C b ≫ coefficientAdicCochainTransition R I C hab =
      coefficientAdicCochainProjection R I C a := by
  ext q x
  rfl

variable (N : ℕ) (n : ℤ)

def orderedLaurentNativeCochainReduction (a : ℕ) :
    orderedLaurentWeightCochainComplex R N n ⟶
      orderedLaurentWeightReducedCochainComplex R N n I a :=
  coefficientAdicCochainProjection R I (orderedLaurentWeightCochainComplex R N n) a ≫
    (orderedLaurentWeightCochainQuotientIso R N n I a).hom

@[simp] theorem orderedLaurentNativeCochainReduction_apply
    (a q : ℕ) (s : OrderedLaurentWeightTerm R N (q+1) n) :
    (orderedLaurentNativeCochainReduction R I N n a).f q s =
      orderedLaurentWeightCoefficientMap (Ideal.Quotient.mk (I ^ a)) (q+1) n s :=
  orderedLaurentWeightCochainQuotientIso_hom_mk R N n I a q s

def orderedLaurentNativeReducedTransition {a b : ℕ} (hab : a ≤ b) :
    orderedLaurentWeightReducedCochainComplex R N n I b ⟶
      orderedLaurentWeightReducedCochainComplex R N n I a :=
  (orderedLaurentWeightCochainQuotientIso R N n I b).inv ≫
    coefficientAdicCochainTransition R I (orderedLaurentWeightCochainComplex R N n) hab ≫
    (orderedLaurentWeightCochainQuotientIso R N n I a).hom

@[simp] theorem orderedLaurentNativeCochainReduction_transition
    {a b : ℕ} (hab : a ≤ b) :
    orderedLaurentNativeCochainReduction R I N n b ≫
      orderedLaurentNativeReducedTransition R I N n hab =
        orderedLaurentNativeCochainReduction R I N n a := by
  unfold orderedLaurentNativeCochainReduction orderedLaurentNativeReducedTransition
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc,coefficientAdicCochainProjection_transition]

def orderedLaurentNativeHomologyReduction (a q : ℕ) :
    (orderedLaurentWeightCochainComplex R N n).homology q ⟶
      (orderedLaurentWeightReducedCochainComplex R N n I a).homology q :=
  HomologicalComplex.homologyMap (orderedLaurentNativeCochainReduction R I N n a) q

theorem orderedLaurentNativeHomologyReduction_cycleClass (a q : ℕ) :
    (orderedLaurentWeightCochainComplex R N n).homologyπ q ≫
      orderedLaurentNativeHomologyReduction R I N n a q =
    HomologicalComplex.cyclesMap (orderedLaurentNativeCochainReduction R I N n a) q ≫
      (orderedLaurentWeightReducedCochainComplex R N n I a).homologyπ q :=
  HomologicalComplex.homologyπ_naturality _ _

theorem orderedLaurentNativeHomologyReduction_transition
    {a b : ℕ} (hab : a ≤ b) (q : ℕ) :
    orderedLaurentNativeHomologyReduction R I N n b q ≫
      HomologicalComplex.homologyMap (orderedLaurentNativeReducedTransition R I N n hab) q =
        orderedLaurentNativeHomologyReduction R I N n a q := by
  change (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) q).map _ ≫
    (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) q).map _ = _
  rw [← Functor.map_comp,orderedLaurentNativeCochainReduction_transition]
  rfl

end VasiuICM
#print axioms VasiuICM.orderedLaurentNativeCochainReduction
#print axioms VasiuICM.orderedLaurentNativeHomologyReduction_transition
