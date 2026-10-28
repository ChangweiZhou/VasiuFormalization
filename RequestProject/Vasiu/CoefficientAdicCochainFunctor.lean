import RequestProject.Vasiu.ProjectiveAdicFinitePiFiltration
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.Algebra.Homology.Additive

/-! Coefficient-adic quotient functor on native modules, prolonged to native
complexes. The quotient, differential and transitions are the actual maps;
no exactness or inverse-limit assertion is built into this construction. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R)

abbrev CoefficientAdicModuleQuotient (M : ModuleCat.{u} R) (a : ℕ) :=
  M ⧸ (I ^ a • (⊤ : Submodule R M))

def coefficientAdicQuotientFunctor (a : ℕ) : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (CoefficientAdicModuleQuotient R I M a)
  map {M V} g := ModuleCat.ofHom
    ((I ^ a • (⊤ : Submodule R M)).mapQ (I ^ a • ⊤) g.hom (by
      intro x hx
      exact linearMap_mem_ideal_smul_top (I ^ a) g.hom hx))
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro y
    rfl
  map_comp g h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro y
    rfl

instance coefficientAdicQuotientFunctor_preservesZero (a : ℕ) :
    (coefficientAdicQuotientFunctor R I a).PreservesZeroMorphisms where
  map_zero M V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro y
    rfl

def coefficientAdicQuotientTransition {a b : ℕ} (hab : a ≤ b) :
    coefficientAdicQuotientFunctor R I b ⟶ coefficientAdicQuotientFunctor R I a where
  app M := ModuleCat.ofHom (Submodule.factorPow I M hab)
  naturality {M V} g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro y
    rfl

def coefficientAdicCochainQuotient (C : CochainComplex (ModuleCat.{u} R) ℕ) (a : ℕ) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  ((coefficientAdicQuotientFunctor R I a).mapHomologicalComplex (ComplexShape.up ℕ)).obj C

def coefficientAdicCochainTransition (C : CochainComplex (ModuleCat.{u} R) ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    coefficientAdicCochainQuotient R I C b ⟶ coefficientAdicCochainQuotient R I C a :=
  ((coefficientAdicQuotientTransition R I hab).mapHomologicalComplex (ComplexShape.up ℕ)).app C

@[simp] theorem coefficientAdicCochainQuotient_d_mk
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (a i j : ℕ) (x : C.X i) :
    (coefficientAdicCochainQuotient R I C a).d i j (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (C.d i j x) := rfl

@[simp] theorem coefficientAdicCochainTransition_mk
    (C : CochainComplex (ModuleCat.{u} R) ℕ) {a b : ℕ} (hab : a ≤ b)
    (i : ℕ) (x : C.X i) :
    (coefficientAdicCochainTransition R I C hab).f i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x := rfl

end VasiuICM
#print axioms VasiuICM.coefficientAdicQuotientFunctor
#print axioms VasiuICM.coefficientAdicCochainTransition
