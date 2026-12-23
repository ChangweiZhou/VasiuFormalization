import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

/-!
# The Amitsur equalizer of a faithfully flat ring extension

This file proves, with no external hypotheses, the ring-theoretic heart of faithfully flat
descent of morphisms:

> If `S` is a faithfully flat `R`-algebra then
> `R ⟶ S ⇉ S ⊗[R] S`
> is an equalizer diagram, where the two parallel maps are `x ↦ x ⊗ₜ 1` and `x ↦ 1 ⊗ₜ x`.

Explicitly, `algebraMap R S` is injective and its image is exactly the set of `x : S` with
`x ⊗ₜ 1 = 1 ⊗ₜ x` in `S ⊗[R] S` (`FaithfullyFlatAmitsur.tmul_one_eq_one_tmul_iff`).

The proof is the classical one: after base change along `S` itself the (augmented Amitsur)
complex acquires an explicit contracting homotopy `psiAux` — "multiply the first two tensor
factors" — hence is exact; faithful flatness of `S` then reflects that exactness down to `R`.

The main consequence used downstream is
`FaithfullyFlatAmitsur.existsUnique_ringHom_lift`: a ring homomorphism `α : A →+* S` whose
image consists of elements fixed by the two coprojections factors uniquely through
`algebraMap R S`.  Geometrically this is descent of a morphism `Spec S → Spec A` along the
faithfully flat cover `Spec S → Spec R`; see
`RequestProject/Verified/FpqcMorphismDescent.lean`.

Nothing in this file is specific to the Vasiu–Moonen sources; it is general commutative
algebra which the pinned Mathlib does not contain (Mathlib has base change of equalizers
along flat algebras, `Mathlib/RingTheory/Flat/Equalizer.lean`, but not the Amitsur equalizer
itself).
-/

open TensorProduct

namespace VasiuICM.FaithfullyFlatAmitsur

universe u

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The left coprojection `S →ₗ[R] S ⊗[R] S`, `x ↦ x ⊗ₜ 1`. -/
noncomputable def dLeft : S →ₗ[R] S ⊗[R] S := (TensorProduct.mk R S S).flip 1

/-- The right coprojection `S →ₗ[R] S ⊗[R] S`, `x ↦ 1 ⊗ₜ x`. -/
noncomputable def dRight : S →ₗ[R] S ⊗[R] S := TensorProduct.mk R S S 1

/-- The difference of the two coprojections; the Amitsur complex is
`R → S --dDiff--> S ⊗[R] S`. -/
noncomputable def dDiff : S →ₗ[R] S ⊗[R] S := dLeft R S - dRight R S

@[simp]
lemma dDiff_apply (x : S) : dDiff R S x = x ⊗ₜ[R] (1 : S) - 1 ⊗ₜ[R] x := rfl

/-- The retraction `S ⊗[R] S →ₗ[R] S ⊗[R] R`, `t ⊗ₜ u ↦ (t * u) ⊗ₜ 1`, used to split the
base-changed Amitsur complex. -/
noncomputable def sigmaAux : S ⊗[R] S →ₗ[R] S ⊗[R] R :=
  TensorProduct.lift
    { toFun := fun t =>
        { toFun := fun u => (t * u) ⊗ₜ[R] (1 : R)
          map_add' := by intros; simp [mul_add, TensorProduct.add_tmul]
          map_smul' := by
            intros; simp [Algebra.mul_smul_comm, TensorProduct.smul_tmul'] }
      map_add' := by intros; ext; simp [add_mul, TensorProduct.add_tmul, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; try rfl
      map_smul' := by
        intros; ext; simp [Algebra.smul_mul_assoc, TensorProduct.smul_tmul', LinearMap.smul_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        try rfl }

@[simp]
lemma sigmaAux_tmul (t u : S) : sigmaAux R S (t ⊗ₜ[R] u) = (t * u) ⊗ₜ[R] (1 : R) := rfl

/-- The contracting homotopy `S ⊗[R] (S ⊗[R] S) →ₐ[R] S ⊗[R] S`, "multiply the first two
tensor factors": `t ⊗ₜ (u ⊗ₜ v) ↦ (t * u) ⊗ₜ v`. -/
noncomputable def psiAux : S ⊗[R] (S ⊗[R] S) →ₐ[R] S ⊗[R] S :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (AlgHom.id R (S ⊗[R] S))
    (fun _ _ => Commute.all _ _)

@[simp]
lemma psiAux_tmul (t u v : S) : psiAux R S (t ⊗ₜ[R] (u ⊗ₜ[R] v)) = (t * u) ⊗ₜ[R] v := by
  simp [psiAux, Algebra.TensorProduct.lift_tmul]

/-- The homotopy identity: on `S ⊗[R] S` we have
`psiAux ∘ lTensor dDiff = lTensor (algebraMap) ∘ sigmaAux - id`. -/
lemma psiAux_lTensor_dDiff (x : S ⊗[R] S) :
    psiAux R S (LinearMap.lTensor S (dDiff R S) x)
      = LinearMap.lTensor S (Algebra.linearMap R S) (sigmaAux R S x) - x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t u => simp [dDiff, dLeft, dRight]
  | add x y hx hy => simp [map_add, hx, hy]; abel

lemma dDiff_comp_algebraMap : (dDiff R S) ∘ₗ (Algebra.linearMap R S) = 0 := by
  ext
  simp [Algebra.algebraMap_eq_smul_one]

lemma sigmaAux_comp_lTensor_algebraMap :
    (sigmaAux R S) ∘ₗ (LinearMap.lTensor S (Algebra.linearMap R S)) = LinearMap.id := by
  ext t
  simp [Algebra.algebraMap_eq_smul_one]

/-- After base change along `S`, the Amitsur complex is exact: this is the split situation,
witnessed by `sigmaAux` and `psiAux`. -/
lemma exact_lTensor :
    Function.Exact (LinearMap.lTensor S (Algebra.linearMap R S))
      (LinearMap.lTensor S (dDiff R S)) := by
  intro x
  constructor
  · intro hx
    refine ⟨sigmaAux R S x, ?_⟩
    have h := psiAux_lTensor_dDiff R S x
    rw [hx, map_zero] at h
    exact sub_eq_zero.mp h.symm
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, dDiff_comp_algebraMap]
    simp

variable [Module.FaithfullyFlat R S]

/-- **The Amitsur complex of a faithfully flat extension is exact**: the kernel of
`x ↦ x ⊗ₜ 1 - 1 ⊗ₜ x` is the image of `algebraMap R S`. -/
theorem exact_amitsur : Function.Exact (Algebra.linearMap R S) (dDiff R S) :=
  (Module.FaithfullyFlat.lTensor_exact_iff_exact R S _ _).mp (exact_lTensor R S)

/-- **The Amitsur equalizer**: for `S` faithfully flat over `R`, an element of `S` comes from
`R` if and only if its two images in `S ⊗[R] S` agree. -/
theorem tmul_one_eq_one_tmul_iff (x : S) :
    x ⊗ₜ[R] (1 : S) = 1 ⊗ₜ[R] x ↔ ∃ r : R, algebraMap R S r = x := by
  have h := exact_amitsur R S x
  rw [dDiff_apply, sub_eq_zero] at h
  simpa using! h

/-- The element of `R` provided by the Amitsur equalizer is unique. -/
theorem existsUnique_of_tmul_eq (x : S) (h : x ⊗ₜ[R] (1 : S) = 1 ⊗ₜ[R] x) :
    ∃! r : R, algebraMap R S r = x := by
  obtain ⟨r, hr⟩ := (tmul_one_eq_one_tmul_iff R S x).mp h
  exact ⟨r, hr, fun r' hr' =>
    FaithfulSMul.algebraMap_injective R S (hr'.trans hr.symm)⟩

variable {R S}

/-- **Descent of ring homomorphisms along a faithfully flat extension.**

A ring homomorphism `α : A →+* S` all of whose values are equalized by the two coprojections
`S ⇉ S ⊗[R] S` factors uniquely through `algebraMap R S`.  Applying `Spec` this is exactly
descent of a morphism of affine schemes `Spec S ⟶ Spec A` along the faithfully flat cover
`Spec S ⟶ Spec R`. -/
theorem existsUnique_ringHom_lift {A : Type u} [CommRing A] (α : A →+* S)
    (h : ∀ a, (α a) ⊗ₜ[R] (1 : S) = 1 ⊗ₜ[R] (α a)) :
    ∃! β : A →+* R, (algebraMap R S).comp β = α := by
  have hinj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  choose ρ hρ using fun a => (tmul_one_eq_one_tmul_iff R S (α a)).mp (h a)
  have hmul : ∀ a b, ρ (a * b) = ρ a * ρ b := by
    intro a b; apply hinj; rw [hρ, map_mul, map_mul, hρ, hρ]
  have hadd : ∀ a b, ρ (a + b) = ρ a + ρ b := by
    intro a b; apply hinj; rw [hρ, map_add, map_add, hρ, hρ]
  have hone : ρ 1 = 1 := by apply hinj; rw [hρ, map_one, map_one]
  have hzero : ρ 0 = 0 := by apply hinj; rw [hρ, map_zero, map_zero]
  refine ⟨⟨⟨⟨ρ, hone⟩, hmul⟩, hzero, hadd⟩, ?_, ?_⟩
  · ext a; exact hρ a
  · intro β hβ
    ext a
    apply hinj
    have hba : (algebraMap R S) (β a) = α a := by rw [← hβ]; rfl
    rw [hba]
    exact (hρ a).symm

end VasiuICM.FaithfullyFlatAmitsur
