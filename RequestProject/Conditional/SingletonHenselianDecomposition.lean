import RequestProject.Conditional.ExcellentCompletedBaseChange
import RequestProject.Conditional.HenselianFactorSelection
import RequestProject.Conditional.CompletedAdjacentAlternative

/-!
# Singleton henselian decomposition over the base (new-prompt Prompt 2, §1–§3)

For an `R`-algebra `C` that is `R`-algebra isomorphic to the base `R` itself
(`e : C ≃ₐ[R] R`), this module assembles the trivial `PUnit`-indexed henselian
finite-algebra decomposition of `C`, its factor functoriality, and its
normal-factor package.  Every local factor is definitionally the base `R`.

These are the standard singleton inputs used at stage zero of the canonical raw
completed tower, where the whole stage is base-change-trivial.
-/

namespace VasiuICM.Conditional

open scoped TensorProduct

universe uR uC

variable {R : Type uR} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]

/-- **Singleton product equivalence (Prompt 2, §1).**  The `PUnit`-indexed
product of copies of `R` is `R`-algebra isomorphic to `R`. -/
def singletonPiAlgEquiv : (∀ _ : PUnit.{1}, R) ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom
    (Pi.evalAlgHom R (fun _ : PUnit.{1} => R) PUnit.unit)
    (Pi.constAlgHom R PUnit.{1} R)
    (by ext)
    (by ext f i; exact congrArg f (Subsingleton.elim _ _))

@[simp] theorem singletonPiAlgEquiv_apply (f : ∀ _ : PUnit.{1}, R) :
    singletonPiAlgEquiv f = f PUnit.unit := rfl

@[simp] theorem singletonPiAlgEquiv_symm_apply (r : R) (i : PUnit.{1}) :
    (singletonPiAlgEquiv (R := R)).symm r i = r := rfl

variable {C : Type uC} [CommRing C] [Algebra R C]

/-- **Singleton henselian decomposition (Prompt 2, §1).**  For `e : C ≃ₐ[R] R`
this is the `PUnit`-indexed henselian finite-algebra decomposition of `C` whose
unique local factor is the base `R`.  The decomposition equivalence is
`e.trans singletonPiAlgEquiv.symm`; `e` itself is *not* used directly as the
decomposition (the structure requires a `PUnit`-indexed product target). -/
noncomputable def singletonHenselianDecomposition (e : C ≃ₐ[R] R) :
    HenselianFiniteAlgebraDecomposition R C where
  finite := Module.Finite.equiv (e.symm.toLinearEquiv)
  Index := PUnit.{1}
  indexFintype := inferInstance
  indexDecEq := inferInstance
  Factor := fun _ => R
  factor_commRing := fun _ => inferInstance
  factor_algebra := fun _ => Algebra.id R
  factor_local := fun _ => inferInstance
  factor_finite := fun _ => inferInstance
  decomposition := e.trans singletonPiAlgEquiv.symm

@[simp] theorem singletonHenselianDecomposition_Index (e : C ≃ₐ[R] R) :
    (singletonHenselianDecomposition e).Index = PUnit.{1} := rfl

@[simp] theorem singletonHenselianDecomposition_Factor (e : C ≃ₐ[R] R)
    (j : PUnit.{1}) :
    (singletonHenselianDecomposition e).Factor j = R := rfl

@[simp] theorem singletonHenselianDecomposition_decomposition (e : C ≃ₐ[R] R) :
    (singletonHenselianDecomposition e).decomposition
      = e.trans singletonPiAlgEquiv.symm := rfl

/-- **Singleton factor projection (Prompt 2, §1).**  The factor projection at the
unique index is the base equivalence `e` itself (as an `R`-algebra map). -/
theorem singletonHenselianDecomposition_factorProjection (e : C ≃ₐ[R] R)
    (j : PUnit.{1}) :
    (singletonHenselianDecomposition e).factorProjection j = e.toAlgHom := by
  letI := (singletonHenselianDecomposition e).factor_commRing j
  letI := (singletonHenselianDecomposition e).factor_algebra j
  refine AlgHom.ext fun x => ?_
  simp only [HenselianFiniteAlgebraDecomposition.factorProjection,
    singletonHenselianDecomposition, AlgHom.comp_apply, Pi.evalAlgHom_apply,
    AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, AlgEquiv.trans_apply,
    singletonPiAlgEquiv_symm_apply]
  all_goals try rfl

/-- **Singleton factor idempotent (Prompt 2, §1).**  Every factor idempotent is
`1`. -/
theorem singletonHenselianDecomposition_factorIdempotent (e : C ≃ₐ[R] R)
    (j : PUnit.{1}) :
    (singletonHenselianDecomposition e).factorIdempotent j = 1 := by
  letI := (singletonHenselianDecomposition e).factor_commRing j
  simp only [HenselianFiniteAlgebraDecomposition.factorIdempotent,
    singletonHenselianDecomposition]
  rw [show (Pi.single j 1 : ∀ _ : PUnit.{1}, R) = 1 from ?_]
  · simp
  · funext k; simp [Pi.single, Function.update]

/-- **Every `R`-algebra automorphism of a base-equivalent algebra is the identity
(Prompt 2, §2).**  If `C ≃ₐ[R] R` then the only `R`-algebra automorphism of `C`
is the identity, because the only `R`-algebra automorphism of `R` is the
identity. -/
theorem algEquiv_eq_refl_of_equiv_base (e : C ≃ₐ[R] R) (σ : C ≃ₐ[R] C) :
    σ = AlgEquiv.refl := by
  ext x
  have key : ∀ r : R, e (σ (e.symm r)) = r := by
    intro r
    have h : e.toAlgHom.comp (σ.toAlgHom.comp e.symm.toAlgHom) = AlgHom.id R R :=
      Subsingleton.elim _ _
    have := AlgHom.congr_fun h r
    simpa using! this
  have h2 := key (e x)
  simp only [AlgEquiv.symm_apply_apply] at h2
  simpa using! e.injective h2

/-- **Singleton factor functoriality (Prompt 2, §2).**  With trivial factor
permutation and identity factor equivalences. -/
noncomputable def singletonHenselianFactorFunctoriality (e : C ≃ₐ[R] R) :
    HenselianFactorFunctoriality (singletonHenselianDecomposition e) where
  factorPermutation := 1
  factorEquiv := fun _ j => by
    letI := (singletonHenselianDecomposition e).factor_commRing j
    letI := (singletonHenselianDecomposition e).factor_algebra j
    exact AlgEquiv.refl
  factorEquiv_comp_projection := by
    intro σ j
    have hσ : σ = AlgEquiv.refl := algEquiv_eq_refl_of_equiv_base e σ
    subst hσ
    haveI : Subsingleton (singletonHenselianDecomposition e).Index :=
      inferInstanceAs (Subsingleton PUnit.{1})
    have hj : ((1 : (C ≃ₐ[R] C) →* Equiv.Perm (singletonHenselianDecomposition e).Index)
        AlgEquiv.refl) j = j := Subsingleton.elim _ _
    rw [hj]; simp
  map_factorIdempotent := by
    intro σ j
    have hσ : σ = AlgEquiv.refl := algEquiv_eq_refl_of_equiv_base e σ
    subst hσ
    haveI : Subsingleton (singletonHenselianDecomposition e).Index :=
      inferInstanceAs (Subsingleton PUnit.{1})
    have hj : ((1 : (C ≃ₐ[R] C) →* Equiv.Perm (singletonHenselianDecomposition e).Index)
        AlgEquiv.refl) j = j := Subsingleton.elim _ _
    rw [hj]; simp

/-- **Singleton normal-factor package (Prompt 2, §3).**  When the base is an
integrally closed domain, every (definitionally-`R`) factor is a normal domain. -/
noncomputable def singletonNormalLocalFactorPackage [IsDomain R]
    [IsIntegrallyClosed R] (e : C ≃ₐ[R] R) :
    NormalLocalFactorPackage (singletonHenselianDecomposition e) where
  factorNormal := fun _ => (inferInstance : IsIntegrallyClosed R)
  factorDomain := fun _ => (inferInstance : IsDomain R)

end VasiuICM.Conditional
