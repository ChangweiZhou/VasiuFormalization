import RequestProject.Vasiu.StandardModularFineLevelThreeModuliFunctor
import RequestProject.Verified.FaithfullyFlatAmitsur

/-!
# Rigidity and fpqc descent for marked level-three families

Two complements to the functor-of-points description of the fixed fine
level-three scheme.

* **Rigidity.**  An isomorphism of marked level-three families is *unique*: the
  change of variables carrying one curve with its two marked sections to
  another is determined by the two families
  (`markedIso_variableChange_unique`).  Equivalently, a marked family has no
  nontrivial automorphisms (`markedIso_self_eq_one`).

* **fpqc descent.**  Let `A → B` be a faithfully flat map of commutative
  `ℚ`-algebras.  A marked level-three family over `B` whose two base changes to
  `B ⊗[A] B` are isomorphic descends, uniquely up to isomorphism of marked
  families, to a marked level-three family over `A`
  (`exists_unique_marked_descent`).  The proof runs the descent through the
  representability theorem `moduliEquiv` and the Amitsur equalizer of a
  faithfully flat extension; rigidity is what makes the cocycle condition
  automatic.

Nilpotents are allowed throughout: `A` and `B` are arbitrary commutative
`ℚ`-algebras, with no reducedness, noetherianity or finiteness hypothesis.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open LevelThreeNormalForm WeierstrassCurve TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

/-! ## Rigidity of marked families -/

section Rigidity

variable {A : Type*} [CommRing A]

/-- The normalizing change of variables of a marked family determines every
isomorphism out of it: if `V` carries `M` (with its two marked sections) to `M'`
then `M'.normalize * V = M.normalize`. -/
theorem normalize_mul_of_markedIso {M M' : MarkedLevelThree A} {V : VariableChange A}
    (hW : V • M.W = M'.W) (h1x : vcX V M.x₁ = M'.x₁) (h1y : vcY V M.x₁ M.y₁ = M'.y₁)
    (h2x : vcX V M.x₂ = M'.x₂) (h2y : vcY V M.x₂ M.y₂ = M'.y₂) :
    M'.normalize * V = M.normalize := by
  refine (M.normalize_unique (V := M'.normalize * V)
    (B := M'.paramB) (C := M'.paramC) ?_ ?_ ?_ ?_ ?_).1
  · rw [vcX_mul, h1x, M'.normalize_first.1]
  · rw [vcY_mul, h1x, h1y, M'.normalize_first.2]
  · rw [vcX_mul, h2x, M'.normalize_second.1]
  · rw [vcY_mul, h2x, h2y, M'.normalize_second.2]
  · rw [mul_smul, hW, M'.normalize_smul]

/-- **Rigidity: the isomorphism of two marked level-three families is unique.**
Any change of variables carrying `M` with its two marked sections to `M'` is
`M'.normalize⁻¹ * M.normalize`. -/
theorem markedIso_variableChange_eq {M M' : MarkedLevelThree A} {V : VariableChange A}
    (hW : V • M.W = M'.W) (h1x : vcX V M.x₁ = M'.x₁) (h1y : vcY V M.x₁ M.y₁ = M'.y₁)
    (h2x : vcX V M.x₂ = M'.x₂) (h2y : vcY V M.x₂ M.y₂ = M'.y₂) :
    V = M'.normalize⁻¹ * M.normalize := by
  have h := normalize_mul_of_markedIso hW h1x h1y h2x h2y
  rw [← h, ← mul_assoc, inv_mul_cancel, one_mul]

/-- **Rigidity, second form.**  Two changes of variables realizing an
isomorphism of the same two marked families are equal. -/
theorem markedIso_variableChange_unique {M M' : MarkedLevelThree A}
    {V V' : VariableChange A}
    (hW : V • M.W = M'.W) (h1x : vcX V M.x₁ = M'.x₁) (h1y : vcY V M.x₁ M.y₁ = M'.y₁)
    (h2x : vcX V M.x₂ = M'.x₂) (h2y : vcY V M.x₂ M.y₂ = M'.y₂)
    (hW' : V' • M.W = M'.W) (h1x' : vcX V' M.x₁ = M'.x₁)
    (h1y' : vcY V' M.x₁ M.y₁ = M'.y₁) (h2x' : vcX V' M.x₂ = M'.x₂)
    (h2y' : vcY V' M.x₂ M.y₂ = M'.y₂) : V = V' := by
  rw [markedIso_variableChange_eq hW h1x h1y h2x h2y,
    markedIso_variableChange_eq hW' h1x' h1y' h2x' h2y']

/-- **A marked level-three family has no nontrivial automorphisms.** -/
theorem markedIso_self_eq_one {M : MarkedLevelThree A} {V : VariableChange A}
    (hW : V • M.W = M.W) (h1x : vcX V M.x₁ = M.x₁) (h1y : vcY V M.x₁ M.y₁ = M.y₁)
    (h2x : vcX V M.x₂ = M.x₂) (h2y : vcY V M.x₂ M.y₂ = M.y₂) : V = 1 := by
  rw [markedIso_variableChange_eq hW h1x h1y h2x h2y, inv_mul_cancel]

end Rigidity

/-! ## Base change of moduli classes -/

section BaseChangeClass

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Base change of moduli classes along a ring homomorphism. -/
def baseChangeClass (φ : A →+* B) :
    Quotient (markedSetoid A) → Quotient (markedSetoid B) :=
  Quotient.map (fun M => M.mapData φ) fun _ _ h => MarkedIso.mapData φ h

@[simp] theorem baseChangeClass_mk (φ : A →+* B) (M : MarkedLevelThree A) :
    baseChangeClass φ (Quotient.mk (markedSetoid A) M)
      = Quotient.mk (markedSetoid B) (M.mapData φ) := rfl

variable [Algebra ℚ A] [Algebra ℚ B]

/-- A base-changed moduli class is a given class exactly when the classifying
maps agree. -/
theorem baseChangeClass_eq_iff (φ : A →ₐ[ℚ] B) (q : Quotient (markedSetoid A))
    (M : MarkedLevelThree B) :
    baseChangeClass (φ : A →+* B) q = Quotient.mk (markedSetoid B) M
      ↔ φ.comp (moduliEquiv A q) = classify M := by
  refine Quotient.inductionOn q fun N => ?_
  rw [baseChangeClass_mk, Quotient.eq]
  show MarkedIso _ _ ↔ _
  rw [markedIso_iff_classify_eq, classify_mapData]
  rfl

end BaseChangeClass

/-! ## fpqc descent -/

section Descent

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
  [Algebra A B] [IsScalarTower ℚ A B]

/-- The left coprojection `B → B ⊗[A] B` as a `ℚ`-algebra map. -/
def coprojLeft : B →ₐ[ℚ] B ⊗[A] B :=
  (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B).toRatAlgHom

/-- The right coprojection `B → B ⊗[A] B` as a `ℚ`-algebra map. -/
def coprojRight : B →ₐ[ℚ] B ⊗[A] B :=
  ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B).toRatAlgHom

omit [Algebra ℚ A] [IsScalarTower ℚ A B] in
@[simp] theorem coprojLeft_apply (x : B) : coprojLeft (A := A) x = x ⊗ₜ[A] (1 : B) := rfl

omit [Algebra ℚ A] [IsScalarTower ℚ A B] in
@[simp] theorem coprojRight_apply (x : B) : coprojRight (A := A) x = (1 : B) ⊗ₜ[A] x := rfl

omit [Algebra ℚ A] [IsScalarTower ℚ A B] in
/-- The descent datum in Amitsur form: if the two base changes of a marked
family to `B ⊗[A] B` are isomorphic, then the values of its classifying map are
equalized by the two coprojections. -/
theorem tmul_eq_of_markedIso_coproj (M : MarkedLevelThree B)
    (h : MarkedIso (M.mapData (coprojLeft (A := A) (B := B) : B →+* B ⊗[A] B))
      (M.mapData (coprojRight (A := A) (B := B) : B →+* B ⊗[A] B))) :
    ∀ z : CoordinateRing,
      (classify M z) ⊗ₜ[A] (1 : B) = 1 ⊗ₜ[A] (classify M z) := by
  intro z
  have hc := classify_eq_of_markedIso h
  rw [classify_mapData M (coprojLeft (A := A)),
    classify_mapData M (coprojRight (A := A))] at hc
  exact congrArg (fun f : CoordinateRing →ₐ[ℚ] B ⊗[A] B => f z) hc

omit [IsScalarTower ℚ A B] in
/-- **fpqc descent for marked level-three families.**  Let `A → B` be a
faithfully flat map of commutative `ℚ`-algebras.  A marked level-three family
over `B` whose two base changes to `B ⊗[A] B` are isomorphic as marked families
descends to `A`, uniquely up to isomorphism of marked families.

No reducedness or finiteness hypothesis is imposed: `A` and `B` are arbitrary
commutative `ℚ`-algebras, so nilpotent bases are covered. -/
theorem exists_unique_marked_descent [Module.FaithfullyFlat A B] (M : MarkedLevelThree B)
    (h : MarkedIso (M.mapData (coprojLeft (A := A) (B := B) : B →+* B ⊗[A] B))
      (M.mapData (coprojRight (A := A) (B := B) : B →+* B ⊗[A] B))) :
    ∃! q : Quotient (markedSetoid A),
      baseChangeClass (algebraMap A B) q = Quotient.mk (markedSetoid B) M := by
  obtain ⟨beta, hbeta, huniq⟩ :=
    FaithfullyFlatAmitsur.existsUnique_ringHom_lift (R := A) (S := B)
      (classify M : CoordinateRing →+* B) (tmul_eq_of_markedIso_coproj M h)
  have hphi : ((algebraMap A B).toRatAlgHom : A →+* B) = algebraMap A B := rfl
  refine ⟨(moduliEquiv A).symm beta.toRatAlgHom, ?_, ?_⟩
  · show baseChangeClass (algebraMap A B) ((moduliEquiv A).symm beta.toRatAlgHom)
      = Quotient.mk (markedSetoid B) M
    rw [← hphi, baseChangeClass_eq_iff, Equiv.apply_symm_apply]
    exact AlgHom.ext fun z => congrArg (fun f : CoordinateRing →+* B => f z) hbeta
  · intro q hq
    rw [← hphi, baseChangeClass_eq_iff] at hq
    have : ((moduliEquiv A q : CoordinateRing →ₐ[ℚ] A) : CoordinateRing →+* A) = beta := by
      refine huniq _ ?_
      refine RingHom.ext fun z => ?_
      exact congrArg (fun f : CoordinateRing →ₐ[ℚ] B => f z) hq
    have hq' : moduliEquiv A q = beta.toRatAlgHom :=
      AlgHom.ext fun z => congrArg (fun f : CoordinateRing →+* A => f z) this
    rw [← hq', Equiv.symm_apply_apply]

end Descent

end

end StandardModularFineLevelThreeScheme
end VasiuICM
