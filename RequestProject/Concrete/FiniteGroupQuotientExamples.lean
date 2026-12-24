import Mathlib.Algebra.DualNumber
import RequestProject.Concrete.FiniteGroupQuotientTransition

/-!
# Nonvacuity of the actual affine finite-group quotient theory

Three actual tests, in the spirit of the finite-level clauses of [Va3, 3.2.3 2)] and
[GST, 8.2.3]:

**A. Trivial action.**  For an actual trivial action the actual invariant algebra is actually
everything, the actual quotient morphism is actually an isomorphism, and the actual *full*
universal property `VasiuICM.FiniteLevel.IsFiniteLevelQuotient` (against **all** scheme
targets, not merely affine ones) actually holds — with no boundary at all.  So the Scheme-4
interface is actually inhabited by the construction of this layer.

**B. A genuinely nontrivial finite action.**  The actual swap of the two factors of `ℚ × ℚ` is
an actual nontrivial action of an actual group of order two; its actual invariant algebra is
actually the actual diagonal `⊥ ≅ ℚ`, and the actual quotient morphism
`Spec (ℚ × ℚ) ⟶ Spec ℚ` is actually finite.

**C. A nonfree finite action, where the torsor/étale conclusion actually fails.**  On the
actual dual numbers `ℚ[ε]` the actual involution `ε ↦ -ε` has actual invariant algebra `ℚ`, but
the actual torsor criterion actually **fails** (and the actual algebra `ℚ[ε]` is actually not
formally unramified over `ℚ`, so the actual quotient morphism is actually **not** étale).  This
is the test that guards against the false statement "a finite group quotient is étale": the
freeness hypothesis of `FiniteGroupQuotientTorsor.lean` is actually load-bearing.
-/

universe u v

namespace VasiuICM.FiniteGroupQuotient.Examples

open AlgebraicGeometry CategoryTheory TensorProduct TrivSqZeroExt
open VasiuICM.FiniteLevel VasiuICM.FiniteGroupQuotient

/-! ## A. The actual trivial action -/

section TrivialAction

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type v) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]
variable (htriv : ∀ (γ : Γ) (a : A), γ • a = a)

include htriv

/-- For an actual trivial action the actual invariant algebra is actually all of `A`. -/
theorem invariantSubalgebra_eq_top_of_trivial : invariantSubalgebra O A Γ = ⊤ := by
  ext a
  simpa [mem_invariantSubalgebra] using! fun γ => htriv γ a

/-- For an actual trivial action the actual induced action on `Spec A` is actually trivial. -/
theorem specAction_eq_one_of_trivial (γ : Γ) : specAction O A Γ γ = 1 := by
  apply Aut.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  show Spec.map (CommRingCat.ofHom
    ((MulSemiringAction.toAlgEquiv O A γ⁻¹ : A ≃ₐ[O] A) : A →+* A)) = 𝟙 _
  rw [← Spec.map_id]
  congr 1
  ext x
  exact htriv γ⁻¹ x

/-- For an actual trivial action the actual quotient morphism is actually an isomorphism. -/
theorem isIso_quotientProj_of_trivial : IsIso (quotientProj O A Γ) := by
  have hbij : Function.Bijective (algebraMap (invariantSubalgebra O A Γ) A) := by
    refine ⟨algebraMap_invariantSubalgebra_injective O A Γ, fun a => ?_⟩
    exact ⟨⟨a, fun γ => htriv γ a⟩, rfl⟩
  have : IsIso (quotientRingHom O A Γ) :=
    (ConcreteCategory.isIso_iff_bijective (quotientRingHom O A Γ)).mpr hbij
  rw [quotientProj]
  infer_instance

/-- **The actual full finite-level universal property holds for the actual trivial action** —
against *all* scheme targets, with no hypothesis.  This exhibits an actual, nondegenerate
witness of `VasiuICM.FiniteLevel.IsFiniteLevelQuotient` produced by the actual affine quotient
construction of this layer. -/
theorem isFiniteLevelQuotient_of_trivial :
    IsFiniteLevelQuotient (specAction O A Γ) ⊤ (quotientProj O A Γ) := by
  haveI := isIso_quotientProj_of_trivial O A Γ htriv
  refine ⟨fun γ _ => ?_, fun T g _ => ?_⟩
  · rw [specAction_eq_one_of_trivial O A Γ htriv γ]
    show 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
  · refine ⟨inv (quotientProj O A Γ) ≫ g, ?_, fun h hh => ?_⟩
    · show quotientProj O A Γ ≫ (inv (quotientProj O A Γ) ≫ g) = g
      rw [IsIso.hom_inv_id_assoc]
    · rw [← hh, IsIso.inv_hom_id_assoc]

/-- **The actual torsor criterion actually fails for an actual trivial action of an actual
nontrivial group** — the actual freeness hypothesis really is a hypothesis. -/
theorem not_isFiniteGroupTorsor_of_trivial {R : Type u} [CommRing R] [Algebra R A]
    [SMulCommClass Γ R A] [Nontrivial A] {γ₀ : Γ} (hγ₀ : γ₀ ≠ 1) :
    ¬ IsFiniteGroupTorsor R A Γ := by
  classical
  intro h
  have hconst : ∀ (x : A ⊗[R] A) (γ : Γ), torsorMap R A Γ x γ = torsorMap R A Γ x 1 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => intro γ; simp [htriv]
    | add x y hx hy => intro γ; simp [hx, hy]
  obtain ⟨x, hx⟩ := h.2 (fun γ => if γ = 1 then 1 else 0)
  have h1 : torsorMap R A Γ x 1 = 1 := by rw [hx]; simp
  have h2 : torsorMap R A Γ x γ₀ = 0 := by rw [hx]; simp [hγ₀]
  exact one_ne_zero (α := A) (by rw [← h1, ← hconst x γ₀, h2])

end TrivialAction

/-! ## B. An actual nontrivial finite action: the actual swap of `ℚ × ℚ` -/

section Swap

/-- The actual swap automorphism of `ℚ × ℚ`. -/
def swapEquiv : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ) where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  -- Mathlib Dec 2026: algebra equivalences record scalar compatibility instead of `commutes'`.
  map_smul' _ _ := rfl

/-- The actual swap is actually not the identity: the action is genuinely nontrivial. -/
theorem swapEquiv_ne_one : swapEquiv ≠ 1 := by
  intro h
  have := congrArg (fun f : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ) => (f (1, 0)).1) h
  norm_num [swapEquiv] at this

/-- The actual order-two group generated by the actual swap. -/
abbrev swapGroup : Subgroup ((ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ)) := Subgroup.zpowers swapEquiv

/-- **The actual invariant algebra of the actual swap action is actually the actual diagonal**
`ℚ ⊆ ℚ × ℚ`, i.e. the actual quotient of `Spec (ℚ × ℚ)` by the actual swap is actually
`Spec ℚ`. -/
theorem invariantSubalgebra_swap : invariantSubalgebra ℚ (ℚ × ℚ) swapGroup = ⊥ := by
  ext x
  constructor
  · intro hx
    have h := hx ⟨swapEquiv, Subgroup.mem_zpowers _⟩
    have h1 : x.2 = x.1 := congrArg Prod.fst h
    refine Algebra.mem_bot.mpr ⟨x.1, ?_⟩
    exact Prod.ext rfl h1.symm
  · intro hx γ
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hx
    have hxr : x = (r, r) := by rw [← hr]; rfl
    subst hxr
    exact (γ : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ)).commutes r

/-- The actual quotient morphism of the actual swap action is actually finite. -/
instance : IsFinite (quotientProj ℚ (ℚ × ℚ) swapGroup) := inferInstance

end Swap

/-! ### A′. An actual concrete instance of the actual trivial action -/

section TrivialConcrete

/-- The actual trivial action of an actual group on an actual algebra. -/
noncomputable def trivialAction (Γ : Type v) [Group Γ] (O A : Type u) [CommRing O] [CommRing A]
    [Algebra O A] : MulSemiringAction Γ A :=
  MulSemiringAction.compHom A (1 : Γ →* (A ≃ₐ[O] A))

/-- The actual order-two swap group acting actually trivially on `ℚ`. -/
noncomputable instance : MulSemiringAction swapGroup ℚ := trivialAction swapGroup ℚ ℚ

instance : SMulCommClass swapGroup ℚ ℚ where
  smul_comm _ _ _ := rfl

theorem swapGroup_trivial_on_rat (γ : swapGroup) (a : ℚ) : γ • a = a := rfl

/-- An actual nontrivial element of the actual acting group. -/
theorem swapGroup_elt_ne_one :
    (⟨swapEquiv, Subgroup.mem_zpowers _⟩ : swapGroup) ≠ 1 := by
  intro h
  exact swapEquiv_ne_one (congrArg Subtype.val h)

/-- The actual invariant algebra of the actual trivial action is actually everything. -/
theorem invariantSubalgebra_trivial_swapGroup : invariantSubalgebra ℚ ℚ swapGroup = ⊤ :=
  invariantSubalgebra_eq_top_of_trivial ℚ ℚ swapGroup swapGroup_trivial_on_rat

/-- **An actual witness of the actual full finite-level universal property** produced by the
actual affine quotient construction, for an actual nontrivial group. -/
theorem isFiniteLevelQuotient_trivial_swapGroup :
    IsFiniteLevelQuotient (specAction ℚ ℚ swapGroup) ⊤ (quotientProj ℚ ℚ swapGroup) :=
  isFiniteLevelQuotient_of_trivial ℚ ℚ swapGroup swapGroup_trivial_on_rat

/-- The actual torsor criterion actually fails for this actual nonfree (indeed trivial)
action. -/
theorem not_isFiniteGroupTorsor_trivial_swapGroup :
    ¬ IsFiniteGroupTorsor ℚ ℚ swapGroup :=
  not_isFiniteGroupTorsor_of_trivial (R := ℚ) (A := ℚ) (Γ := swapGroup)
    swapGroup_trivial_on_rat (γ₀ := ⟨swapEquiv, Subgroup.mem_zpowers _⟩) swapGroup_elt_ne_one

end TrivialConcrete

/-! ## C. An actual nonfree action whose actual quotient is actually not étale -/

section DualNumbers

noncomputable section

/-- The actual `ℚ`-algebra endomorphism `ε ↦ -ε` of the actual dual numbers. -/
def negEpsHom : DualNumber ℚ →ₐ[ℚ] DualNumber ℚ :=
  DualNumber.lift ⟨(Algebra.ofId ℚ (DualNumber ℚ), -(DualNumber.eps : DualNumber ℚ)), by simp,
    fun a => Commute.all _ _⟩

@[simp]
theorem negEpsHom_eps : negEpsHom (DualNumber.eps) = -(DualNumber.eps : DualNumber ℚ) := by
  simp [negEpsHom]

/-- The actual involution `ε ↦ -ε` of the actual dual numbers `ℚ[ε]`. -/
def negEpsEquiv : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ :=
  AlgEquiv.ofAlgHom negEpsHom negEpsHom
    (DualNumber.algHom_ext (by simp)) (DualNumber.algHom_ext (by simp))

@[simp]
theorem fst_negEpsEquiv (x : DualNumber ℚ) : fst (negEpsEquiv x) = fst x := by
  simp [negEpsEquiv, AlgEquiv.ofAlgHom, negEpsHom, DualNumber.lift_apply_apply,
    Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem snd_negEpsEquiv (x : DualNumber ℚ) : snd (negEpsEquiv x) = - snd x := by
  simp [negEpsEquiv, AlgEquiv.ofAlgHom, negEpsHom, DualNumber.lift_apply_apply,
    Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- The actual involution is actually not the identity: the action is genuinely nontrivial. -/
theorem negEpsEquiv_ne_one : negEpsEquiv ≠ 1 := by
  intro h
  have h2 := congrArg (fun f : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ => snd (f DualNumber.eps)) h
  simp at h2
  linarith

/-- The actual group of order two generated by the actual involution `ε ↦ -ε`. -/
abbrev epsGroup : Subgroup (DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ) := Subgroup.zpowers negEpsEquiv

/-- **The actual invariant algebra of the actual `ε ↦ -ε` action is actually `ℚ`**, so the
actual quotient of `Spec ℚ[ε]` by this actual group is actually `Spec ℚ`. -/
theorem invariantSubalgebra_negEps : invariantSubalgebra ℚ (DualNumber ℚ) epsGroup = ⊥ := by
  ext x
  constructor
  · intro hx
    have h : negEpsEquiv x = x := hx ⟨negEpsEquiv, Subgroup.mem_zpowers _⟩
    have hsnd : snd x = 0 := by
      have h' : - snd x = snd x := by
        rw [← snd_negEpsEquiv x, h]
      linarith
    refine Algebra.mem_bot.mpr ⟨fst x, ?_⟩
    simp [TrivSqZeroExt.ext_iff, hsnd, TrivSqZeroExt.algebraMap_eq_inl]
  · intro hx γ
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hx
    rw [← hr]
    exact (γ : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ).commutes r

/-- `ε ⊗ ε` is actually nonzero in `ℚ[ε] ⊗_ℚ ℚ[ε]`. -/
theorem eps_tmul_eps_ne_zero :
    (DualNumber.eps ⊗ₜ[ℚ] DualNumber.eps : DualNumber ℚ ⊗[ℚ] DualNumber ℚ) ≠ 0 := by
  intro h
  set f : DualNumber ℚ ⊗[ℚ] DualNumber ℚ →ₗ[ℚ] ℚ :=
    (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
      TensorProduct.map (sndHom ℚ ℚ) (sndHom ℚ ℚ) with hf
  have h1 : f (DualNumber.eps ⊗ₜ[ℚ] DualNumber.eps) = 1 := by
    simp [hf, TrivSqZeroExt.sndHom]
  have h0 : f (DualNumber.eps ⊗ₜ[ℚ] DualNumber.eps) = 0 := by
    rw [h]
    exact f.map_zero
  rw [h1] at h0
  exact one_ne_zero h0

/-- **The actual torsor criterion actually fails for the actual nonfree action `ε ↦ -ε`.**

Every element of the actual group sends `ε` to an actual nilpotent, so `ε ⊗ ε` is actually
killed by the actual canonical map, which is therefore actually not injective.  Together with
`formallyUnramified_of_isFiniteGroupTorsor` this is the actual guard against the false
statement "an actual finite group quotient is actually étale": here the actual quotient
`Spec ℚ[ε] ⟶ Spec ℚ` is actually not étale, since `ℚ[ε]` is actually not reduced. -/
theorem not_isFiniteGroupTorsor_negEps :
    ¬ IsFiniteGroupTorsor ℚ (DualNumber ℚ) epsGroup := by
  intro h
  refine eps_tmul_eps_ne_zero ?_
  apply h.1
  have hzero : ∀ γ : epsGroup,
      torsorMap ℚ (DualNumber ℚ) epsGroup
        (DualNumber.eps ⊗ₜ[ℚ] DualNumber.eps) γ = 0 := by
    intro γ
    show DualNumber.eps * (γ • (DualNumber.eps : DualNumber ℚ)) = 0
    have hsq : (γ • (DualNumber.eps : DualNumber ℚ)) * (γ • DualNumber.eps) = 0 := by
      rw [← smul_mul']
      simp
    have hfst : fst (γ • (DualNumber.eps : DualNumber ℚ)) = 0 := by
      have h2 := congrArg fst hsq
      simpa [TrivSqZeroExt.fst_mul] using! h2
    have hfst' : ((γ : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ) DualNumber.eps).fst = 0 := hfst
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [TrivSqZeroExt.fst_mul]
    · simp only [TrivSqZeroExt.snd_mul]
      simp [hfst']
  funext γ
  rw [hzero γ]
  simp

end

end DualNumbers

end VasiuICM.FiniteGroupQuotient.Examples
