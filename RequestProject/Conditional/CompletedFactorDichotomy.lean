import Mathlib.RingTheory.Invariant.Defs
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import RequestProject.Conditional.HenselianFactorTransitivity

/-!
# One-factor and split two-factor deductions (long-run §§11–12)

These are the Vasiu-specific consequences of the invariant-ring identity after
henselian factor decomposition.  They are the next layer after factor
transitivity and do not belong to an external standard package.
-/

namespace VasiuICM.Conditional

/-- In a two-element type, a fixed nonidentity element is the only
alternative to the identity.
-/
lemma eq_one_or_eq_of_card_two {Q : Type*} [Group Q] [Fintype Q]
    (q : Q) (hq : q ≠ 1) (hcard : Fintype.card Q = 2) (g : Q) : g = 1 ∨ g = q := by
  by_contra h_contra;
  exact absurd hcard ( by exact ne_of_gt ( Finset.two_lt_card.mpr ⟨ 1, by aesop_cat, q, by aesop_cat, g, by aesop_cat ⟩ ) )

/-- **Long-run §11: a split pair interchanged by the order-two action has
selected factor equal to the base.**

Under an `R`-algebra identification `C ≃ F × F`, suppose the nonidentity element
acts by swap.  Every diagonal pair is then invariant, hence comes from `R`; its
first projection proves surjectivity of `R → F`.  Faithfulness gives injectivity,
and therefore `F ≃ₐ[R] R`.
-/
noncomputable def selectedFactor_equiv_base_of_twoFactors
    {R C F Q : Type*} [CommRing R] [CommRing C] [CommRing F]
    [Algebra R C] [Algebra R F] [Group Q] [Fintype Q]
    (ρ : Q →* (C ≃ₐ[R] C))
    (hInv : letI : MulSemiringAction Q C := MulSemiringAction.compHom _ ρ;
      Algebra.IsInvariant R C Q)
    (q : Q) (hq : q ≠ 1) (hcard : Fintype.card Q = 2)
    (E : C ≃ₐ[R] F × F)
    (hswap : ∀ x : C, E (ρ q x) = Prod.swap (E x))
    (hfaithful : FaithfulSMul R F) : F ≃ₐ[R] R := by
  apply AlgEquiv.symm
  apply AlgEquiv.ofBijective (Algebra.ofId R F)
  constructor
  · exact (faithfulSMul_iff_algebraMap_injective R F).mp hfaithful
  · intro f
    let x : C := E.symm (f, f)
    have hx : ∀ g : Q, ρ g x = x := by
      intro g
      rcases eq_one_or_eq_of_card_two q hq hcard g with rfl | rfl
      · simp
      · apply E.injective
        rw [hswap]
        simp [x]
    obtain ⟨r, hr⟩ := hInv.isInvariant x hx
    refine ⟨r, ?_⟩
    have := congrArg (fun y : C => (E y).1) hr
    simpa [x] using! this

/-- **Long-run §11:** the selected split factor is étale over the base. -/
theorem selectedFactor_isEtale_of_twoFactors
    {R C F Q : Type*} [CommRing R] [CommRing C] [CommRing F]
    [Algebra R C] [Algebra R F] [Group Q] [Fintype Q]
    (ρ : Q →* (C ≃ₐ[R] C))
    (hInv : letI : MulSemiringAction Q C := MulSemiringAction.compHom _ ρ;
      Algebra.IsInvariant R C Q)
    (q : Q) (hq : q ≠ 1) (hcard : Fintype.card Q = 2)
    (E : C ≃ₐ[R] F × F)
    (hswap : ∀ x : C, E (ρ q x) = Prod.swap (E x))
    (hfaithful : FaithfulSMul R F) : Algebra.Etale R F := by
  let e := selectedFactor_equiv_base_of_twoFactors ρ hInv q hq hcard E hswap hfaithful
  exact Algebra.Etale.of_equiv e.symm

/-- **Long-run §12, trivial-action branch:** if every element of a finite
algebra is fixed and the fixed ring is `R`, then a faithful algebra map
`R → F` is an equivalence.
-/
noncomputable def oneFactor_equiv_base_of_trivialAction
    {R F Q : Type*} [CommRing R] [CommRing F] [Algebra R F]
    [Group Q] [MulSemiringAction Q F]
    (hInv : Algebra.IsInvariant R F Q)
    (htriv : ∀ (q : Q) (x : F), q • x = x)
    (hfaithful : FaithfulSMul R F) : F ≃ₐ[R] R := by
  apply AlgEquiv.symm
  apply AlgEquiv.ofBijective (Algebra.ofId R F)
  constructor
  · exact (faithfulSMul_iff_algebraMap_injective R F).mp hfaithful
  · intro x
    obtain ⟨r, hr⟩ := hInv.isInvariant x (htriv · x)
    exact ⟨r, hr⟩

/-- **Long-run §12:** the one-factor trivial-action branch is étale. -/
theorem oneFactor_isEtale_of_trivialAction
    {R F Q : Type*} [CommRing R] [CommRing F] [Algebra R F]
    [Group Q] [MulSemiringAction Q F]
    (hInv : Algebra.IsInvariant R F Q)
    (htriv : ∀ (q : Q) (x : F), q • x = x)
    (hfaithful : FaithfulSMul R F) : Algebra.Etale R F := by
  let e := oneFactor_equiv_base_of_trivialAction hInv htriv hfaithful
  exact Algebra.Etale.of_equiv e.symm

end VasiuICM.Conditional
