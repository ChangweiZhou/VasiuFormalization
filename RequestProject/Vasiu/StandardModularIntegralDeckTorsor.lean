import RequestProject.Vasiu.StandardModularIntegralAdjointFiniteAlgebra
import RequestProject.Concrete.FpqcFiniteGroupTorsor

/-!
# The actual finite residual deck torsor

The existing invariant/anti-invariant decomposition and rank-two basis give
an explicit inverse to the finite-group torsor map. This supplies the fpqc
quotient universal property against all scheme targets for the actual deck
projection. The proof bodies are isolated from the broad rational-production
index and from any full-adelic fixed-level action.

The averaging denominator 2 must be a unit. No finite-level extension
property or desired generic identification is assumed. Identification with
an adelic level remains a separate source-level task.
-/

noncomputable section
namespace VasiuICM
namespace StandardModularIntegralDeckQuotient
open StandardModularIntegralLevelThree (CoordinateRing)
open StandardModularIntegralDeckInvolution StandardModularIntegralAdjointQuotient
open VasiuICM.FiniteGroupQuotient TensorProduct
open scoped TensorProduct
attribute [local instance] affineSelfDistribMulAction
attribute [local instance] StandardModularIntegralAdjointQuotient.affineSelfModule

private theorem subalgebra_mul_tmul {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] (S : Subalgebra R A) (s : S) (a b : A) :
    ((s : A) * a) ⊗ₜ[S] b = a ⊗ₜ[S] ((s : A) * b) := by
  change (s • a) ⊗ₜ[S] b = a ⊗ₜ[S] (s • b)
  exact Quotient.sound' (AddConGen.Rel.of _ _ (TensorProduct.Eqv.of_smul s a b))

/-! ## The invariant / anti-invariant decomposition -/

section TwoUnit

variable (R : Type) [CommRing R] (h2 : IsUnit (2 : R))

/-- The inverse of `2` in the level-three coordinate ring. -/
def twoInv : CoordinateRing R := ↑((two_isUnit R h2).unit⁻¹)

theorem two_mul_twoInv : (2 : CoordinateRing R) * twoInv R h2 = 1 :=
  (two_isUnit R h2).unit.mul_inv

theorem sigmaRingHom_twoInv : sigmaRingHom R (twoInv R h2) = twoInv R h2 :=
  sigmaRingHom_two_inv R h2

/-- The invariant part of an element of the cover ring. -/
def invPart (x : CoordinateRing R) : CoordinateRing R :=
  twoInv R h2 * (x + sigmaRingHom R x)

/-- The anti-invariant part of an element of the cover ring, divided by `C`. -/
def antiPart (x : CoordinateRing R) : CoordinateRing R :=
  twoInv R h2 * cInv R * (x - sigmaRingHom R x)

theorem sigmaRingHom_invPart (x : CoordinateRing R) :
    sigmaRingHom R (invPart R h2 x) = invPart R h2 x := by
  rw [invPart, map_mul, map_add, sigmaRingHom_sigmaRingHom, sigmaRingHom_twoInv]
  ring

theorem sigmaRingHom_antiPart (x : CoordinateRing R) :
    sigmaRingHom R (antiPart R h2 x) = antiPart R h2 x := by
  rw [antiPart, map_mul, map_mul, map_sub, sigmaRingHom_sigmaRingHom, sigmaRingHom_twoInv,
    sigmaRingHom_cInv]
  ring

theorem invPart_mem (x : CoordinateRing R) :
    invPart R h2 x ∈ invariantSubalgebra R (CoordinateRing R) DeckGroup :=
  (mem_invariantSubalgebra_iff_sigma R _).mpr (sigmaRingHom_invPart R h2 x)

theorem antiPart_mem (x : CoordinateRing R) :
    antiPart R h2 x ∈ invariantSubalgebra R (CoordinateRing R) DeckGroup :=
  (mem_invariantSubalgebra_iff_sigma R _).mpr (sigmaRingHom_antiPart R h2 x)

/-- **The invariant / anti-invariant decomposition** `x = u + v · C` with `u`
and `v` deck invariant. -/
theorem invPart_add_antiPart_mul_c (x : CoordinateRing R) :
    invPart R h2 x + antiPart R h2 x * c R = x := by
  have hc := c_mul_cInv R
  have ht := two_mul_twoInv R h2
  rw [invPart, antiPart]
  linear_combination x * ht + (twoInv R h2 * (x - sigmaRingHom R x)) * hc

include h2 in
/-- **Freeness of the decomposition**: `1` and `C` are linearly independent
over the invariants. -/
theorem eq_zero_of_invariant_combination (u v : CoordinateRing R)
    (hu : sigmaRingHom R u = u) (hv : sigmaRingHom R v = v)
    (huv : u + v * c R = 0) : u = 0 ∧ v = 0 := by
  have hsig : u - v * c R = 0 := by
    have := congrArg (sigmaRingHom R) huv
    rw [map_add, map_mul, hu, hv, sigmaRingHom_c, map_zero] at this
    linear_combination this
  have hu2 : (2 : CoordinateRing R) * u = 0 := by linear_combination huv + hsig
  have hu0 : u = 0 := (two_isUnit R h2).mul_right_eq_zero.mp hu2
  have hv2 : (2 : CoordinateRing R) * (v * c R) = 0 := by linear_combination huv - hsig
  have hvc : v * c R = 0 := (two_isUnit R h2).mul_right_eq_zero.mp hv2
  exact ⟨hu0, (c_isUnit R).mul_left_eq_zero.mp hvc⟩

/-! ## The cover is free of rank two over the invariants -/

include h2 in
/-- Every element of the cover ring is an invariant combination of `1` and
`C`. -/
theorem span_one_c_eq_top_invariant :
    Submodule.span (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      ({1, c R} : Set (CoordinateRing R)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  refine Submodule.mem_span_pair.mpr ⟨⟨invPart R h2 x, invPart_mem R h2 x⟩,
    ⟨antiPart R h2 x, antiPart_mem R h2 x⟩, ?_⟩
  have e1 : (⟨invPart R h2 x, invPart_mem R h2 x⟩ :
      invariantSubalgebra R (CoordinateRing R) DeckGroup) • (1 : CoordinateRing R) =
      invPart R h2 x := by
    change invPart R h2 x * (1 : CoordinateRing R) = _
    ring
  have e2 : (⟨antiPart R h2 x, antiPart_mem R h2 x⟩ :
      invariantSubalgebra R (CoordinateRing R) DeckGroup) • c R =
      antiPart R h2 x * c R := rfl
  rw [e1, e2]
  exact invPart_add_antiPart_mul_c R h2 x

include h2 in
/-- **The cover is a finite module over the deck invariants.** -/
theorem moduleFinite_invariant :
    Module.Finite (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      (CoordinateRing R) := by
  classical
  refine ⟨⟨{1, c R}, ?_⟩⟩
  have hset : ((({1, c R} : Finset (CoordinateRing R)) : Set (CoordinateRing R))) =
      ({1, c R} : Set (CoordinateRing R)) := by simp
  rw [hset]
  exact span_one_c_eq_top_invariant R h2

include h2 in
theorem deckLinearIndependent :
    LinearIndependent (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      ![(1 : CoordinateRing R), c R] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hs : sigmaRingHom R (s : CoordinateRing R) = s :=
    (mem_invariantSubalgebra_iff_sigma R _).mp s.2
  have ht : sigmaRingHom R (t : CoordinateRing R) = t :=
    (mem_invariantSubalgebra_iff_sigma R _).mp t.2
  have hst' : (s : CoordinateRing R) + (t : CoordinateRing R) * c R = 0 := by
    have e1 : s • (1 : CoordinateRing R) = (s : CoordinateRing R) := by
      change (s : CoordinateRing R) * (1 : CoordinateRing R) = _
      ring
    have e2 : t • c R = (t : CoordinateRing R) * c R := rfl
    rw [e1, e2] at hst
    exact hst
  obtain ⟨hs0, ht0⟩ := eq_zero_of_invariant_combination R h2 _ _ hs ht hst'
  exact ⟨Subtype.ext hs0, Subtype.ext ht0⟩

include h2 in
/-- **The cover is free of rank two over the deck invariants**, with basis
`1, C`. -/
def deckBasis :
    Module.Basis (Fin 2) (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      (CoordinateRing R) :=
  Module.Basis.mk (deckLinearIndependent R h2) (by
    have hr : Set.range ![(1 : CoordinateRing R), c R] = {1, c R} := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [hr, span_one_c_eq_top_invariant R h2])

include h2 in
@[simp] theorem deckBasis_apply (i : Fin 2) :
    deckBasis R h2 i = ![(1 : CoordinateRing R), c R] i :=
  Module.Basis.mk_apply _ _ i

include h2 in
/-- The cover is an actual free module over the deck invariants. -/
theorem deckFree :
    Module.Free (invariantSubalgebra R (CoordinateRing R) DeckGroup) (CoordinateRing R) :=
  Module.Free.of_basis (deckBasis R h2)

include h2 in
/-- The cover is actually faithfully flat over the deck invariants. -/
theorem deckFaithfullyFlat [Nontrivial (CoordinateRing R)] :
    Module.FaithfullyFlat (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      (CoordinateRing R) :=
  haveI := deckFree R h2
  inferInstance

/-! ## The deck action is free: the cover is a torsor over the invariants -/

/-- The candidate inverse of the canonical torsor map
`A ⊗_{A^σ} A → ∏_Γ A`, written in the invariant basis `1, C`. -/
def torsorInv (f : DeckGroup → CoordinateRing R) :
    CoordinateRing R ⊗[invariantSubalgebra R (CoordinateRing R) DeckGroup] CoordinateRing R :=
  (twoInv R h2 * (f 1 + f deckGen)) ⊗ₜ[invariantSubalgebra R (CoordinateRing R) DeckGroup]
      (1 : CoordinateRing R) +
    (twoInv R h2 * cInv R * (f 1 - f deckGen)) ⊗ₜ[invariantSubalgebra R (CoordinateRing R)
      DeckGroup] c R

theorem torsorInv_add (f g : DeckGroup → CoordinateRing R) :
    torsorInv R h2 (f + g) = torsorInv R h2 f + torsorInv R h2 g := by
  have e1 : twoInv R h2 * ((f + g) 1 + (f + g) deckGen) =
      twoInv R h2 * (f 1 + f deckGen) + twoInv R h2 * (g 1 + g deckGen) := by
    show twoInv R h2 * ((f 1 + g 1) + (f deckGen + g deckGen)) = _
    ring
  have e2 : twoInv R h2 * cInv R * ((f + g) 1 - (f + g) deckGen) =
      twoInv R h2 * cInv R * (f 1 - f deckGen) +
        twoInv R h2 * cInv R * (g 1 - g deckGen) := by
    show twoInv R h2 * cInv R * ((f 1 + g 1) - (f deckGen + g deckGen)) = _
    ring
  rw [torsorInv, torsorInv, torsorInv, e1, e2, TensorProduct.add_tmul, TensorProduct.add_tmul]
  abel

theorem torsorInv_zero : torsorInv R h2 (0 : DeckGroup → CoordinateRing R) = 0 := by
  have e1 : twoInv R h2 * ((0 : DeckGroup → CoordinateRing R) 1 +
      (0 : DeckGroup → CoordinateRing R) deckGen) = 0 := by
    show twoInv R h2 * ((0 : CoordinateRing R) + 0) = 0
    ring
  have e2 : twoInv R h2 * cInv R * ((0 : DeckGroup → CoordinateRing R) 1 -
      (0 : DeckGroup → CoordinateRing R) deckGen) = 0 := by
    show twoInv R h2 * cInv R * ((0 : CoordinateRing R) - 0) = 0
    ring
  rw [torsorInv, e1, e2, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]

/-- The canonical torsor map is actually surjective: `torsorInv` is an actual
right inverse. -/
theorem torsorMap_torsorInv (f : DeckGroup → CoordinateRing R) :
    torsorMap (invariantSubalgebra R (CoordinateRing R) DeckGroup) (CoordinateRing R)
      DeckGroup (torsorInv R h2 f) = f := by
  have hc := c_mul_cInv R
  have ht := two_mul_twoInv R h2
  funext g
  rw [torsorInv, map_add, Pi.add_apply, torsorMap_tmul, torsorMap_tmul]
  rcases deckGroup_cases g with hg | hg <;> subst hg
  · rw [one_smul, one_smul]
    linear_combination f 1 * ht + (twoInv R h2 * (f 1 - f deckGen)) * hc
  · rw [smul_one, deckGen_smul, sigmaRingHom_c]
    linear_combination f deckGen * ht - (twoInv R h2 * (f 1 - f deckGen)) * hc

/-- The canonical torsor map is actually injective: `torsorInv` is an actual
left inverse. -/
theorem torsorInv_torsorMap
    (x : CoordinateRing R ⊗[invariantSubalgebra R (CoordinateRing R) DeckGroup]
      CoordinateRing R) :
    torsorInv R h2 (torsorMap (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      (CoordinateRing R) DeckGroup x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, torsorInv_zero]
  | add x y hx hy => rw [map_add, torsorInv_add, hx, hy]
  | tmul a b =>
    set S := invariantSubalgebra R (CoordinateRing R) DeckGroup with hS
    set u : S := ⟨invPart R h2 b, invPart_mem R h2 b⟩ with hu
    set v : S := ⟨antiPart R h2 b, antiPart_mem R h2 b⟩ with hv
    have hf1 : torsorMap S (CoordinateRing R) DeckGroup (a ⊗ₜ[S] b) 1 = a * b := by
      rw [torsorMap_tmul, one_smul]
    have hfg : torsorMap S (CoordinateRing R) DeckGroup (a ⊗ₜ[S] b) deckGen =
        a * sigmaRingHom R b := by
      rw [torsorMap_tmul, deckGen_smul]
    rw [torsorInv, hf1, hfg]
    have e1 : twoInv R h2 * (a * b + a * sigmaRingHom R b) = (u : CoordinateRing R) * a := by
      show _ = invPart R h2 b * a
      rw [invPart]
      ring
    have e2 : twoInv R h2 * cInv R * (a * b - a * sigmaRingHom R b) =
        (v : CoordinateRing R) * a := by
      show _ = antiPart R h2 b * a
      rw [antiPart]
      ring
    rw [e1, e2]
    have s1 : ((u : CoordinateRing R) * a) ⊗ₜ[S] (1 : CoordinateRing R) =
        a ⊗ₜ[S] (u : CoordinateRing R) := by
      simpa only [mul_one] using!
        (subalgebra_mul_tmul (R := R) S u a (1 : CoordinateRing R))
    have s2 : ((v : CoordinateRing R) * a) ⊗ₜ[S] c R =
        a ⊗ₜ[S] ((v : CoordinateRing R) * c R) := by
      exact subalgebra_mul_tmul (R := R) S v a (c R)
    rw [s1, s2, ← TensorProduct.tmul_add]
    exact congrArg (fun z : CoordinateRing R => a ⊗ₜ[S] z)
      (invPart_add_antiPart_mul_c R h2 b)

include h2 in
/-- **The deck action is actually free**: the canonical map
`A ⊗_{A^σ} A → ∏_Γ A` is actually bijective, so `Spec A → Spec A^σ` is an
actual order-two torsor. -/
theorem isFiniteGroupTorsor :
    IsFiniteGroupTorsor (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      (CoordinateRing R) DeckGroup :=
  Function.bijective_iff_has_inverse.mpr
    ⟨torsorInv R h2, torsorInv_torsorMap R h2, torsorMap_torsorInv R h2⟩

include h2 in
/-- **The deck quotient is an actual fpqc torsor.** -/
theorem isFpqcFreeQuotientAction [Nontrivial (CoordinateRing R)] :
    IsFpqcFreeQuotientAction R (CoordinateRing R) DeckGroup :=
  { torsor := isFiniteGroupTorsor R h2
    faithfullyFlat := deckFaithfullyFlat R h2 }

include h2 in
/-- The cover is actually formally unramified over the deck invariants. -/
theorem formallyUnramified_deck :
    Algebra.FormallyUnramified (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      (CoordinateRing R) :=
  formallyUnramified_of_isFiniteGroupTorsor (isFiniteGroupTorsor R h2)

end TwoUnit

/-! ## The actual finite quotient scheme -/

section QuotientScheme

open AlgebraicGeometry CategoryTheory

variable (R : Type) [CommRing R] (h2 : IsUnit (2 : R))

/-- **The actual order-two deck quotient scheme** of the level-three model over
`R`: the second stage `(C_p/K(3)) / (H₀⁺/K(3))` of the two-stage quotient, built
by the repository machinery as the spectrum of the deck invariants. -/
abbrev deckQuotientScheme : Scheme := quotientScheme R (CoordinateRing R) DeckGroup

/-- **The actual quotient projection** `C_p/K(3) ⟶ (C_p/K(3))/(H₀⁺/K(3))`. -/
abbrev deckQuotientProj :
    affineModel (CoordinateRing R) ⟶ deckQuotientScheme R :=
  quotientProj R (CoordinateRing R) DeckGroup

/-- The actual action of the order-two deck group on the level-three model,
as an actual Hecke action over the base. -/
abbrev deckSpecAction :
    VasiuICM.FiniteLevel.HeckeAction DeckGroup (affineStructMap R (CoordinateRing R)) :=
  specAction R (CoordinateRing R) DeckGroup

/-- **The actual quotient projection is actually integral.** -/
theorem isIntegralHom_deckQuotientProj : IsIntegralHom (deckQuotientProj R) :=
  inferInstance

include h2 in
/-- **The actual quotient projection is actually finite.** -/
theorem isFinite_deckQuotientProj : IsFinite (deckQuotientProj R) := by
  haveI := moduleFinite_invariant R h2
  rw [show deckQuotientProj R = Spec.map (quotientRingHom R (CoordinateRing R) DeckGroup) from
    rfl, quotientRingHom]
  exact (IsFinite.SpecMap_iff _).mpr (moduleFinite_invariant R h2)

/-- The actual quotient universal property against actual affine targets, with
no hypotheses at all. -/
theorem isAffineTargetQuotient_deckQuotientProj :
    IsAffineTargetQuotient (deckSpecAction R) ⊤ (deckQuotientProj R) :=
  isAffineTargetQuotient_quotientProj R (CoordinateRing R) DeckGroup

include h2 in
/-- **The full finite-level quotient universal property** of the order-two deck
quotient, against all scheme targets and with no remaining boundary: the deck
action is an actual fpqc torsor, so fpqc descent applies. -/
theorem isFiniteLevelQuotient_deckQuotientProj [Nontrivial (CoordinateRing R)] :
    VasiuICM.FiniteLevel.IsFiniteLevelQuotient (deckSpecAction R) ⊤ (deckQuotientProj R) :=
  isFiniteLevelQuotient_quotientProj_of_fpqc (isFpqcFreeQuotientAction R h2)

include h2 in
/-- The actual quotient projection is actually flat. -/
theorem flat_deckQuotientProj [Nontrivial (CoordinateRing R)] :
    Flat (deckQuotientProj R) :=
  flat_quotientProj_of_fpqc (isFpqcFreeQuotientAction R h2)

include h2 in
/-- The actual quotient projection is actually surjective. -/
theorem surjective_deckQuotientProj [Nontrivial (CoordinateRing R)] :
    Surjective (deckQuotientProj R) :=
  surjective_quotientProj_of_fpqc (isFpqcFreeQuotientAction R h2)

include h2 in
/-- **The actual quotient projection is actually finite étale** as soon as the
cover is of actual finite presentation over the invariants; finiteness, flatness
and unramifiedness are unconditional above. -/
theorem etale_deck_of_finitePresentation
    [Algebra.FinitePresentation (invariantSubalgebra R (CoordinateRing R) DeckGroup)
      (CoordinateRing R)] [Nontrivial (CoordinateRing R)] :
    Algebra.Etale (invariantSubalgebra R (CoordinateRing R) DeckGroup) (CoordinateRing R) :=
  etale_of_isFpqcFiniteGroupTorsor (isFpqcFreeQuotientAction R h2)

end QuotientScheme

end StandardModularIntegralDeckQuotient
end VasiuICM
#print axioms VasiuICM.StandardModularIntegralDeckQuotient.deckBasis
#print axioms VasiuICM.StandardModularIntegralDeckQuotient.isFiniteGroupTorsor
#print axioms VasiuICM.StandardModularIntegralDeckQuotient.isFiniteLevelQuotient_deckQuotientProj
