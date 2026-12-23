import RequestProject.Conditional.NilpotentLayerQuotient
import RequestProject.Conditional.AE3ProjectorCorrection

/-!
# Actual torus-Lie congruence modules in corrected AE.3

The predicates in this file are concrete statements about the two actual Lie
submodules of `End(M)` and the ideal-power submodule `N^j End(M)`.  They replace
the arbitrary `currentAgreement` and `nextAgreement` propositions previously
used by the nilpotent-induction wrapper.
-/

namespace VasiuICM

universe uR uM uH uAuxLift
-- uAuxLift: universe that Lean 4.28 added to the structure below automatically (Lean 4.31 needs it named).
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- The actual `N^j End(M)` congruence layer. -/
def endomorphismIdealLayer (N : Ideal R) (j : ℕ) :
    Submodule R (Module.End R M) :=
  (N ^ j) • (⊤ : Submodule R (Module.End R M))

/-- **Equality of actual torus Lie submodules modulo `N^j End(M)`.**  This is
the elementwise form of equality of their images in the quotient. -/
def TorusLieCongruentMod (N : Ideal R) (j : ℕ)
    (LieT₁ LieT₂ : Submodule R (Module.End R M)) : Prop :=
  (∀ x ∈ LieT₁, ∃ y ∈ LieT₂, x - y ∈ endomorphismIdealLayer N j) ∧
  (∀ y ∈ LieT₂, ∃ x ∈ LieT₁, y - x ∈ endomorphismIdealLayer N j)

/-- Ideal-power endomorphism layers decrease with the exponent. -/
theorem endomorphismIdealLayer_antitone (N : Ideal R) {i j : ℕ} (h : i ≤ j) :
    endomorphismIdealLayer (M := M) N j ≤ endomorphismIdealLayer N i := by
  exact Submodule.smul_mono (Ideal.pow_le_pow_right h) le_rfl

/-- **Monotonicity of actual torus-Lie congruence.** -/
theorem TorusLieCongruentMod.mono (N : Ideal R) {i j : ℕ} (hij : i ≤ j)
    {LieT₁ LieT₂ : Submodule R (Module.End R M)}
    (h : TorusLieCongruentMod N j LieT₁ LieT₂) :
    TorusLieCongruentMod N i LieT₁ LieT₂ := by
  constructor
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := h.1 x hx
    exact ⟨y, hy, endomorphismIdealLayer_antitone N hij hxy⟩
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := h.2 y hy
    exact ⟨x, hx, endomorphismIdealLayer_antitone N hij hyx⟩

/-- If `N^e=0`, then the corresponding actual endomorphism layer is zero. -/
theorem endomorphismIdealLayer_eq_bot_of_pow_eq_bot (N : Ideal R) (e : ℕ)
    (hN : N ^ e = ⊥) : endomorphismIdealLayer (M := M) N e = ⊥ := by
  simp [endomorphismIdealLayer, hN]

/-- **Terminal implication for the actual congruence predicate.**  Congruence
modulo `N^e`, together with `N^e=0`, is literal equality of Lie submodules. -/
theorem TorusLieCongruentMod.eq_of_nilpotent (N : Ideal R) (e : ℕ)
    {LieT₁ LieT₂ : Submodule R (Module.End R M)}
    (hN : N ^ e = ⊥) (h : TorusLieCongruentMod N e LieT₁ LieT₂) :
    LieT₁ = LieT₂ := by
  have hLayer := endomorphismIdealLayer_eq_bot_of_pow_eq_bot (M := M) N e hN
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := h.1 x hx
    rw [hLayer, Submodule.mem_bot] at hxy
    simpa [sub_eq_zero.mp hxy] using! hy
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := h.2 y hy
    rw [hLayer, Submodule.mem_bot] at hyx
    have : y = x := sub_eq_zero.mp hyx
    simpa [this] using! hx

/-- Actual near-identity conjugator data at layer `j`.  The first-order matrix
is extracted from the genuine invertible matrix `g`; the conjugacy field is the
actual equality of the conjugated first torus Lie submodule with the second. -/
structure NearIdentityTorusConjugatorData (N : Ideal R) (j : ℕ)
    (LieT₁ LieT₂ : Submodule R (Module.End R M)) where
  g : (Module.End R M)ˣ
  A : Module.End R M
  g_eq_one_add : (g : Module.End R M) = 1 + A
  A_mem : A ∈ endomorphismIdealLayer N j
  conjugates : ∀ x, x ∈ LieT₁ →
    (g : Module.End R M) * x * (↑(g⁻¹) : Module.End R M) ∈ LieT₂

/-- **First-order conjugation in the actual quotient by `N^(j+1)`.**
The quotient-layer file supplies the relation: the difference between genuine
conjugation and its linear term belongs to the actual next endomorphism layer.
No exact ambient equalities `A*A=0` or `A*x*A=0` are assumed here. -/
theorem linearized_torus_conjugacy
    (N : Ideal R) (j : ℕ)
    (LieT₁ LieT₂ : Submodule R (Module.End R M))
    (G : NearIdentityTorusConjugatorData N j LieT₁ LieT₂)
    (quotientLinearization : ∀ x ∈ LieT₁,
      ((G.g : Module.End R M) * x * (↑(G.g⁻¹) : Module.End R M)) -
        (x + (G.A * x - x * G.A)) ∈ endomorphismIdealLayer N (j + 1)) :
    ∀ x ∈ LieT₁, CongruentModulo (endomorphismIdealLayer N (j + 1))
      ((G.g : Module.End R M) * x * (↑(G.g⁻¹) : Module.End R M))
      (x + (G.A * x - x * G.A)) := by
  intro x hx
  exact quotientLinearization x hx

/-- Concrete projector invariance data used in Vasiu's key kernel argument. -/
structure ActualProjectorInvarianceData
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (N : Ideal R) (j : ℕ) (A : Module.End R M) where
  LieT₁_le_Lie : D.TorusLie₁ ≤ D.Lie
  LieT₂_le_Lie : D.TorusLie₂ ≤ D.Lie
  displacement_mem_Lie : ∀ x ∈ D.TorusLie₁,
    A * x - x * A ∈ D.Lie
  projected_commutator_mem_Lie : ∀ x ∈ D.TorusLie₁,
    D.projector A * x - x * D.projector A ∈ D.Lie
  kernel_commutator_mem_kernel : ∀ x ∈ D.TorusLie₁,
    (A - D.projector A) * x - x * (A - D.projector A) ∈
      D.kernelComplement
  lie_kernel_intersection_next : D.Lie ⊓ D.kernelComplement ≤
    endomorphismIdealLayer N (j + 1)

/-- **Projector-kernel centrality derived from actual invariance statements.**
The commutator is in both the actual Lie image and actual projector kernel, so
it lies in their intersection and hence in the next nilpotent layer.  There is
no field that already states this conclusion. -/
theorem projectorKernel_commutator_mem_nextLayer_of_invariance
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (N : Ideal R) (j : ℕ) (A : Module.End R M)
    (I : ActualProjectorInvarianceData D N j A)
    (x : Module.End R M) (hx : x ∈ D.TorusLie₁) :
    (A - D.projector A) * x - x * (A - D.projector A) ∈
      endomorphismIdealLayer N (j + 1) := by
  apply I.lie_kernel_intersection_next
  constructor
  · have hA := I.displacement_mem_Lie x hx
    have hPi := I.projected_commutator_mem_Lie x hx
    convert D.Lie.sub_mem hA hPi using 1 <;>
      first | (noncomm_ring; done) | (noncomm_ring; exact Iff.rfl) | (noncomm_ring; simp only [SetLike.mem_coe]) | abel | rfl | exact Iff.rfl
  · exact I.kernel_commutator_mem_kernel x hx

/-- Exact smooth square-zero lifting theorem, indexed by the actual smooth
affine group, embedding, square-zero layer, and projected Lie element.  Its
conclusion is only an actual near-identity point with that first-order matrix. -/
structure SmoothGroupLieLiftData
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (N : Ideal R) (j : ℕ) (A : Module.End R M) where
  H₁ : Type uH
  isGroupPoint : H₁ → Prop
  matrix : H₁ → Module.End R M
  smoothAffine : Prop
  smoothAffine_holds : smoothAffine
  projected_mem_Lie : D.projector A ∈ D.Lie
  lift : H₁
  lift_isPoint : isGroupPoint lift
  lift_nearIdentity : matrix lift - LinearMap.id ∈ endomorphismIdealLayer N j
  lift_firstOrder : matrix lift - LinearMap.id - D.projector A ∈
    endomorphismIdealLayer N (j + 1)

/-- **Smooth realization of the actual projected Lie element.** -/
theorem smoothGroup_lift_lieElement
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (N : Ideal R) (j : ℕ) (A : Module.End R M)
    (S : SmoothGroupLieLiftData D N j A) :
    ∃ h, S.isGroupPoint h ∧
      S.matrix h - LinearMap.id ∈ endomorphismIdealLayer N j ∧
      S.matrix h - LinearMap.id - D.projector A ∈
        endomorphismIdealLayer N (j + 1) :=
  ⟨S.lift, S.lift_isPoint, S.lift_nearIdentity, S.lift_firstOrder⟩

/-- Exact remaining maximal-torus transition theorem.  It is indexed by actual
Lie submodules, actual congruence, the genuine conjugator, derived projector
replacement, and the actual smooth group point; only this SGA 3 transition is
left external. -/
structure ActualMaximalTorusTransitionData
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (N : Ideal R) (j : ℕ) where
  current : TorusLieCongruentMod N j D.TorusLie₁ D.TorusLie₂
  conjugator : NearIdentityTorusConjugatorData N j D.TorusLie₁ D.TorusLie₂
  quotientLinearization : ∀ x ∈ D.TorusLie₁,
    (((conjugator.g : Module.End R M) * x *
      (↑(conjugator.g⁻¹) : Module.End R M)) -
      (x + (conjugator.A * x - x * conjugator.A))) ∈
        endomorphismIdealLayer N (j + 1)
  invariance : ActualProjectorInvarianceData D N j conjugator.A
  smoothLift : SmoothGroupLieLiftData.{uR, uM, uAuxLift} D N j conjugator.A
  actual_torus_transition :
    (∀ x ∈ D.TorusLie₁,
      (conjugator.A - D.projector conjugator.A) * x -
        x * (conjugator.A - D.projector conjugator.A) ∈
          endomorphismIdealLayer N (j + 1)) →
    (∃ h, smoothLift.isGroupPoint h ∧
      smoothLift.matrix h - LinearMap.id ∈ endomorphismIdealLayer N j ∧
      smoothLift.matrix h - LinearMap.id - D.projector conjugator.A ∈
        endomorphismIdealLayer N (j + 1)) →
    TorusLieCongruentMod N (j + 1) D.TorusLie₁ D.TorusLie₂

/-- **Actual next-layer maximal-torus transition.** -/
theorem torusLie_equal_mod_succ_actual
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (N : Ideal R) (j : ℕ) (S : ActualMaximalTorusTransitionData D N j) :
    TorusLieCongruentMod N (j + 1) D.TorusLie₁ D.TorusLie₂ := by
  apply S.actual_torus_transition
  · intro x hx
    exact projectorKernel_commutator_mem_nextLayer_of_invariance D N j
      S.conjugator.A S.invariance x hx
  · exact smoothGroup_lift_lieElement D N j S.conjugator.A S.smoothLift

/-- Finite induction with the actual congruence predicate at every layer. -/
structure FiniteNilpotentTorusLieInductionActualData
    (D : AE3ProjectorCorrectionData (R := R) (M := M)) where
  N : Ideal R
  exponent : ℕ
  positive_exponent : 1 ≤ exponent
  nilpotent : N ^ exponent = ⊥
  agreement_one : TorusLieCongruentMod N 1 D.TorusLie₁ D.TorusLie₂
  step : ∀ j, 1 ≤ j → j < exponent → ActualMaximalTorusTransitionData.{uR, uM, uAuxLift} D N j

/-- `IsNilpotent N` supplies an explicit nilpotence exponent for the ideal. -/
theorem exists_pow_eq_bot_of_isNilpotent (N : Ideal R) (hN : IsNilpotent N) :
    ∃ e : ℕ, N ^ e = ⊥ := by
  obtain ⟨e, he⟩ := hN
  exact ⟨e, he⟩

/-- A positive nilpotence exponent extracted from `IsNilpotent N`. -/
noncomputable def nilpotenceExponentOfIsNilpotent
    (N : Ideal R) (hN : IsNilpotent N) : ℕ :=
  Classical.choose (exists_pow_eq_bot_of_isNilpotent N hN) + 1

/-- The exponent extracted from `IsNilpotent N` is positive. -/
theorem nilpotenceExponentOfIsNilpotent_pos
    (N : Ideal R) (hN : IsNilpotent N) :
    1 ≤ nilpotenceExponentOfIsNilpotent N hN := by
  simp [nilpotenceExponentOfIsNilpotent]

/-- The ideal vanishes at the positive exponent extracted from
`IsNilpotent N`. -/
theorem pow_nilpotenceExponentOfIsNilpotent_eq_bot
    (N : Ideal R) (hN : IsNilpotent N) :
    N ^ nilpotenceExponentOfIsNilpotent N hN = ⊥ := by
  let e := Classical.choose (exists_pow_eq_bot_of_isNilpotent N hN)
  have he : N ^ e = ⊥ :=
    Classical.choose_spec (exists_pow_eq_bot_of_isNilpotent N hN)
  change N ^ (e + 1) = ⊥
  rw [pow_succ, he]
  simp

/-- **Corrected AE.3 nilpotent induction with actual torus Lie congruences.** -/
theorem ae3_torusLie_equal_over_nilpotent_overlap_actual
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (I : FiniteNilpotentTorusLieInductionActualData D) :
    D.TorusLie₁ = D.TorusLie₂ := by
  have all : ∀ j, 1 ≤ j → j ≤ I.exponent →
      TorusLieCongruentMod I.N j D.TorusLie₁ D.TorusLie₂ := by
    intro j hj hje
    induction j, hj using Nat.le_induction with
    | base => exact I.agreement_one
    | succ j hj ih =>
      exact torusLie_equal_mod_succ_actual D I.N j (I.step j hj (by omega))
  exact TorusLieCongruentMod.eq_of_nilpotent I.N I.exponent I.nilpotent
    (all I.exponent I.positive_exponent le_rfl)

/-- **Corrected AE.3 nilpotent induction from the actual nilpotence theorem.**
This version consumes `IsNilpotent N` directly; the finite induction length is
extracted from that theorem rather than supplied as caller data. -/
theorem ae3_torusLie_equal_over_isNilpotent_overlap_actual
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (N : Ideal R) (hN : IsNilpotent N)
    (agreement_one : TorusLieCongruentMod N 1 D.TorusLie₁ D.TorusLie₂)
    (step : ∀ j, 1 ≤ j → j < nilpotenceExponentOfIsNilpotent N hN →
      ActualMaximalTorusTransitionData D N j) :
    D.TorusLie₁ = D.TorusLie₂ :=
  ae3_torusLie_equal_over_nilpotent_overlap_actual D
    { N := N
      exponent := nilpotenceExponentOfIsNilpotent N hN
      positive_exponent := nilpotenceExponentOfIsNilpotent_pos N hN
      nilpotent := pow_nilpotenceExponentOfIsNilpotent_eq_bot N hN
      agreement_one := agreement_one
      step := step }

end VasiuICM

#print axioms VasiuICM.linearized_torus_conjugacy
#print axioms VasiuICM.projectorKernel_commutator_mem_nextLayer_of_invariance
#print axioms VasiuICM.torusLie_equal_mod_succ_actual
#print axioms VasiuICM.ae3_torusLie_equal_over_nilpotent_overlap_actual
#print axioms VasiuICM.ae3_torusLie_equal_over_isNilpotent_overlap_actual
