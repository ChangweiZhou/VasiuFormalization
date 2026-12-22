import RequestProject.Conditional.ElementaryPLieRecoverable
import RequestProject.Verified.CommutingPolynomialProjectors
import RequestProject.Verified.FiniteOrthogonalIdempotents
import Mathlib.Data.Finset.NoncommProd

/-!
# Finite generating families in Vasiu's p-Lie-recoverable torus definition

This file formalizes the finite common-refinement step in Vasiu, Addenda and
Errata §AE.3.  The inputs are the genuine common generic character basis and
commuting integral generator Lie operators.  Generator projectors, joint
projectors, and the common integral decomposition are derived below rather
than stored in the data.
-/

namespace VasiuICM

open scoped BigOperators TensorProduct

universe uR uK uM uJ uX uW uB uT uD

variable {R : Type uR} [CommRing R] [IsLocalRing R]
variable {K : Type uK} [Field K] [Algebra R K]
variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- **Source data for the finite generating-family definition of
`p`-Lie-recoverability in AE.3.**  It records the actual full occurring
characters, all one-dimensional restrictions, the common generic character
basis, and commuting integral Lie operators.  It contains no projectors,
joint decomposition, annihilation relation, or torus equality. -/
structure PLieRecoverableTorusData (p : ℕ) (R : Type uR) (K : Type uK)
    (M : Type uM) [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] where
  Generator : Type uJ
  generatorFintype : Fintype Generator
  generatorDecidableEq : DecidableEq Generator
  Character : Type uX
  characterFintype : Fintype Character
  characterDecidableEq : DecidableEq Character
  WeightIndex : Generator → Type uW
  weightIndexFintype : ∀ j, Fintype (WeightIndex j)
  weightIndexDecidableEq : ∀ j, DecidableEq (WeightIndex j)
  restrictedIndex : Character → ∀ j, WeightIndex j
  restrictions_injective : Function.Injective (fun χ j => restrictedIndex χ j)
  restrictedWeight : ∀ j, WeightIndex j → ℤ
  restrictedWeight_injective : ∀ j, Function.Injective (restrictedWeight j)
  restrictedWeight_nondivisible : ∀ j a b, a ≠ b →
    ¬ (p : ℤ) ∣ restrictedWeight j a - restrictedWeight j b
  H : Generator → Module.End R M
  H_commute : Pairwise fun j k => Commute (H j) (H k)
  basisIndex : Type uB
  basisIndexFintype : Fintype basisIndex
  genericBasis : Module.Basis basisIndex K (K ⊗[R] M)
  basisCharacter : basisIndex → Character
  character_occurs : Function.Surjective basisCharacter
  generic_action : ∀ j b,
    LinearMap.baseChange K (H j) (genericBasis b) =
      (restrictedWeight j (restrictedIndex (basisCharacter b) j) : K) • genericBasis b

namespace PLieRecoverableTorusData

attribute [instance] generatorFintype generatorDecidableEq characterFintype
  characterDecidableEq basisIndexFintype weightIndexFintype weightIndexDecidableEq

/-- **Actually occurring restricted weights for one generator in AE.3.** -/
def LocalWeightIndex (D : PLieRecoverableTorusData p R K M) (j : D.Generator) :=
  Set.range (fun χ : D.Character => D.restrictedIndex χ j)

noncomputable instance (D : PLieRecoverableTorusData p R K M) (j : D.Generator) :
    Fintype (D.LocalWeightIndex j) := Fintype.ofFinite _

noncomputable instance (D : PLieRecoverableTorusData p R K M) (j : D.Generator) :
    DecidableEq (D.LocalWeightIndex j) := Classical.decEq _

/-- **Restriction of a full occurring AE.3 character to its actually occurring
index for generator `j`.** -/
def localIndex (D : PLieRecoverableTorusData p R K M) (j : D.Generator)
    (χ : D.Character) : D.LocalWeightIndex j :=
  ⟨D.restrictedIndex χ j, ⟨χ, rfl⟩⟩

/-- **Each generator of a finite `p`-Lie-recoverable family gives the actual
elementary datum of AE.3.**  The elementary index is the finite image of full
character restriction, so its occurrence condition is derived. -/
noncomputable def generatorElementaryData (D : PLieRecoverableTorusData p R K M)
    (j : D.Generator) : ElementaryPLieRecoverableData p R K M (D.LocalWeightIndex j) where
  weight a := D.restrictedWeight j a.1
  weight_injective := fun a b h => Subtype.ext (D.restrictedWeight_injective j h)
  weight_nondivisible := fun a b h => D.restrictedWeight_nondivisible j a.1 b.1
    (fun hab => h (Subtype.ext hab))
  H := D.H j
  basisIndex := D.basisIndex
  basisIndexFintype := D.basisIndexFintype
  genericBasis := D.genericBasis
  basisWeight b := D.localIndex j (D.basisCharacter b)
  weight_occurs := by
    rintro ⟨a, χ, rfl⟩
    obtain ⟨b, rfl⟩ := D.character_occurs χ
    exact ⟨b, rfl⟩
  generic_action := D.generic_action j

/-- **Generatorwise unit separation in the finite-family argument of AE.3.** -/
theorem generator_pairwiseUnit (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p] (j : D.Generator) :
    ∀ a b, a ≠ b → IsUnit ((D.generatorElementaryData j).integralWeight a -
      (D.generatorElementaryData j).integralWeight b) :=
  by
    simpa [ElementaryPLieRecoverableData.integralWeight,
      torusCharacterDifferential] using
      (D.generatorElementaryData j).elementary_pairwiseUnit

/-- **Generatorwise integral annihilation in the finite-family argument of
AE.3, obtained from the elementary theorem rather than assumed.** -/
theorem generator_splitSpectrum_annihilates (D : PLieRecoverableTorusData p R K M)
    (hM : Function.Injective (TensorProduct.mk R K M 1)) (j : D.Generator) :
    polynomialAtEnd (D.H j)
      (splitSpectrumPolynomial (D.generatorElementaryData j).integralWeight) = 0 :=
  (D.generatorElementaryData j).elementary_splitSpectrum_annihilates hM

/-- **Generatorwise integral decomposition in the finite-family argument of
AE.3, obtained from the elementary theorem.** -/
noncomputable def generator_decomposition (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1)) (j : D.Generator) :=
  (D.generatorElementaryData j).elementaryPLieRecoverable_decomposition hM

/-- **The elementary projector belonging to generator `j` and a full
character's restricted weight in the finite-family argument of AE.3.** -/
noncomputable def generatorProjector (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p] (j : D.Generator) (χ : D.Character) :
    Module.End R M :=
  (D.generatorElementaryData j).elementaryPLieRecoverable_projector (D.localIndex j χ)

/-- **Generator projectors commute because they are polynomials in commuting
integral Lie operators, as required in the common-refinement step of AE.3.** -/
theorem generatorProjector_commute (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p] {j k : D.Generator} (χ ψ : D.Character) :
    Commute (D.generatorProjector j χ) (D.generatorProjector k ψ) := by
  unfold generatorProjector ElementaryPLieRecoverableData.elementaryPLieRecoverable_projector
  rcases eq_or_ne j k with rfl | hjk
  · rw [Commute, polynomialAtEnd]
    show polynomialAtEndHom (D.H j) _ * polynomialAtEndHom (D.H j) _ =
           polynomialAtEndHom (D.H j) _ * polynomialAtEndHom (D.H j) _
    rw [← RingHom.map_mul, ← RingHom.map_mul, mul_comm]
  · exact polynomialAtEnd_commute_of_commute (D.H j) (D.H k) _ _ (D.H_commute hjk)

/-- **Joint projector for a full occurring torus character in AE.3.**  This is
the finite product of its commuting generatorwise elementary projectors. -/
noncomputable def jointProjector (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p] (χ : D.Character) : Module.End R M :=
  Finset.univ.noncommProd (fun j => D.generatorProjector j χ) (by
    intro j _ k _ hjk
    exact D.generatorProjector_commute (j := j) (k := k) χ χ)

/-- **Idempotence of the full-character joint projectors in AE.3.** -/
theorem jointProjector_sq (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1)) (χ : D.Character) :
    D.jointProjector χ ^ 2 = D.jointProjector χ := by
  unfold jointProjector
  -- Each generator projector is idempotent
  have h_idem : ∀ j : D.Generator, D.generatorProjector j χ * D.generatorProjector j χ = D.generatorProjector j χ := by
    intro j
    unfold generatorProjector
    have h_ann := (D.generatorElementaryData j).elementary_splitSpectrum_annihilates hM
    exact separatedSpectrum_projector_sq _ _ _ h_ann _
  -- All generator projectors commute (for any characters)
  have h_comm : ∀ j k : D.Generator,
      Commute (D.generatorProjector j χ) (D.generatorProjector k χ) :=
    fun j k => generatorProjector_commute D χ χ
  -- Convert to: prove (noncommProd)^2 = noncommProd for commuting idempotents
  let P : D.Generator → Module.End R M := fun j => D.generatorProjector j χ
  -- Prove idempotence by induction on the finset
  -- First, prove for any finset s, then instantiate with univ
  have h_sq : ∀ (s : Finset D.Generator),
      s.noncommProd P (by
        intro j _ k _ hjk
        exact h_comm j k) ^ 2 = s.noncommProd P (by
        intro j _ k _ hjk
        exact h_comm j k) := by
    intro s
    -- Induction on s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      -- The noncommProd over insert a s equals P a * noncommProd over s
      -- since a ∉ s and all elements commute
      have h_eq : (insert a s).noncommProd P (by
        intro j _ k _ hjk
        exact h_comm j k) = P a * s.noncommProd P (by
        intro j _ k _ hjk
        exact h_comm j k) := by
        simp [Finset.noncommProd, Multiset.ndinsert_of_notMem (by simpa using! ha)]
      rw [h_eq]
      -- Now prove (P a * s.noncommProd P)^2 = P a * s.noncommProd P
      -- First prove that P a commutes with s.noncommProd P
      -- We prove this by induction on s
      have h_comm_all : ∀ (t : Finset D.Generator),
          (∀ j ∈ t, ∀ k ∈ t, j ≠ k → Commute (P j) (P k)) →
          Commute (P a) (t.noncommProd P (by
            intro j _ k _ hjk
            exact h_comm j k)) := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | insert b t hb ih =>
          -- We need Commute (P a) ((insert b t).noncommProd P _)
          -- This equals P b * t.noncommProd P (when b ∉ t)
          -- We use that Commute is preserved under multiplication
          have h_comm_ab : Commute (P a) (P b) := h_comm a b
          have h_comm_at : Commute (P a) (t.noncommProd P (by
            intro j _ k _ hjk
            exact h_comm j k)) := ih (by
            intro j hj k hk hjk
            exact ht j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)
          -- (insert b t).noncommProd P = P b * t.noncommProd P when b ∉ t
          have h_insert_eq : (insert b t).noncommProd P (by
            intro j _ k _ hjk
            exact h_comm j k) = P b * t.noncommProd P (by
            intro j _ k _ hjk
            exact h_comm j k) := by
            simp [Finset.noncommProd, hb]
          rw [h_insert_eq]
          exact h_comm_ab.mul_right h_comm_at
      have h_comm_a_prod := h_comm_all s (by
        intro j _ k _ hjk
        exact h_comm j k)
      rw [sq]
      -- Goal: P a * s.noncommProd P * (P a * s.noncommProd P) = P a * s.noncommProd P
      -- We have h_comm_a_prod : P a * s.noncommProd P = s.noncommProd P * P a
      have h2 := h_comm_a_prod
      -- Goal: (P a * s.noncommProd P) * (P a * s.noncommProd P) = P a * s.noncommProd P
      rw [mul_assoc (P a) (s.noncommProd P _) (P a * s.noncommProd P _)]
      -- Goal: P a * (s.noncommProd P * (P a * s.noncommProd P)) = P a * s.noncommProd P
      rw [← mul_assoc (s.noncommProd P _) (P a) (s.noncommProd P _)]
      -- Goal: P a * ((s.noncommProd P * P a) * s.noncommProd P) = P a * s.noncommProd P
      -- Define Q for the noncommProd over s
      let Q := s.noncommProd P (by
        intro j _ k _ hjk
        exact h_comm j k)
      rw [← h2]
      -- Goal: P a * ((P a * Q) * Q) = P a * Q
      -- Use mul_assoc to convert (x * y) * z to x * (y * z)
      have assoc1 : (P a * Q) * Q = P a * (Q * Q) := mul_assoc (P a) Q Q
      rw [assoc1]
      -- Goal: P a * (P a * (Q * Q)) = P a * Q
      rw [← mul_assoc (P a) (P a) (Q * Q)]
      -- Goal: P a * P a * (Q * Q) = P a * Q
      rw [h_idem a]
      -- Goal: P a * (Q * Q) = P a * Q
      rw [sq] at ih
      rw [ih]
  exact h_sq Finset.univ

/-- **Orthogonality of distinct full-character joint projectors in AE.3.**
The separating generator is derived from injectivity of the full restriction
tuple. -/
theorem jointProjector_mul_jointProjector (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1)) {χ ψ : D.Character}
    (hχψ : χ ≠ ψ) : D.jointProjector χ * D.jointProjector ψ = 0 := by
  -- Since χ ≠ ψ and restrictions are injective, there exists j where localIndex differs
  obtain ⟨j, hj⟩ : ∃ j : D.Generator, D.localIndex j χ ≠ D.localIndex j ψ := by
    by_contra h
    push_neg at h
    apply hχψ
    apply D.restrictions_injective
    ext j
    exact congrArg Subtype.val (h j)
  -- The elementary projectors for different localIndex values are orthogonal
  have hproj_ortho : D.generatorProjector j χ * D.generatorProjector j ψ = 0 := by
    unfold generatorProjector
    apply separatedSpectrum_projector_mul_projector _ _
      (fun i k hik => (D.generatorElementaryData j).elementary_integralWeight_pairwiseUnit i k hik)
      (D.generator_splitSpectrum_annihilates hM j) hj
  -- Since all generator projectors commute, we can rearrange the product
  -- The product over all generators of (proj j χ * proj j ψ) is zero because one term is zero
  have hcomm_all : ∀ j₁ j₂ : D.Generator,
      Commute (D.generatorProjector j₁ χ) (D.generatorProjector j₂ ψ) := by
    intro j₁ j₂
    exact D.generatorProjector_commute (j := j₁) (k := j₂) χ ψ
  -- Helper: if e commutes with all elements of a multiset, it commutes with their noncommProd
  have hcomm_multiset : ∀ (e : Module.End R M) (m : Multiset (Module.End R M))
      (hm : {x | x ∈ m}.Pairwise Commute),
      (∀ x ∈ m, Commute e x) → Commute e (m.noncommProd hm) := by
    intro e m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons hd tl ih =>
      intro hm hmem
      simp only [Multiset.noncommProd_cons]
      apply Commute.mul_right
      · exact hmem hd (Multiset.mem_cons_self hd tl)
      · exact ih _ fun x hx => hmem x (Multiset.mem_cons_of_mem hx)
  -- Use noncommProd_mul_noncommProd of Finset
  rw [jointProjector, jointProjector]
  -- Prove via induction on the finset
  have key : ∀ s : Finset D.Generator,
    s.noncommProd (fun j => D.generatorProjector j χ)
      (by intro j₁ _ j₂ _ _; exact D.generatorProjector_commute (j := j₁) (k := j₂) χ χ) *
    s.noncommProd (fun j => D.generatorProjector j ψ)
      (by intro j₁ _ j₂ _ _; exact D.generatorProjector_commute (j := j₁) (k := j₂) ψ ψ) =
    s.noncommProd (fun j => D.generatorProjector j χ * D.generatorProjector j ψ)
      (by
        intro j₁ _ j₂ _ hij
        unfold Function.onFun
        have h1 : Commute (D.generatorProjector j₁ χ) (D.generatorProjector j₂ χ * D.generatorProjector j₂ ψ) :=
          (D.generatorProjector_commute (j := j₁) (k := j₂) χ χ).mul_right (hcomm_all j₁ j₂)
        have h2 : Commute (D.generatorProjector j₁ ψ) (D.generatorProjector j₂ χ * D.generatorProjector j₂ ψ) :=
          (hcomm_all j₂ j₁).symm.mul_right (D.generatorProjector_commute (j := j₁) (k := j₂) ψ ψ)
        exact h1.mul_left h2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      simp only [Finset.noncommProd]
      have h_insert_val : (insert a s).val = Multiset.cons a s.val := by
        rw [Finset.insert_val]
        simp [has]
      simp_rw [h_insert_val, Multiset.map_cons, Multiset.noncommProd_cons]
      simp_rw [Finset.noncommProd] at ih
      have hms_χ : {x | x ∈ Multiset.map (fun x => D.generatorProjector x χ) s.val}.Pairwise Commute := by
        intro x hx y hy hxy
        simp at hx hy
        obtain ⟨j₁, hj₁, rfl⟩ := hx
        obtain ⟨j₂, hj₂, rfl⟩ := hy
        exact D.generatorProjector_commute (j := j₁) (k := j₂) χ χ
      have hcomm_a_sχ : Commute (D.generatorProjector a ψ)
          ((Multiset.map (fun x => D.generatorProjector x χ) s.val).noncommProd hms_χ) := by
        apply hcomm_multiset (D.generatorProjector a ψ) _ hms_χ
        intro x hx
        simp at hx
        obtain ⟨j, hj, rfl⟩ := hx
        exact (hcomm_all j a).symm
      have hms_ψ : {x | x ∈ Multiset.map (fun x => D.generatorProjector x ψ) s.val}.Pairwise Commute := by
        intro x hx y hy hxy
        simp only [Set.mem_setOf_eq] at hx hy
        rw [Multiset.mem_map] at hx hy
        obtain ⟨j₁, hj₁, rfl⟩ := hx
        obtain ⟨j₂, hj₂, rfl⟩ := hy
        exact D.generatorProjector_commute (j := j₁) (k := j₂) ψ ψ
      have hms_χψ : {x | x ∈ Multiset.map (fun x => D.generatorProjector x χ * D.generatorProjector x ψ) s.val}.Pairwise Commute := by
        intro x hx y hy hxy
        simp only [Set.mem_setOf_eq] at hx hy
        rw [Multiset.mem_map] at hx hy
        obtain ⟨j₁, hj₁, rfl⟩ := hx
        obtain ⟨j₂, hj₂, rfl⟩ := hy
        exact ((D.generatorProjector_commute (j := j₁) (k := j₂) χ χ).mul_right (hcomm_all j₁ j₂)).mul_left
          ((hcomm_all j₂ j₁).symm.mul_right (D.generatorProjector_commute (j := j₁) (k := j₂) ψ ψ))
      have key_step : D.generatorProjector a χ * (Multiset.map (fun x => D.generatorProjector x χ) s.val).noncommProd hms_χ *
          (D.generatorProjector a ψ * (Multiset.map (fun x => D.generatorProjector x ψ) s.val).noncommProd hms_ψ) =
        D.generatorProjector a χ * D.generatorProjector a ψ *
          (Multiset.map (fun x => D.generatorProjector x χ * D.generatorProjector x ψ) s.val).noncommProd hms_χψ := by
        have h1 : (Multiset.map (fun x => D.generatorProjector x χ) s.val).noncommProd hms_χ *
            (Multiset.map (fun x => D.generatorProjector x ψ) s.val).noncommProd hms_ψ =
          (Multiset.map (fun x => D.generatorProjector x χ * D.generatorProjector x ψ) s.val).noncommProd hms_χψ := ih
        calc D.generatorProjector a χ * (Multiset.map (fun x => D.generatorProjector x χ) s.val).noncommProd hms_χ *
              (D.generatorProjector a ψ * (Multiset.map (fun x => D.generatorProjector x ψ) s.val).noncommProd hms_ψ)
          = D.generatorProjector a χ * ((Multiset.map (fun x => D.generatorProjector x χ) s.val).noncommProd hms_χ *
              (D.generatorProjector a ψ * (Multiset.map (fun x => D.generatorProjector x ψ) s.val).noncommProd hms_ψ)) := by rw [mul_assoc]
          _ = D.generatorProjector a χ * ((D.generatorProjector a ψ *
              (Multiset.map (fun x => D.generatorProjector x χ) s.val).noncommProd hms_χ) *
              (Multiset.map (fun x => D.generatorProjector x ψ) s.val).noncommProd hms_ψ) := by
            have h2 : (Multiset.map (fun x => D.generatorProjector x χ) s.val).noncommProd hms_χ * D.generatorProjector a ψ =
                D.generatorProjector a ψ * (Multiset.map (fun x => D.generatorProjector x χ) s.val).noncommProd hms_χ :=
              hcomm_a_sχ.symm
            have : (Multiset.map (fun x => D.generatorProjector x χ) s.val).noncommProd hms_χ *
                (D.generatorProjector a ψ * (Multiset.map (fun x => D.generatorProjector x ψ) s.val).noncommProd hms_ψ) =
              (D.generatorProjector a ψ * (Multiset.map (fun x => D.generatorProjector x χ) s.val).noncommProd hms_χ) *
                (Multiset.map (fun x => D.generatorProjector x ψ) s.val).noncommProd hms_ψ := by
              rw [← mul_assoc, h2, mul_assoc]
            rw [this]
          _ = D.generatorProjector a χ * (D.generatorProjector a ψ *
              ((Multiset.map (fun x => D.generatorProjector x χ) s.val).noncommProd hms_χ *
              (Multiset.map (fun x => D.generatorProjector x ψ) s.val).noncommProd hms_ψ)) := by rw [mul_assoc]
          _ = D.generatorProjector a χ * (D.generatorProjector a ψ *
              (Multiset.map (fun x => D.generatorProjector x χ * D.generatorProjector x ψ) s.val).noncommProd hms_χψ) := by rw [h1]
          _ = D.generatorProjector a χ * D.generatorProjector a ψ *
              (Multiset.map (fun x => D.generatorProjector x χ * D.generatorProjector x ψ) s.val).noncommProd hms_χψ := by rw [mul_assoc]
      exact key_step
  rw [key]
  -- Now we need to show: Finset.univ.noncommProd (fun j => proj_χ(j) * proj_ψ(j)) = 0
  -- Since one term (at j) is 0, the whole product is 0
  -- Use that noncommProd containing 0 is 0 when 0 is one of the factors
  have hcomm_prod : ∀ j₁ j₂ : D.Generator,
      Function.onFun Commute (fun j => D.generatorProjector j χ * D.generatorProjector j ψ) j₁ j₂ := by
    intro j₁ j₂
    -- Need: Commute (proj j₁ χ * proj j₁ ψ) (proj j₂ χ * proj j₂ ψ)
    have h1 : Commute (D.generatorProjector j₁ χ) (D.generatorProjector j₂ χ * D.generatorProjector j₂ ψ) :=
      (D.generatorProjector_commute (j := j₁) (k := j₂) χ χ).mul_right (hcomm_all j₁ j₂)
    have h2 : Commute (D.generatorProjector j₁ ψ) (D.generatorProjector j₂ χ * D.generatorProjector j₂ ψ) :=
      (hcomm_all j₂ j₁).symm.mul_right (D.generatorProjector_commute (j := j₁) (k := j₂) ψ ψ)
    exact h1.mul_left h2
  let P : Finset D.Generator → Prop := fun s => j ∈ s →
    s.noncommProd (fun j => D.generatorProjector j χ * D.generatorProjector j ψ)
      (by intro j₁ _ j₂ _ hij; exact hcomm_prod j₁ j₂) = 0
  have hempty : P ∅ := by intro h; contradiction
  have hinsert : ∀ (a : D.Generator) (s : Finset D.Generator), a ∉ s → P s → P (insert a s) := by
    intro a s has ih hj_in_s
    simp only [Finset.mem_insert] at hj_in_s
    by_cases hj : j = a
    · subst hj
      have h_insert_val : (insert j s).val = Multiset.cons j s.val := by
        rw [Finset.insert_val]
        simp [has]
      simp only [Finset.noncommProd, h_insert_val, Multiset.map_cons, Multiset.noncommProd_cons]
      simp [hproj_ortho]
    · rcases hj_in_s with rfl | hj_in_s'
      · contradiction
      · have hs : s.noncommProd (fun j => D.generatorProjector j χ * D.generatorProjector j ψ)
            (by intro j₁ _ j₂ _ hij; exact hcomm_prod j₁ j₂) = 0 := ih hj_in_s'
        have h_insert_val : (insert a s).val = Multiset.cons a s.val := by
          rw [Finset.insert_val]
          simp [has]
        simp only [Finset.noncommProd, h_insert_val, Multiset.map_cons, Multiset.noncommProd_cons]
        have heq : (Multiset.map (fun x => D.generatorProjector x χ * D.generatorProjector x ψ) s.val).noncommProd
            (by intro x hx y hy hxy; simp only [Multiset.mem_map] at hx hy; obtain ⟨j₁, hj₁, rfl⟩ := hx; obtain ⟨j₂, hj₂, rfl⟩ := hy; exact hcomm_prod j₁ j₂) =
          s.noncommProd (fun j => D.generatorProjector j χ * D.generatorProjector j ψ)
            (by intro j₁ _ j₂ _ hij; exact hcomm_prod j₁ j₂) := rfl
        rw [heq, hs]
        simp
  have h : ∀ (s : Finset D.Generator), P s := fun s => Finset.induction_on s hempty hinsert
  exact h Finset.univ (Finset.mem_univ j)

/-- **Partition of unity by the occurring full-character joint projectors in
AE.3.**  It is checked on the common generic basis and descended through the
injective scalar-extension map; no nonexistent tuple of restricted weights is
introduced. -/
theorem jointProjector_sum_eq_one (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1)) :
    ∑ χ, D.jointProjector χ = 1 := by
  -- Action of jointProjector on generic basis
  have h_joint_action : ∀ (χ : D.Character) (b : D.basisIndex),
      LinearMap.baseChange K (D.jointProjector χ) (D.genericBasis b) =
      if χ = D.basisCharacter b then D.genericBasis b else 0 := by
    intro χ b
    unfold jointProjector
    -- Action of baseChange on each generator projector
    have h_gen_action : ∀ j : D.Generator,
        LinearMap.baseChange K (D.generatorProjector j χ) (D.genericBasis b) =
        if D.restrictedIndex χ j = D.restrictedIndex (D.basisCharacter b) j then D.genericBasis b else 0 := by
      intro j
      unfold generatorProjector
      have := ElementaryPLieRecoverableData.elementary_projector_generic_action
        (D.generatorElementaryData j) (D.localIndex j χ) b
      convert this using 2
      all_goals first | rfl | simp only [localIndex, generatorElementaryData, Subtype.ext_iff]
    -- Now show how the product acts
    -- baseChange K is a ring homomorphism, so baseChange K (f * g) = baseChange K f * baseChange K g
    -- The noncommProd of baseChange versions acts as composition
    have h_comm_base : ∀ j k : D.Generator,
        LinearMap.baseChange K (D.generatorProjector j χ) * LinearMap.baseChange K (D.generatorProjector k χ) =
        LinearMap.baseChange K (D.generatorProjector k χ) * LinearMap.baseChange K (D.generatorProjector j χ) := by
      intro j k
      rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul]
      congr 1
      exact (D.generatorProjector_commute χ χ).eq
    -- Use case split: if χ = basisCharacter b, all projectors act as id; otherwise some acts as 0
    -- Key lemma: for commuting endomorphisms, noncommProd v = v if all fix v
    -- Prove by induction on the finset
    -- Helper to build Pairwise proof for any finset
    have h_pairwise : ∀ s : Finset D.Generator,
        ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Commute (D.generatorProjector j χ) (D.generatorProjector k χ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro j hj
        exact False.elim (Finset.notMem_empty j hj)
      | insert a s ha ih =>
        intro j hj k hk hjk
        rw [Finset.mem_insert] at hj hk
        rcases hj with rfl | hj <;> rcases hk with rfl | hk
        · exact (hjk rfl).elim
        · exact D.generatorProjector_commute χ χ
        · exact D.generatorProjector_commute χ χ
        · exact ih j hj k hk hjk
    -- Key lemma: for commuting endomorphisms, noncommProd v = v if all fix v
    have h_prod_id : ∀ s : Finset D.Generator,
        ∀ v : K ⊗[R] M, (∀ j ∈ s, (LinearMap.baseChange K (D.generatorProjector j χ)) v = v) →
        (LinearMap.baseChange K (Finset.noncommProd s (fun j => D.generatorProjector j χ)
          (by
            intro j hj k hk hjk
            exact (h_pairwise s j hj k hk hjk).eq))) v = v := by
      intro s v hv
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hc : ∀ a' ∈ insert a s, ∀ b' ∈ insert a s, a' ≠ b' →
            (fun j => D.generatorProjector j χ) a' * (fun j => D.generatorProjector j χ) b' =
            (fun j => D.generatorProjector j χ) b' * (fun j => D.generatorProjector j χ) a' := by
          intro a' ha' b' hb' hab'
          exact (h_pairwise (insert a s) a' ha' b' hb' hab').eq
        rw [Finset.noncommProd_insert_of_notMem s a (fun j => D.generatorProjector j χ) hc ha]
        have ha_fix : (LinearMap.baseChange K (D.generatorProjector a χ)) v = v :=
          hv a (Finset.mem_insert_self a s)
        have hs_fix := ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))
        rw [LinearMap.baseChange_mul]
        -- Goal: (LinearMap.baseChange K (D.generatorProjector a χ) * LinearMap.baseChange K (s.noncommProd ...)) v = v
        -- This is: LinearMap.baseChange K (D.generatorProjector a χ) (LinearMap.baseChange K (s.noncommProd ...) v)
        simp [hs_fix, ha_fix]
    -- Helper: if j₀ commutes with all elements of s, then it commutes with s.noncommProd
    have h_comm_prod : ∀ (s : Finset D.Generator) (j₀ : D.Generator),
        (∀ j ∈ s, Commute (D.generatorProjector j₀ χ) (D.generatorProjector j χ)) →
        Commute (D.generatorProjector j₀ χ) (s.noncommProd (fun j => D.generatorProjector j χ) 
          (fun x hx y hy hxy => (h_pairwise s x hx y hy hxy).eq)) := by
      intro s j₀ hj₀s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j t hj ih =>
        have hjcomm : Commute (D.generatorProjector j₀ χ) (D.generatorProjector j χ) := 
          hj₀s j (Finset.mem_insert_self j t)
        have htcomm : ∀ k ∈ t, Commute (D.generatorProjector j₀ χ) (D.generatorProjector k χ) := 
          fun k hkt => hj₀s k (Finset.mem_insert_of_mem hkt)
        rw [Finset.noncommProd_insert_of_notMem t j _ _ hj]
        exact Commute.mul_right hjcomm (ih htcomm)
    -- Key lemma: for commuting endomorphisms, noncommProd v = 0 if one sends v to 0
    have h_prod_zero' : ∀ (s : Finset D.Generator) (v : K ⊗[R] M) (j₀ : D.Generator),
        j₀ ∈ s → (LinearMap.baseChange K (D.generatorProjector j₀ χ)) v = 0 →
        (LinearMap.baseChange K (Finset.noncommProd s (fun j => D.generatorProjector j χ)
          (by
            intro j hj k hk hjk
            exact (h_pairwise s j hj k hk hjk).eq))) v = 0 := by
      intro s v j₀ hj₀ hvz
      induction s using Finset.induction_on generalizing v j₀ with
      | empty => simp at hj₀
      | insert a s ha ih =>
        have hcomm : ∀ a' ∈ insert a s, ∀ b' ∈ insert a s, a' ≠ b' → 
            (fun j => D.generatorProjector j χ) a' * (fun j => D.generatorProjector j χ) b' =
            (fun j => D.generatorProjector j χ) b' * (fun j => D.generatorProjector j χ) a' := by
          intro a' ha' b' hb' hab'
          exact (h_pairwise (insert a s) a' ha' b' hb' hab').eq
        -- Also need: a commutes with all elements of s
        have hcomm_a_s : ∀ j ∈ s, Commute (D.generatorProjector a χ) (D.generatorProjector j χ) := by
          intro j hj
          have haj : a ≠ j := fun h => ha (h ▸ hj)
          exact h_pairwise (insert a s) a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) haj
        rw [Finset.noncommProd_insert_of_notMem s a (fun j => D.generatorProjector j χ) hcomm ha]
        rw [LinearMap.baseChange_mul]
        have hj₀' := hj₀
        rw [Finset.mem_insert] at hj₀'
        rcases hj₀' with rfl | hj₀'
        · -- j₀ = a case: since j₀ commutes with all of s, we can commute the product
          have hcomm_s := h_comm_prod s j₀ hcomm_a_s
          -- baseChange is a ring hom, so we just need to show the endomorphisms commute
          rw [← LinearMap.baseChange_mul]
          rw [hcomm_s.eq, LinearMap.baseChange_mul]
          simp [hvz]
        · simp [ih v j₀ hj₀' hvz]
    by_cases hχ : χ = D.basisCharacter b
    · -- Case χ = basisCharacter b: each projector acts as identity
      subst hχ
      simp
      -- All generatorProjectors fix genericBasis b
      have h_all_fix : ∀ j : D.Generator,
          (LinearMap.baseChange K (D.generatorProjector j (D.basisCharacter b))) (D.genericBasis b) = D.genericBasis b := by
        intro j
        rw [h_gen_action]
        simp
      -- Use h_prod_id
      exact h_prod_id Finset.univ (D.genericBasis b) (fun j _ => h_all_fix j)
    · -- Case χ ≠ basisCharacter b: by injectivity, some generator differs
      -- Use injectivity of restrictedIndex to find a differing generator
      have h_exists : ∃ j : D.Generator, D.restrictedIndex χ j ≠ D.restrictedIndex (D.basisCharacter b) j := by
        by_contra h
        push_neg at h
        apply hχ
        exact D.restrictions_injective (funext h)
      obtain ⟨j₀, hj₀⟩ := h_exists
      -- generatorProjector j₀ χ sends genericBasis b to 0
      have h_j₀_zero : (LinearMap.baseChange K (D.generatorProjector j₀ χ)) (D.genericBasis b) = 0 := by
        rw [h_gen_action]
        simp [hj₀]
      -- Use h_prod_zero'
      rw [if_neg hχ]
      exact h_prod_zero' Finset.univ (D.genericBasis b) j₀ (Finset.mem_univ j₀) h_j₀_zero
  -- Now use h_joint_action to show the sum equals 1
  -- The sum of jointProjectors acts as identity on each basis element
  have h_sum_eq_id : LinearMap.baseChange K (∑ χ, D.jointProjector χ) =
      LinearMap.id := by
    apply D.genericBasis.ext
    intro b
    -- Show that baseChange K preserves sums by induction
    have h_baseChange_finsum : ∀ (s : Finset D.Character) (f : D.Character → Module.End R M),
        LinearMap.baseChange K (∑ χ ∈ s, f χ) = ∑ χ ∈ s, LinearMap.baseChange K (f χ) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, LinearMap.baseChange_add, ih]
        rw [Finset.sum_insert ha]
    rw [h_baseChange_finsum Finset.univ (fun χ => D.jointProjector χ)]
    rw [LinearMap.sum_apply]
    simp_rw [h_joint_action]
    rw [Finset.sum_ite_eq']
    simp
  -- Descend from generic fiber to integral module using injectivity
  ext m
  have heq : (∑ χ : D.Character, D.jointProjector χ) = (1 : Module.End R M) := by
    apply LinearMap.ext
    intro m
    apply hM
    calc (1 : K) ⊗ₜ[R] (∑ χ : D.Character, D.jointProjector χ) m
        = (LinearMap.baseChange K (∑ χ : D.Character, D.jointProjector χ)) ((1 : K) ⊗ₜ[R] m) := by
          simp [LinearMap.baseChange_tmul]
      _ = (LinearMap.id) ((1 : K) ⊗ₜ[R] m) := by rw [h_sum_eq_id]
      _ = (1 : K) ⊗ₜ[R] m := by simp
      _ = (1 : K) ⊗ₜ[R] (1 : Module.End R M) m := by simp
  rw [heq]

/-- **Joint integral character submodule in the common refinement of AE.3.** -/
noncomputable def jointSpectralSubmodule (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p] (χ : D.Character) : Submodule R M :=
  LinearMap.range (D.jointProjector χ)

/-- **Every generator Lie operator acts by the restricted differential on
each joint full-character summand in the common refinement of AE.3.** -/
theorem generator_acts_on_jointSpectralSubmodule
    (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1))
    (j : D.Generator) (χ : D.Character) (x : D.jointSpectralSubmodule χ) :
    D.H j x = (D.generatorElementaryData j).integralWeight (D.localIndex j χ) • (x : M) := by
  -- x is in the range of jointProjector χ
  simp only [jointSpectralSubmodule] at x
  obtain ⟨val, hx⟩ := x
  rw [LinearMap.mem_range] at hx
  obtain ⟨m, rfl⟩ := hx
  -- jointProjector includes generatorProjector j χ as a factor
  -- Write jointProjector = generatorProjector j χ * (product of others)
  have key : ∀ m : M, (D.jointProjector χ) m ∈ LinearMap.range (D.generatorProjector j χ) := by
    intro m
    rw [jointProjector]
    -- Since all generatorProjectors commute, we can factor out generatorProjector j χ
    -- Use induction: for any finset containing j, the noncommProd applied to m is in range
    suffices h : ∀ (s : Finset D.Generator), j ∈ s →
        ∀ m : M, s.noncommProd (fun k => D.generatorProjector k χ)
          (by intro k _ l _ _; exact generatorProjector_commute D χ χ) m ∈ LinearMap.range (D.generatorProjector j χ) by
      exact h Finset.univ (Finset.mem_univ j) m
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro hj
      exact False.elim (by simp at hj)
    | insert a s ha ih =>
      intro hj m
      -- Case split: j = a or j ∈ s
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · -- Case j = a: need to show result is in range of generatorProjector j χ
        rw [LinearMap.mem_range]
        -- The noncommProd over insert j s equals generatorProjector j χ * (noncommProd over s)
        have h_eq : (insert j s).noncommProd (fun k => D.generatorProjector k χ)
            (by intro k _ l _ _; exact generatorProjector_commute D χ χ) =
          D.generatorProjector j χ * s.noncommProd (fun k => D.generatorProjector k χ)
            (by intro k _ l _ _; exact generatorProjector_commute D χ χ) := by
          simp [Finset.noncommProd, Multiset.ndinsert_of_notMem (by simpa using! ha)]
        rw [h_eq]
        exact ⟨_, rfl⟩
      · -- Case j ∈ s: use IH
        have h_s := ih hj' m
        -- (insert a s).noncommProd = generatorProjector a χ * s.noncommProd
        have h_eq : (insert a s).noncommProd (fun k => D.generatorProjector k χ)
            (by intro k _ l _ _; exact generatorProjector_commute D χ χ) =
          D.generatorProjector a χ * s.noncommProd (fun k => D.generatorProjector k χ)
            (by intro k _ l _ _; exact generatorProjector_commute D χ χ) := by
          simp [Finset.noncommProd, Multiset.ndinsert_of_notMem (by simpa using! ha)]
        rw [h_eq]
        -- Apply generatorProjector a χ to something in the range
        rw [LinearMap.mem_range] at h_s ⊢
        obtain ⟨y, hy⟩ := h_s
        use D.generatorProjector a χ y
        -- generatorProjector a χ commutes with generatorProjector j χ
        have h_comm' := generatorProjector_commute D (j := j) (k := a) χ χ
        -- (j χ) (a χ y) = (a χ) (j χ y) = (a χ) (s.noncommProd ... m) = (a χ * s.noncommProd ...) m
        calc (D.generatorProjector j χ) ((D.generatorProjector a χ) y)
            = ((D.generatorProjector j χ) * (D.generatorProjector a χ)) y := rfl
          _ = ((D.generatorProjector a χ) * (D.generatorProjector j χ)) y := by rw [h_comm'.eq]
          _ = (D.generatorProjector a χ) ((D.generatorProjector j χ) y) := rfl
          _ = (D.generatorProjector a χ) (s.noncommProd (fun k => D.generatorProjector k χ)
              (by intro k _ l _ _; exact generatorProjector_commute D χ χ) m) := by rw [hy]
          _ = (D.generatorProjector a χ * s.noncommProd (fun k => D.generatorProjector k χ)
              (by intro k _ l _ _; exact generatorProjector_commute D χ χ)) m := rfl
  -- Now use the elementary result
  have hx' := key m
  rw [LinearMap.mem_range] at hx'
  obtain ⟨y, hy⟩ := hx'
  -- generatorProjector = separatedSpectrumProjector by definition
  -- Construct element in spectralSubmodule
  let x : spectralSubmodule (D.generatorElementaryData j).H
      (D.generatorElementaryData j).integralWeight
      (D.generatorElementaryData j).elementary_integralWeight_pairwiseUnit
      (D.localIndex j χ) := ⟨(D.generatorProjector j χ) y, by
    simp only [spectralSubmodule]
    exact LinearMap.mem_range_self _ y⟩
  have h1 := ElementaryPLieRecoverableData.elementaryPLieRecoverable_acts_as_weight
    (D.generatorElementaryData j) hM (D.localIndex j χ) x
  -- (generatorElementaryData j).H = D.H j by definition
  -- ↑x = (generatorProjector j χ) y = jointProjector χ m by hy
  simp only at hy ⊢
  rw [← hy]
  exact h1

/-- **Common integral full-character decomposition for a finite
`p`-Lie-recoverable generating family in AE.3.** -/
noncomputable def pLieRecoverable_jointDecomposition
    (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1)) :
    ((χ : D.Character) → D.jointSpectralSubmodule χ) ≃ₗ[R] M :=
  finiteOrthogonalIdempotentDecomposition D.jointProjector
    (D.jointProjector_sq hM)
    (fun h => D.jointProjector_mul_jointProjector hM h)
    (D.jointProjector_sum_eq_one hM)

/-- **Recovery of a full occurring torus character from all its generator Lie
differentials in AE.3.**  Equality of each restricted integer weight is first
derived by elementary character recovery, then restriction-tuple injectivity
recovers the full character. -/
theorem pLieRecoverable_character_eq_of_all_differentials_eq
    (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p] {χ ψ : D.Character}
    (h : ∀ j, (D.generatorElementaryData j).integralWeight (D.localIndex j χ) =
      (D.generatorElementaryData j).integralWeight (D.localIndex j ψ)) : χ = ψ := by
  apply D.restrictions_injective
  funext j
  have hw := (D.generatorElementaryData j).elementary_character_eq_of_differential_eq (h j)
  have hi : D.localIndex j χ = D.localIndex j ψ :=
    (D.generatorElementaryData j).weight_injective hw
  exact congrArg Subtype.val hi

/-- **The actual recovered integral character decomposition in the common-refinement
step of AE.3.**  Its summands and equivalence are canonically constructed from
the joint spectral projectors; they are not additional input data. -/
structure RecoveredTorusCharacterDecomposition
    (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1)) where
  summand : D.Character → Submodule R M
  decomposition : ((χ : D.Character) → summand χ) ≃ₗ[R] M
  generatorWeight : D.Generator → D.Character → R
  generatorActs : ∀ j χ (x : summand χ),
    D.H j x = generatorWeight j χ • (x : M)

/-- **Canonical package of the recovered decomposition in AE.3.**  The
summand at `χ` is definitionally the actual `jointSpectralSubmodule χ`. -/
noncomputable def recoveredDecomposition
    (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1)) :
    RecoveredTorusCharacterDecomposition D hM where
  summand := D.jointSpectralSubmodule
  decomposition := D.pLieRecoverable_jointDecomposition hM
  generatorWeight j χ :=
    (D.generatorElementaryData j).integralWeight (D.localIndex j χ)
  generatorActs := D.generator_acts_on_jointSpectralSubmodule hM

/-- **Actual represented split-torus Lie-action interface at the final AE.3
boundary.**  Both the Lie operators and their full occurring characters depend
on the represented torus, and `generic_action` ties them together on the actual
common generic character basis. -/
structure RepresentedSplitTorusLieAction
    (RepresentedTorus : Type uT)
    (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1)) where
  lieAction : RepresentedTorus → D.Generator → Module.End R M
  actionCharacter : RepresentedTorus → D.Character → D.Character
  generic_action : ∀ T j b,
    LinearMap.baseChange K (lieAction T j) (D.genericBasis b) =
      algebraMap R K ((D.generatorElementaryData j).integralWeight
        (D.localIndex j (actionCharacter T (D.basisCharacter b)))) •
        D.genericBasis b
  faithful : RepresentedTorus → Prop
  equal_of_actionCharacter_eq : ∀ T₁ T₂,
    faithful T₁ → faithful T₂ →
    (∀ χ, actionCharacter T₁ χ = actionCharacter T₂ χ) → T₁ = T₂

/-- **Recovery of every actual represented action character from equality of
its represented Lie operators with the common AE.3 operators.** -/
theorem actionCharacter_eq_of_lieAction_eq_H
    (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1))
    {RepresentedTorus : Type uT}
    (I : RepresentedSplitTorusLieAction RepresentedTorus D hM)
    (T : RepresentedTorus)
    (hLie : ∀ j, I.lieAction T j = D.H j) :
    ∀ χ, I.actionCharacter T χ = χ := by
  intro χ
  obtain ⟨b, hb⟩ := D.character_occurs χ
  have heigen : ∀ j,
      algebraMap R K ((D.generatorElementaryData j).integralWeight
        (D.localIndex j (I.actionCharacter T (D.basisCharacter b)))) =
      algebraMap R K ((D.generatorElementaryData j).integralWeight
        (D.localIndex j (D.basisCharacter b))) := by
    intro j
    have h1 := I.generic_action T j b
    have h2 := D.generic_action j b
    rw [hLie j, h2] at h1
    apply smul_left_injective K (D.genericBasis.ne_zero b)
    simpa [ElementaryPLieRecoverableData.integralWeight,
      torusCharacterDifferential] using! h1.symm
  apply D.restrictions_injective
  funext j
  have hweight_eq :
      (D.generatorElementaryData j).integralWeight
          (D.localIndex j (I.actionCharacter T χ)) =
      (D.generatorElementaryData j).integralWeight (D.localIndex j χ) := by
    by_contra hne
    let w₁ := (D.generatorElementaryData j).integralWeight
      (D.localIndex j (I.actionCharacter T χ))
    let w₂ := (D.generatorElementaryData j).integralWeight (D.localIndex j χ)
    have hr₀ : algebraMap R K (w₁ - w₂) = 0 := by
      have he := heigen j
      rw [hb] at he
      rw [map_sub, he, sub_self]
    have hunit : IsUnit (w₁ - w₂) := by
      apply (D.generatorElementaryData j).elementary_integralWeight_pairwiseUnit
      intro heq
      apply hne
      simp only [ElementaryPLieRecoverableData.integralWeight]
      congr 1
      exact congrArg (D.generatorElementaryData j).weight heq
    exact (hunit.map (algebraMap R K)).ne_zero hr₀
  have hweight_eq' :=
    (D.generatorElementaryData j).elementary_character_eq_of_differential_eq hweight_eq
  have hlocal_eq := (D.generatorElementaryData j).weight_injective hweight_eq'
  exact congrArg Subtype.val hlocal_eq

/-- **Equality of actual represented action characters follows from equality
of their represented Lie operators on every generator.** -/
theorem recoveredActionCharacter_eq_of_lieAction_eq
    (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1))
    {RepresentedTorus : Type uT}
    (I : RepresentedSplitTorusLieAction RepresentedTorus D hM)
    (T₁ T₂ : RepresentedTorus)
    (hLie : ∀ j, I.lieAction T₁ j = I.lieAction T₂ j) :
    ∀ χ, I.actionCharacter T₁ χ = I.actionCharacter T₂ χ := by
  intro χ
  -- Use surjectivity of basisCharacter to get b with basisCharacter b = χ
  obtain ⟨b, hb⟩ := D.character_occurs χ
  -- Apply generic_action for both T₁ and T₂: generic_action : ∀ T j b, ...
  have h1 := fun j => I.generic_action T₁ j b
  have h2 := fun j => I.generic_action T₂ j b
  -- For each j, the action on genericBasis b is the same for T₁ and T₂
  have heigen : ∀ j, (algebraMap R K) ((D.generatorElementaryData j).integralWeight
      (D.localIndex j (I.actionCharacter T₁ (D.basisCharacter b)))) =
      (algebraMap R K) ((D.generatorElementaryData j).integralWeight
      (D.localIndex j (I.actionCharacter T₂ (D.basisCharacter b)))) := by
    intro j
    have eq1 := h1 j
    have eq2 := h2 j
    rw [hLie j] at eq1
    rw [eq1] at eq2
    -- eq2 : scalar₁ • genericBasis b = scalar₂ • genericBasis b
    -- Since genericBasis b is a basis vector, it's nonzero, so scalars are equal
    have hbne : D.genericBasis b ≠ 0 := D.genericBasis.ne_zero b
    exact smul_left_injective _ hbne eq2
  -- Now use heigen: the eigenvalues are equal for all j
  -- This means the restricted indices must be equal (by weight injectivity)
  -- And hence the characters must be equal (by restrictions_injective)

  -- For each j, show integralWeight (localIndex j χ') = integralWeight (localIndex j χ'')
  -- where χ' = I.actionCharacter T₁ χ and χ'' = I.actionCharacter T₂ χ
  apply D.restrictions_injective
  funext j
  -- Use elementary_character_eq_of_differential_eq
  have hweight_eq : (D.generatorElementaryData j).integralWeight (D.localIndex j (I.actionCharacter T₁ χ)) =
      (D.generatorElementaryData j).integralWeight (D.localIndex j (I.actionCharacter T₂ χ)) := by
    -- We have heigen j: (algebraMap R K) (weight₁) = (algebraMap R K) (weight₂)
    -- If weights differ, their difference is a unit, so maps to nonzero. Contradiction.
    by_contra hne
    let w₁ := (D.generatorElementaryData j).integralWeight (D.localIndex j (I.actionCharacter T₁ χ))
    let w₂ := (D.generatorElementaryData j).integralWeight (D.localIndex j (I.actionCharacter T₂ χ))
    have hr₀ : algebraMap R K (w₁ - w₂) = 0 := by
      have := heigen j
      rw [hb] at this
      rw [map_sub, this, sub_self]
    have hunit : IsUnit (w₁ - w₂) := by
      apply (D.generatorElementaryData j).elementary_integralWeight_pairwiseUnit
      intro heq
      apply hne
      simp only [ElementaryPLieRecoverableData.integralWeight]
      congr 1
      exact congrArg (D.generatorElementaryData j).weight heq
    have hunit' : IsUnit (algebraMap R K (w₁ - w₂)) := hunit.map (algebraMap R K)
    exact hunit'.ne_zero hr₀
  -- hweight_eq gives equality of integralWeight
  -- Use elementary_character_eq_of_differential_eq to get weight equality
  have hweight_eq' : (D.generatorElementaryData j).weight (D.localIndex j (I.actionCharacter T₁ χ)) =
      (D.generatorElementaryData j).weight (D.localIndex j (I.actionCharacter T₂ χ)) :=
    (D.generatorElementaryData j).elementary_character_eq_of_differential_eq hweight_eq
  -- weight_injective gives localIndex equality
  have hlocal_eq : D.localIndex j (I.actionCharacter T₁ χ) = D.localIndex j (I.actionCharacter T₂ χ) :=
    (D.generatorElementaryData j).weight_injective hweight_eq'
  exact congrArg Subtype.val hlocal_eq

/-- **Final represented split-torus equality in AE.3 from equality of the
actual represented Lie operators, relative only to faithful character
reconstruction.** -/
theorem pLieRecoverable_tori_equal_of_lie_equal
    (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1))
    {RepresentedTorus : Type uT}
    (I : RepresentedSplitTorusLieAction RepresentedTorus D hM)
    (T₁ T₂ : RepresentedTorus) (hT₁ : I.faithful T₁) (hT₂ : I.faithful T₂)
    (hLie : ∀ j, I.lieAction T₁ j = I.lieAction T₂ j) :
    T₁ = T₂ := by
  apply I.equal_of_actionCharacter_eq T₁ T₂ hT₁ hT₂
  exact D.recoveredActionCharacter_eq_of_lieAction_eq hM I T₁ T₂ hLie

/-- **The actual recovered summand has its own recovered character for any
represented action whose Lie operators are the common operators.**  This is
stated at the character and generic-basis level supported by the interface. -/
theorem recoveredSummand_is_actionCharacter_of_lieAction_eq_H
    (D : PLieRecoverableTorusData p R K M)
    [CharP (IsLocalRing.ResidueField R) p]
    (hM : Function.Injective (TensorProduct.mk R K M 1))
    {RepresentedTorus : Type uT}
    (I : RepresentedSplitTorusLieAction RepresentedTorus D hM)
    (T : RepresentedTorus)
    (hLie : ∀ j, I.lieAction T j = D.H j) (χ : D.Character) :
    I.actionCharacter T χ = χ :=
  D.actionCharacter_eq_of_lieAction_eq_H hM I T hLie χ

end PLieRecoverableTorusData
end VasiuICM

#print axioms VasiuICM.PLieRecoverableTorusData.generatorProjector_commute
#print axioms VasiuICM.PLieRecoverableTorusData.jointProjector_mul_jointProjector
#print axioms VasiuICM.PLieRecoverableTorusData.jointProjector_sum_eq_one
#print axioms VasiuICM.PLieRecoverableTorusData.pLieRecoverable_jointDecomposition
#print axioms VasiuICM.PLieRecoverableTorusData.pLieRecoverable_character_eq_of_all_differentials_eq
#print axioms VasiuICM.PLieRecoverableTorusData.recoveredDecomposition
#print axioms VasiuICM.PLieRecoverableTorusData.actionCharacter_eq_of_lieAction_eq_H
#print axioms VasiuICM.PLieRecoverableTorusData.recoveredActionCharacter_eq_of_lieAction_eq
#print axioms VasiuICM.PLieRecoverableTorusData.pLieRecoverable_tori_equal_of_lie_equal
