import RequestProject.Vasiu.ModularCurveHodgeCocharacter
import RequestProject.Vasiu.ModularCurveCMReciprocity
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The coefficient field of the actual standard CM Hodge cocharacter

The entries of `DeligneComplexSplitting.fromActualHodge` generate exactly
Q(i), not the rational field of definition of its GL2 conjugacy class.
The field is finite over Q; its fixing subgroup is the stabilizer of the
actual Laurent matrix, and the pre-existing CM automorphism subgroup is
identified explicitly with automorphisms over this embedded field.

These statements do not construct the descended torus cocharacter, its
reflex norm, a maximal abelian extension, or an Artin reciprocity map.
-/

namespace VasiuICM.DeligneComplexSplitting
open ModularCurveCMReciprocity

-- Mathlib v4.34: Laurent polynomials are a structure; read coefficients through `.coeff`.
theorem splitY_coeff (n : ℤ) : splitY.coeff n =
    (if 1 = n then -Complex.I / 2 else 0) -
      (if n = 0 then -Complex.I / 2 else 0) := by
  rw [splitY, mul_sub, mul_one, ← LaurentPolynomial.single_eq_C_mul_T]
  change (AddMonoidAlgebra.single (1 : ℤ) (-Complex.I / 2) -
    AddMonoidAlgebra.single 0 (-Complex.I / 2) : L).coeff n = _
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply,
    Finsupp.single_apply, eq_comm (a := n) (b := (1 : ℤ))]

theorem splitX_coeff (n : ℤ) : splitX.coeff n =
    (if 1 = n then (1 / 2 : ℂ) else 0) +
      (if n = 0 then (1 / 2 : ℂ) else 0) := by
  rw [splitX, mul_add, mul_one, ← LaurentPolynomial.single_eq_C_mul_T]
  change (AddMonoidAlgebra.single (1 : ℤ) (1 / 2 : ℂ) +
    AddMonoidAlgebra.single 0 (1 / 2 : ℂ) : L).coeff n = _
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply, eq_comm (a := n) (b := (1 : ℤ))]

theorem splitY_coeff_one : splitY.coeff 1 = -Complex.I / 2 := by
  rw [splitY_coeff]
  norm_num

theorem splitMatrix_fixed_iff (s : ComplexGalois) :
    s • splitMatrix = splitMatrix ↔ s Complex.I = Complex.I := by
  constructor
  · intro h
    have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) L => (M 1 0).coeff 1) h
    change s (splitY.coeff 1) = splitY.coeff 1 at hc
    rw [splitY_coeff_one, map_div₀, map_neg, map_ofNat] at hc
    have hd := (div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)).mp hc
    exact neg_injective hd
  · intro hs
    have hx : s • splitX = splitX := by
      ext n
      change s (splitX.coeff n) = splitX.coeff n
      rw [splitX_coeff]
      split_ifs <;> simp only [map_add, map_div₀, map_one, map_zero, map_ofNat]
    have hy : s • splitY = splitY := by
      ext n
      change s (splitY.coeff n) = splitY.coeff n
      rw [splitY_coeff]
      split_ifs <;> simp only [map_sub, map_div₀, map_neg, map_zero, map_ofNat, hs]
    apply Matrix.ext
    intro i j
    change s • splitMatrix i j = splitMatrix i j
    fin_cases i <;> fin_cases j
    · exact hx
    · change s • (-splitY) = -splitY
      exact (smul_neg s splitY).trans (congrArg Neg.neg hy)
    · exact hy
    · exact hx

noncomputable def specialCocharacterField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.I}

theorem specialCocharacterField_fixing_iff (s : ComplexGalois) :
    s ∈ specialCocharacterField.fixingSubgroup ↔ s Complex.I = Complex.I := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  change (∀ x ∈ IntermediateField.adjoin ℚ {Complex.I}, s • x = x) ↔ _
  rw [IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
  simp

theorem specialCocharacter_stabilizer :
    MulAction.stabilizer ComplexGalois splitMatrix =
      specialCocharacterField.fixingSubgroup := by
  ext s
  exact (splitMatrix_fixed_iff s).trans (specialCocharacterField_fixing_iff s).symm

theorem standardCMGalois_eq_fixingSubgroup :
    ModularCurveCMReciprocity.standardCMGalois =
      specialCocharacterField.fixingSubgroup := by
  ext s
  exact (specialCocharacterField_fixing_iff s).symm

theorem splitMatrix_coefficients_mem_iff (K : IntermediateField ℚ ℂ) :
    (∀ i j n, (splitMatrix i j).coeff n ∈ K) ↔ Complex.I ∈ K := by
  constructor
  · intro h
    have hy := h 1 0 1
    change splitY.coeff 1 ∈ K at hy
    rw [splitY_coeff_one] at hy
    have hm := K.mul_mem (K.neg_mem (K.natCast_mem 2)) hy
    convert hm using 1
    ring
  · intro hI
    have hx (n : ℤ) : splitX.coeff n ∈ K := by
      rw [splitX_coeff]
      apply K.add_mem
      · split_ifs
        · exact K.div_mem K.one_mem (K.natCast_mem 2)
        · exact K.zero_mem
      · split_ifs
        · exact K.div_mem K.one_mem (K.natCast_mem 2)
        · exact K.zero_mem
    have hy (n : ℤ) : splitY.coeff n ∈ K := by
      rw [splitY_coeff]
      apply K.sub_mem
      · split_ifs
        · exact K.div_mem (K.neg_mem hI) (K.natCast_mem 2)
        · exact K.zero_mem
      · split_ifs
        · exact K.div_mem (K.neg_mem hI) (K.natCast_mem 2)
        · exact K.zero_mem
    intro i j n
    fin_cases i <;> fin_cases j
    · exact hx n
    · exact K.neg_mem (hy n)
    · exact hy n
    · exact hx n

theorem specialCocharacterField_minimal (K : IntermediateField ℚ ℂ) :
    specialCocharacterField ≤ K ↔ ∀ i j n, (splitMatrix i j).coeff n ∈ K := by
  rw [splitMatrix_coefficients_mem_iff, specialCocharacterField,
    IntermediateField.adjoin_le_iff]
  exact Set.singleton_subset_iff

theorem imaginary_isIntegral : IsIntegral ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C (1 : ℚ),
    Polynomial.monic_X_pow_add_C 1 (by decide), ?_⟩
  simp

noncomputable instance : FiniteDimensional ℚ specialCocharacterField :=
  IntermediateField.adjoin.finiteDimensional imaginary_isIntegral

theorem specialCocharacterField_ne_rational :
    specialCocharacterField ≠ ⊥ := by
  intro h
  have hi : Complex.I ∈ specialCocharacterField :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  rw [h, IntermediateField.mem_bot] at hi
  obtain ⟨q, hq⟩ := hi
  have him := congrArg Complex.im hq
  norm_num at him

noncomputable def standardCMGaloisEquiv :
    ModularCurveCMReciprocity.standardCMGalois ≃*
      (ℂ ≃ₐ[specialCocharacterField] ℂ) :=
  (MulEquiv.subgroupCongr standardCMGalois_eq_fixingSubgroup).trans
    (IntermediateField.fixingSubgroupEquiv specialCocharacterField)

theorem standardCMGaloisEquiv_apply
    (s : ModularCurveCMReciprocity.standardCMGalois) (z : ℂ) :
    standardCMGaloisEquiv s z = s.1 z := rfl

open scoped TensorProduct in
theorem actualHodge_coefficients_minimal (K : IntermediateField ℚ ℂ) :
    specialCocharacterField ≤ K ↔ ∀ i j n,
      (fun f : L => f.coeff n) (fromActualHodge ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ]
        GeneralLinearCoordinate.entry (Fin 2) ℚ i j))) ∈ K := by
  simp only [fromActualHodge_entry]
  exact specialCocharacterField_minimal K

end VasiuICM.DeligneComplexSplitting
