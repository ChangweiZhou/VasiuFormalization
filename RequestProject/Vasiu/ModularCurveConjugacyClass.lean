import RequestProject.Vasiu.ModularCurveShimuraDatum

/-!
# The actual modular Shimura conjugacy class

For the standard modular datum, Deligne's `X` is the `GL₂(ℝ)`-conjugacy
class of the Hodge morphism.  On the represented rank-two realization the
morphism is determined by its complex structure at `i ∈ 𝕊(ℝ)`, namely
`ModularCurveShimura.hImaginaryMatrix`.  This file constructs that actual
orbit and proves its basic homogeneous-space properties.
-/

namespace VasiuICM
namespace ModularCurveShimura

/-- The real points of the represented standard `GL₂`. -/
abbrev RealGL2 := Matrix.GeneralLinearGroup (Fin 2) ℝ

/-- The actual `GL₂(ℝ)`-conjugacy class `X` of the modular Hodge complex
structure. -/
def HodgeConjugacyClass : Set RealGL2 :=
  {J | ∃ g : RealGL2, J = g * hImaginaryMatrix * g⁻¹}

/-- The complex structure obtained from the constructed Hodge morphism is the
distinguished point of its conjugacy class. -/
theorem hImaginaryMatrix_mem_hodgeConjugacyClass :
    hImaginaryMatrix ∈ HodgeConjugacyClass := by
  refine ⟨1, ?_⟩
  simp

/-- A chosen represented real change of basis carrying the distinguished
modular Hodge complex structure to a specified point of its conjugacy class.
This is the concrete group element needed to conjugate the standard Hodge
morphism at an arbitrary point of the modular Hodge domain. -/
noncomputable def hodgeConjugator
    (J : RealGL2) (hJ : J ∈ HodgeConjugacyClass) : RealGL2 :=
  Classical.choose hJ

/-- The selected change of basis conjugates the distinguished represented
Hodge complex structure to the requested point, at the exact matrix index. -/
theorem hodgeConjugator_spec
    (J : RealGL2) (hJ : J ∈ HodgeConjugacyClass) :
    J = hodgeConjugator J hJ * hImaginaryMatrix *
      (hodgeConjugator J hJ)⁻¹ :=
  Classical.choose_spec hJ

/-- The inverse form of `hodgeConjugator_spec`, matching the contravariant
direction used by the coordinate-ring pullback of inner conjugation. -/
theorem hodgeConjugator_inv_spec
    (J : RealGL2) (hJ : J ∈ HodgeConjugacyClass) :
    hImaginaryMatrix = (hodgeConjugator J hJ)⁻¹ * J *
      hodgeConjugator J hJ := by
  calc
    hImaginaryMatrix =
        (hodgeConjugator J hJ)⁻¹ *
          (hodgeConjugator J hJ * hImaginaryMatrix *
            (hodgeConjugator J hJ)⁻¹) *
          hodgeConjugator J hJ := by group
    _ = (hodgeConjugator J hJ)⁻¹ * J *
          hodgeConjugator J hJ := by
      rw [← hodgeConjugator_spec J hJ]

/-- Inner conjugation by the selected change of basis, packaged as the
actual multiplicative automorphism on represented real points.  This is the
point-level map whose coordinate-ring pullback will be used to construct the
Hodge morphism at `J`. -/
noncomputable def hodgePointConjugation
    (J : RealGL2) (hJ : J ∈ HodgeConjugacyClass) : RealGL2 →* RealGL2 where
  toFun x := hodgeConjugator J hJ * x * (hodgeConjugator J hJ)⁻¹
  map_one' := by simp
  map_mul' x y := by group

/-- Point-level conjugation has the inverse obtained from the inverse change
of basis. -/
theorem hodgePointConjugation_bijective
    (J : RealGL2) (hJ : J ∈ HodgeConjugacyClass) :
    Function.Bijective (hodgePointConjugation J hJ) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have := congrArg
      (fun z : RealGL2 =>
        (hodgeConjugator J hJ)⁻¹ * z * hodgeConjugator J hJ) hxy
    simpa [hodgePointConjugation] using! this
  · intro y
    refine ⟨(hodgeConjugator J hJ)⁻¹ * y * hodgeConjugator J hJ, ?_⟩
    change hodgeConjugator J hJ *
        ((hodgeConjugator J hJ)⁻¹ * y * hodgeConjugator J hJ) *
        (hodgeConjugator J hJ)⁻¹ = y
    group

/-- The packaged conjugation sends the represented matrix of the standard
Hodge morphism to the requested point of the modular Hodge domain. -/
theorem hodgePointConjugation_hImaginaryMatrix
    (J : RealGL2) (hJ : J ∈ HodgeConjugacyClass) :
    hodgePointConjugation J hJ hImaginaryMatrix = J := by
  change hodgeConjugator J hJ * hImaginaryMatrix *
      (hodgeConjugator J hJ)⁻¹ = J
  exact (hodgeConjugator_spec J hJ).symm

/-- The constructed class is stable under the actual conjugation action of
`GL₂(ℝ)`. -/
theorem hodgeConjugacyClass_conjugation_stable
    {J : RealGL2} (hJ : J ∈ HodgeConjugacyClass) (g : RealGL2) :
    g * J * g⁻¹ ∈ HodgeConjugacyClass := by
  obtain ⟨a, rfl⟩ := hJ
  refine ⟨g * a, ?_⟩
  simp only [mul_inv_rev]
  group

/-- Any two points of `X` are related by an actual element of `GL₂(ℝ)`. -/
theorem hodgeConjugacyClass_pretransitive
    {J K : RealGL2}
    (hJ : J ∈ HodgeConjugacyClass) (hK : K ∈ HodgeConjugacyClass) :
    ∃ g : RealGL2, K = g * J * g⁻¹ := by
  obtain ⟨a, rfl⟩ := hJ
  obtain ⟨b, rfl⟩ := hK
  refine ⟨b * a⁻¹, ?_⟩
  simp only [mul_inv_rev, inv_inv]
  group

/-- The modular Hodge complex structure is not the identity. -/
theorem hImaginaryMatrix_ne_one : hImaginaryMatrix ≠ 1 := by
  intro h
  have h00 := congrArg
    (fun M : RealGL2 => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
  rw [hImaginaryMatrix_eq_complexMultiplication] at h00
  norm_num [complexUnitsToGL2, complexImaginaryUnit,
    complexMultiplicationMatrix] at h00

/-- Separating witness: the trivial real Hodge point does not belong to the
actual modular conjugacy class. -/
theorem one_not_mem_hodgeConjugacyClass :
    (1 : RealGL2) ∉ HodgeConjugacyClass := by
  rintro ⟨g, hg⟩
  apply hImaginaryMatrix_ne_one
  calc
    hImaginaryMatrix = g⁻¹ * (g * hImaginaryMatrix * g⁻¹) * g := by group
    _ = g⁻¹ * 1 * g := by rw [← hg]
    _ = 1 := by group

end ModularCurveShimura
end VasiuICM
