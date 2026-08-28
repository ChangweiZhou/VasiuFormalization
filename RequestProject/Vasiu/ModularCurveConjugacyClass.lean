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
