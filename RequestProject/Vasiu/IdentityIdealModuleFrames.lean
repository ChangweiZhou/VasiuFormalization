import RequestProject.Vasiu.IdealSheafModuleFrames
import RequestProject.Reuse.AnthropicSectionCartier
import RequestProject.Crystalline.AbelianSchemeCore

/-! # Actual ideal-power module frames for the original identity

The established Cartier-equation producer applies on the whole original
carrier. The nth power of its regular equation frames the actual module
sheaf attached to the literal nth power of the original section ideal.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors

namespace VasiuICM

/-- Every literal power of a section ideal has local rank-one module frames
whose images in the original structure sheaf are the corresponding powers
of an actual Cartier equation. -/
theorem section_ideal_power_module_localFrame
    {X S : Scheme.{u}} (p : X ⟶ S) [IsSeparated p]
    [SmoothOfRelativeDimension 1 p] (e : S ⟶ X)
    (he : e ≫ p = 𝟙 S) (n : ℕ) (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(X, U.1),
        e.ker.ideal U = Ideal.span {t} ∧
        ∃ ξ : Γ((e.ker ^ n).toModules, U.1),
          Scheme.Modules.IsFrameOn ξ U.1 ∧
          Scheme.Modules.Hom.app (e.ker ^ n).toModulesι U.1 ξ = t ^ n := by
  obtain ⟨U, f, hxf, t, ht, hI⟩ :=
    Scheme.Hom.isInvertible_ker_of_comp_eq_id (p := p) e he x
  let V : X.affineOpens := X.affineBasicOpen f
  have hpow : (e.ker ^ n).ideal V = Ideal.span {t ^ n} := by
    change (e.ker.ideal V) ^ n = Ideal.span {t ^ n}
    rw [hI, Ideal.span_singleton_pow]
  refine ⟨V, hxf, t, ht, hI,
    (e.ker ^ n).regularEquationSection V (t ^ n) hpow, ?_, ?_⟩
  · exact (e.ker ^ n).isFrameOn_regularEquationSection V
      ((nonZeroDivisors Γ(X, V.1)).pow_mem ht n) hpow
  · exact (e.ker ^ n).toModulesι_regularEquationSection V (t ^ n) hpow

namespace AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Local frames of O(-n[e]) as an actual module sheaf on the original
abelian carrier, for every n, including zero. -/
theorem identity_ideal_power_module_localFrame (n : ℕ) (x : A.carrier) :
    ∃ U : A.carrier.affineOpens, x ∈ U.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        ∃ ξ : Γ((A.one.ker ^ n).toModules, U.1),
          Scheme.Modules.IsFrameOn ξ U.1 ∧
          Scheme.Modules.Hom.app (A.one.ker ^ n).toModulesι U.1 ξ = t ^ n :=
  section_ideal_power_module_localFrame A.hom A.one
    A.toCommGroupSchemeOver.one_hom n x

end AbelianSchemeCore
end VasiuICM

#print axioms VasiuICM.section_ideal_power_module_localFrame
#print axioms VasiuICM.AbelianSchemeCore.identity_ideal_power_module_localFrame
