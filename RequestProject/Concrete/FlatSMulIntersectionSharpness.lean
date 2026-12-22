import RequestProject.Concrete.FamilyPatchingObstruction
import RequestProject.Verified.FlatSMulIntersection

/-!
# Flatness is needed in `Module.Flat.inf_smul_top`

`Module.Flat.inf_smul_top` says that a **flat** module turns intersections of
ideals into intersections of chart submodules:
`(I ⊓ J) • ⊤ = I • ⊤ ⊓ J • ⊤`.  The inclusion `≤` holds for every module.
This file shows that the reverse inclusion really does need flatness.

The example lives in the same square-zero extension `R = ℚ ⊕ ℚ²` used by
`FamilyPatchingObstruction`, with the three lines
`I₀ = (x)`, `I₁ = (y)`, `I₂ = (x + y)` of the square-zero part.  Take
`M = R ⧸ I₂`.  Then

* `I₀ ⊓ I₁ = ⊥`, so `(I₀ ⊓ I₁) • ⊤ = ⊥`;
* the class of `x` is nonzero in `M` and lies in both `I₀ • ⊤` and `I₁ • ⊤` —
  in the second one because `x = (x + y) - y` is congruent to `-y` mod `I₂`.

So `I₀ • ⊤ ⊓ I₁ • ⊤ ≠ ⊥ = (I₀ ⊓ I₁) • ⊤`, and consequently `M` is not flat.

* `smul_top_inf_ne_inf_smul_top` — the intersection law fails for `M`;
* `not_flat_quotient` — hence `M` is not a flat `R`-module.
-/

namespace VasiuICM

namespace FlatSMulIntersectionSharpness

open TrivSqZeroExt FamilyPatchingObstruction

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-- The test module: the base modulo the third line. -/
abbrev QuotBase : Type := Base ⧸ FamilyPatchingObstruction.chartIdeal 2

/-- The class of `x` in the test module. -/
noncomputable def xClass : QuotBase := Ideal.Quotient.mk (chartIdeal 2) xElt

/-- The first two lines meet only in zero. -/
theorem chartIdeal_zero_inf_one_eq_bot :
    FamilyPatchingObstruction.chartIdeal 0 ⊓ FamilyPatchingObstruction.chartIdeal 1 = ⊥ := by
  refine le_antisymm (fun t ht => ?_) bot_le
  obtain ⟨a, ha⟩ := (mem_chartIdeal_iff 0 t).mp ht.1
  obtain ⟨b, hb⟩ := (mem_chartIdeal_iff 1 t).mp ht.2
  have hab : a • dir 0 = b • dir 1 := by
    have h := ha.symm.trans hb
    simpa using! congrArg TrivSqZeroExt.snd h
  have ha0 : a = 0 := by
    have h := congrFun hab 0
    simpa [dir] using! h
  simp only [Submodule.mem_bot]
  rw [ha, ha0]
  simp

/-- The class of `x` is nonzero: `x` does not lie on the third line. -/
theorem xClass_ne_zero : xClass ≠ 0 := by
  intro h
  exact xElt_not_mem_two ((Submodule.Quotient.mk_eq_zero _).mp h)

/-- The class of `x` lies in the first chart submodule. -/
theorem xClass_mem_zero :
    xClass ∈ FamilyPatchingObstruction.chartIdeal 0 • (⊤ : Submodule Base QuotBase) := by
  have hx : xElt ∈ FamilyPatchingObstruction.chartIdeal 0 :=
    (mem_chartIdeal_iff 0 xElt).mpr ⟨1, by simp [xElt]⟩
  have hmem := Submodule.smul_mem_smul (r := xElt) (n := (1 : QuotBase)) hx Submodule.mem_top
  have he : (xElt • (1 : QuotBase)) = xClass := by
    show Ideal.Quotient.mk (chartIdeal 2) (xElt * 1) = _
    rw [mul_one]
    rfl
  rwa [he] at hmem

/-- The class of `x` also lies in the second chart submodule: modulo the third
line, `x` equals `-y`. -/
theorem xClass_mem_one :
    xClass ∈ FamilyPatchingObstruction.chartIdeal 1 • (⊤ : Submodule Base QuotBase) := by
  set y : Base := inr ((-1 : ℚ) • dir 1) with hy
  have hy1 : y ∈ FamilyPatchingObstruction.chartIdeal 1 := inr_mem_chartIdeal 1 _
  have hmem := Submodule.smul_mem_smul (r := y) (n := (1 : QuotBase)) hy1 Submodule.mem_top
  have hsum : xElt - y ∈ FamilyPatchingObstruction.chartIdeal 2 := by
    have hz : xElt - y = inr ((1 : ℚ) • dir 2) := by
      have hvec : (dir 0 - (-1 : ℚ) • dir 1) = (1 : ℚ) • dir 2 := by
        funext k
        fin_cases k <;> simp [dir]
      rw [hy, xElt, ← TrivSqZeroExt.inr_sub, hvec]
    rw [hz]
    exact inr_mem_chartIdeal 2 _
  have he : (y • (1 : QuotBase)) = xClass := by
    have h1 : (y • (1 : QuotBase)) = Ideal.Quotient.mk (chartIdeal 2) y := by
      show Ideal.Quotient.mk (chartIdeal 2) (y * 1) = _
      rw [mul_one]
    rw [h1, xClass, eq_comm, Ideal.Quotient.eq]
    exact hsum
  rwa [he] at hmem

/-- **The intersection law fails without flatness.**  For the test module the
chart submodules of two lines meeting only in zero have nonzero
intersection. -/
theorem smul_top_inf_ne_inf_smul_top :
    (FamilyPatchingObstruction.chartIdeal 0 ⊓ FamilyPatchingObstruction.chartIdeal 1)
        • (⊤ : Submodule Base QuotBase)
      ≠ (FamilyPatchingObstruction.chartIdeal 0 • (⊤ : Submodule Base QuotBase))
        ⊓ (FamilyPatchingObstruction.chartIdeal 1 • ⊤) := by
  intro hEq
  have hleft : (FamilyPatchingObstruction.chartIdeal 0 ⊓
      FamilyPatchingObstruction.chartIdeal 1) • (⊤ : Submodule Base QuotBase) = ⊥ := by
    rw [chartIdeal_zero_inf_one_eq_bot, Submodule.bot_smul]
  have hx : xClass ∈ (⊥ : Submodule Base QuotBase) := by
    rw [← hleft, hEq]
    exact ⟨xClass_mem_zero, xClass_mem_one⟩
  exact xClass_ne_zero (Submodule.mem_bot _ |>.mp hx)

/-- **The test module is not flat.**  This is what makes
`Module.Flat.inf_smul_top` a genuine consequence of flatness. -/
theorem not_flat_quotient : ¬ Module.Flat Base QuotBase := by
  intro hflat
  haveI := hflat
  exact smul_top_inf_ne_inf_smul_top
    (Module.Flat.inf_smul_top (M := QuotBase) (FamilyPatchingObstruction.chartIdeal 0)
      (FamilyPatchingObstruction.chartIdeal 1))

end FlatSMulIntersectionSharpness

end VasiuICM
