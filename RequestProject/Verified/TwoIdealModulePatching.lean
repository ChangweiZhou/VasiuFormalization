import Mathlib
import RequestProject.Verified.TwoIdealFlatPatching

/-!
# Milnor patching of modules along a two-chart closed cover

Let `R` be a commutative ring and `I`, `J` two ideals with `I ⊓ J = ⊥`, so that
`Spec R = V(I) ∪ V(J)` is an exhaustive closed cover and

```
R        →  R ⧸ I
↓            ↓
R ⧸ J    →  R ⧸ (I + J)
```

is a Milnor square.  Chart data for this cover is a module `MA` over the left
chart, a module `MB` over the right chart, and an identification of their base
changes to the overlap.  Here that identification is presented concretely by a
common overlap module `MC` together with two `R`-linear maps

```
f : MA → MC,    g : MB → MC
```

which exhibit `MC` as the overlap base change of each chart module, i.e. which
are surjective with kernels `J • MA` and `I • MB`.

The glued module is the fibre product `glued f g = MA ×_{MC} MB`.  This file
proves that the gluing really is a descent:

* `projLeft_surjective`, `projRight_surjective` — the two projections of the
  glued module onto the chart modules are surjective;
* `ker_projLeft`, `ker_projRight` — their kernels are exactly `I • glued` and
  `J • glued`;
* `leftBaseChangeEquiv`, `rightBaseChangeEquiv` — consequently
  `(R ⧸ I) ⊗[R] glued ≃ MA` and `(R ⧸ J) ⊗[R] glued ≃ MB`, unconditionally:
  the glued module really base-changes to the given chart data;
* `flat_glued` — if both chart modules are flat over their own chart bases,
  the glued module is flat over `R`.  This uses Milnor patching for flat
  modules (`Module.Flat.of_inf_eq_bot_of_chart_flat`).

Nothing here is specific to the AE.3 setting; these are general statements
about closed-cover descent of modules.
-/

open TensorProduct

set_option maxHeartbeats 1000000

universe u

namespace TwoIdealModulePatching

variable {R : Type u} [CommRing R]
variable {MA MB MC : Type u}
variable [AddCommGroup MA] [Module R MA]
variable [AddCommGroup MB] [Module R MB]
variable [AddCommGroup MC] [Module R MC]

/-- The glued module of a two-chart datum: the fibre product `MA ×_{MC} MB`. -/
def glued (f : MA →ₗ[R] MC) (g : MB →ₗ[R] MC) : Submodule R (MA × MB) :=
  LinearMap.ker (f ∘ₗ LinearMap.fst R MA MB - g ∘ₗ LinearMap.snd R MA MB)

variable {f : MA →ₗ[R] MC} {g : MB →ₗ[R] MC}

@[simp]
theorem mem_glued_iff (p : MA × MB) : p ∈ glued f g ↔ f p.1 = g p.2 := by
  simp [glued, sub_eq_zero]

/-- The projection of the glued module to the left chart. -/
def projLeft (f : MA →ₗ[R] MC) (g : MB →ₗ[R] MC) : ↥(glued f g) →ₗ[R] MA :=
  (LinearMap.fst R MA MB) ∘ₗ (glued f g).subtype

/-- The projection of the glued module to the right chart. -/
def projRight (f : MA →ₗ[R] MC) (g : MB →ₗ[R] MC) : ↥(glued f g) →ₗ[R] MB :=
  (LinearMap.snd R MA MB) ∘ₗ (glued f g).subtype

@[simp]
theorem projLeft_apply (x : ↥(glued f g)) : projLeft f g x = (x : MA × MB).1 := rfl

@[simp]
theorem projRight_apply (x : ↥(glued f g)) : projRight f g x = (x : MA × MB).2 := rfl

/-- Surjectivity of the overlap map of the right chart makes the left
projection of the glued module surjective. -/
theorem projLeft_surjective (hg : Function.Surjective g) :
    Function.Surjective (projLeft f g) := by
  intro a
  obtain ⟨b, hb⟩ := hg (f a)
  exact ⟨⟨(a, b), by simp [hb]⟩, rfl⟩

/-- Surjectivity of the overlap map of the left chart makes the right
projection of the glued module surjective. -/
theorem projRight_surjective (hf : Function.Surjective f) :
    Function.Surjective (projRight f g) := by
  intro b
  obtain ⟨a, ha⟩ := hf (g b)
  exact ⟨⟨(a, b), by simp [ha]⟩, rfl⟩

/-- The kernel of the left projection is exactly `I • glued`. -/
theorem ker_projLeft (I : Ideal R)
    (hIA : I • (⊤ : Submodule R MA) = ⊥)
    (hf : Function.Surjective f)
    (hgk : LinearMap.ker g = I • (⊤ : Submodule R MB)) :
    LinearMap.ker (projLeft f g) = I • (⊤ : Submodule R ↥(glued f g)) := by
  apply le_antisymm
  · intro x hx
    have hx1 : (x : MA × MB).1 = 0 := hx
    have hker : (x : MA × MB).2 ∈ LinearMap.ker g := by
      have hcomp : f (x : MA × MB).1 = g (x : MA × MB).2 := (mem_glued_iff _).mp x.2
      rw [hx1, map_zero] at hcomp
      exact hcomp.symm
    rw [hgk] at hker
    -- every `(0, b)` with `b ∈ I • MB` lies in the image of `I • glued`
    set P : Submodule R (MA × MB) :=
      Submodule.map (glued f g).subtype (I • (⊤ : Submodule R ↥(glued f g))) with hP
    have hmem : ((0 : MA), (x : MA × MB).2) ∈ P := by
      refine Submodule.smul_induction_on hker ?_ ?_
      · intro r hr b _
        obtain ⟨a, ha⟩ := hf (g b)
        have hab : ((a, b) : MA × MB) ∈ glued f g := by simp [ha]
        have hra : r • a = 0 := by
          have : r • a ∈ I • (⊤ : Submodule R MA) :=
            Submodule.smul_mem_smul hr Submodule.mem_top
          rw [hIA] at this
          simpa using! this
        refine ⟨r • (⟨(a, b), hab⟩ : ↥(glued f g)), ?_, ?_⟩
        · exact Submodule.smul_mem_smul hr Submodule.mem_top
        · show (r • ((a, b) : MA × MB)) = ((0 : MA), r • b)
          simp [Prod.smul_mk, hra]
      · rintro u v ⟨y, hy, hyu⟩ ⟨z, hz, hzv⟩
        refine ⟨y + z, Submodule.add_mem _ hy hz, ?_⟩
        rw [map_add, hyu, hzv]
        simp
    obtain ⟨y, hy, hyx⟩ := hmem
    have hxy : y = x := by
      apply Subtype.ext
      have hy' : (y : MA × MB) = ((0 : MA), (x : MA × MB).2) := hyx
      rw [hy']
      exact Prod.ext hx1.symm rfl
    rwa [hxy] at hy
  · intro x hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr y _
      have : projLeft f g (r • y) = r • projLeft f g y := map_smul _ _ _
      rw [LinearMap.mem_ker, this]
      have hmem : r • projLeft f g y ∈ I • (⊤ : Submodule R MA) :=
        Submodule.smul_mem_smul hr Submodule.mem_top
      rw [hIA] at hmem
      simpa using! hmem
    · intro u v hu hv
      rw [LinearMap.mem_ker, map_add, hu, hv, add_zero]

/-- The kernel of the right projection is exactly `J • glued`. -/
theorem ker_projRight (J : Ideal R)
    (hJB : J • (⊤ : Submodule R MB) = ⊥)
    (hg : Function.Surjective g)
    (hfk : LinearMap.ker f = J • (⊤ : Submodule R MA)) :
    LinearMap.ker (projRight f g) = J • (⊤ : Submodule R ↥(glued f g)) := by
  apply le_antisymm
  · intro x hx
    have hx2 : (x : MA × MB).2 = 0 := hx
    have hker : (x : MA × MB).1 ∈ LinearMap.ker f := by
      have hcomp : f (x : MA × MB).1 = g (x : MA × MB).2 := (mem_glued_iff _).mp x.2
      rw [hx2, map_zero] at hcomp
      exact hcomp
    rw [hfk] at hker
    set P : Submodule R (MA × MB) :=
      Submodule.map (glued f g).subtype (J • (⊤ : Submodule R ↥(glued f g))) with hP
    have hmem : ((x : MA × MB).1, (0 : MB)) ∈ P := by
      refine Submodule.smul_induction_on hker ?_ ?_
      · intro r hr a _
        obtain ⟨b, hb⟩ := hg (f a)
        have hab : ((a, b) : MA × MB) ∈ glued f g := by simp [hb]
        have hrb : r • b = 0 := by
          have : r • b ∈ J • (⊤ : Submodule R MB) :=
            Submodule.smul_mem_smul hr Submodule.mem_top
          rw [hJB] at this
          simpa using! this
        refine ⟨r • (⟨(a, b), hab⟩ : ↥(glued f g)), ?_, ?_⟩
        · exact Submodule.smul_mem_smul hr Submodule.mem_top
        · show (r • ((a, b) : MA × MB)) = (r • a, (0 : MB))
          simp [Prod.smul_mk, hrb]
      · rintro u v ⟨y, hy, hyu⟩ ⟨z, hz, hzv⟩
        refine ⟨y + z, Submodule.add_mem _ hy hz, ?_⟩
        rw [map_add, hyu, hzv]
        simp
    obtain ⟨y, hy, hyx⟩ := hmem
    have hxy : y = x := by
      apply Subtype.ext
      have hy' : (y : MA × MB) = ((x : MA × MB).1, (0 : MB)) := hyx
      rw [hy']
      exact Prod.ext rfl hx2.symm
    rwa [hxy] at hy
  · intro x hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr y _
      have : projRight f g (r • y) = r • projRight f g y := map_smul _ _ _
      rw [LinearMap.mem_ker, this]
      have hmem : r • projRight f g y ∈ J • (⊤ : Submodule R MB) :=
        Submodule.smul_mem_smul hr Submodule.mem_top
      rw [hJB] at hmem
      simpa using! hmem
    · intro u v hu hv
      rw [LinearMap.mem_ker, map_add, hu, hv, add_zero]

/-- **The glued module base-changes to the left chart module.**  This is
unconditional: no flatness is needed. -/
noncomputable def leftBaseChangeEquiv (I : Ideal R)
    (hIA : I • (⊤ : Submodule R MA) = ⊥)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hgk : LinearMap.ker g = I • (⊤ : Submodule R MB)) :
    (R ⧸ I) ⊗[R] ↥(glued f g) ≃ₗ[R] MA :=
  (TensorProduct.quotTensorEquivQuotSMul (↥(glued f g)) I).trans
    ((Submodule.quotEquivOfEq _ _ (ker_projLeft I hIA hf hgk).symm).trans
      (LinearMap.quotKerEquivOfSurjective _ (projLeft_surjective hg)))

/-- **The glued module base-changes to the right chart module.** -/
noncomputable def rightBaseChangeEquiv (J : Ideal R)
    (hJB : J • (⊤ : Submodule R MB) = ⊥)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfk : LinearMap.ker f = J • (⊤ : Submodule R MA)) :
    (R ⧸ J) ⊗[R] ↥(glued f g) ≃ₗ[R] MB :=
  (TensorProduct.quotTensorEquivQuotSMul (↥(glued f g)) J).trans
    ((Submodule.quotEquivOfEq _ _ (ker_projRight J hJB hg hfk).symm).trans
      (LinearMap.quotKerEquivOfSurjective _ (projRight_surjective hf)))

section Flat

variable (I J : Ideal R)
variable [Module (R ⧸ I) MA] [IsScalarTower R (R ⧸ I) MA]
variable [Module (R ⧸ J) MB] [IsScalarTower R (R ⧸ J) MB]

/-- **Milnor patching for flat modules, in glued form.**  If the two chart
modules are flat over their own chart bases, the glued module is flat over the
global base. -/
theorem flat_glued (hIJ : I ⊓ J = ⊥)
    (hIA : I • (⊤ : Submodule R MA) = ⊥) (hJB : J • (⊤ : Submodule R MB) = ⊥)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfk : LinearMap.ker f = J • (⊤ : Submodule R MA))
    (hgk : LinearMap.ker g = I • (⊤ : Submodule R MB))
    [Module.Flat (R ⧸ I) MA] [Module.Flat (R ⧸ J) MB] :
    Module.Flat R ↥(glued f g) := by
  have hIsurj : Function.Surjective (algebraMap R (R ⧸ I)) :=
    Ideal.Quotient.mk_surjective
  have hJsurj : Function.Surjective (algebraMap R (R ⧸ J)) :=
    Ideal.Quotient.mk_surjective
  have hleft : Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] ↥(glued f g)) :=
    Module.Flat.of_linearEquiv
      (LinearEquiv.extendScalarsOfSurjective hIsurj
        (leftBaseChangeEquiv I hIA hf hg hgk))
  have hright : Module.Flat (R ⧸ J) ((R ⧸ J) ⊗[R] ↥(glued f g)) :=
    Module.Flat.of_linearEquiv
      (LinearEquiv.extendScalarsOfSurjective hJsurj
        (rightBaseChangeEquiv J hJB hf hg hfk))
  exact Module.Flat.of_inf_eq_bot_of_chart_flat hIJ _ hleft hright

end Flat

/-! ## The canonical chart data of the base ring

The two chart quotients of `R` themselves form chart data for the cover, which
shows that the hypotheses above are not vacuous. -/

section BaseChartData

variable (I J : Ideal R)

/-- The canonical map from the left chart of the base ring to the overlap. -/
noncomputable def baseLeft : (R ⧸ I) →ₗ[R] (R ⧸ (I ⊔ J)) :=
  Submodule.mapQ I (I ⊔ J) LinearMap.id le_sup_left

/-- The canonical map from the right chart of the base ring to the overlap. -/
noncomputable def baseRight : (R ⧸ J) →ₗ[R] (R ⧸ (I ⊔ J)) :=
  Submodule.mapQ J (I ⊔ J) LinearMap.id le_sup_right

theorem smul_top_quotient_self : I • (⊤ : Submodule R (R ⧸ I)) = ⊥ := by
  refine le_antisymm (Submodule.smul_le.mpr fun r hr x _ => ?_) bot_le
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmul : r • (Ideal.Quotient.mk I y) = Ideal.Quotient.mk I (r * y) := by
    simp [Algebra.smul_def]
  rw [hmul, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ hr

theorem baseLeft_surjective : Function.Surjective (baseLeft I J) := by
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk y, rfl⟩

theorem baseRight_surjective : Function.Surjective (baseRight I J) := by
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk y, rfl⟩

theorem ker_baseLeft :
    LinearMap.ker (baseLeft I J) = J • (⊤ : Submodule R (R ⧸ I)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I x
    have hy : y ∈ I ⊔ J :=
      (Submodule.Quotient.mk_eq_zero _).mp (hx : (Submodule.Quotient.mk y : R ⧸ (I ⊔ J)) = 0)
    obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hy
    have hsplit : (Submodule.Quotient.mk (i + j) : R ⧸ I) = j • (1 : R ⧸ I) := by
      rw [Algebra.smul_def]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hi]
    rw [hsplit]
    exact Submodule.smul_mem_smul hj Submodule.mem_top
  · refine Submodule.smul_le.mpr fun r hr x _ => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I x
    show (baseLeft I J) (r • Submodule.Quotient.mk y) = 0
    rw [map_smul]
    show r • (Submodule.Quotient.mk y : R ⧸ (I ⊔ J)) = 0
    show (Submodule.Quotient.mk (r * y) : R ⧸ (I ⊔ J)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_right hr)

theorem ker_baseRight :
    LinearMap.ker (baseRight I J) = I • (⊤ : Submodule R (R ⧸ J)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective J x
    have hy : y ∈ I ⊔ J :=
      (Submodule.Quotient.mk_eq_zero _).mp (hx : (Submodule.Quotient.mk y : R ⧸ (I ⊔ J)) = 0)
    obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hy
    have hsplit : (Submodule.Quotient.mk (i + j) : R ⧸ J) = i • (1 : R ⧸ J) := by
      rw [Algebra.smul_def]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hj]
    rw [hsplit]
    exact Submodule.smul_mem_smul hi Submodule.mem_top
  · refine Submodule.smul_le.mpr fun r hr x _ => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective J x
    show (baseRight I J) (r • Submodule.Quotient.mk y) = 0
    rw [map_smul]
    show r • (Submodule.Quotient.mk y : R ⧸ (I ⊔ J)) = 0
    show (Submodule.Quotient.mk (r * y) : R ⧸ (I ⊔ J)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_left hr)

/-- **Non-vacuity.**  The two chart quotients of the base ring, with their
canonical overlap maps, satisfy every hypothesis of `flat_glued`; the module
they glue to is flat over `R`.  (For `I ⊓ J = ⊥` that glued module is a copy of
`R` itself.) -/
theorem flat_glued_base (hIJ : I ⊓ J = ⊥) :
    Module.Flat R ↥(glued (baseLeft I J) (baseRight I J)) :=
  flat_glued I J hIJ (smul_top_quotient_self I) (smul_top_quotient_self J)
    (baseLeft_surjective I J) (baseRight_surjective I J)
    (ker_baseLeft I J) (ker_baseRight I J)

end BaseChartData

end TwoIdealModulePatching
