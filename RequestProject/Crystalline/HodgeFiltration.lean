import RequestProject.Crystalline.HomWittCandidateModule

/-!
# Filtrations on an `F`-`V` module, and the image of the Verschiebung

**Scope notice (source-fidelity round M-CRYS 4A).**  Vasiu's filtration
`F¹(M)` of §5.2.2 is **defined** as the inverse image of the Hodge filtration
of `H¹_dR(A/V)` under `M ↠ M/F¹(R_e)M = H¹_dR(A/V)`, over the divided-power
ring `R_e` of §5.2.1; the only relation the source asserts between the
filtration of the base ring and that of the module is the inclusion
`F¹(R_e)M ⊆ F¹(M)`.  In particular the source does **not** define `F¹(M)` as
the image of a Verschiebung — over `R_e` there is no Verschiebung at all.

The equality `F¹ = V(M)` is the classical statement for the Dieudonné module of
a `p`-divisible group over a **perfect field** (the special fibre).  It is not
proved anywhere in this project, and it is not used as a definition of Vasiu's
`F¹`: the declarations below construct the submodule `V(M)` and call it exactly
that.  See `DIEUDONNE_SOURCE_FIDELITY_AUDIT.md`, §7.

Informal source references (Vasiu, `Va3_src/Va3_2003.tex`).

* Va3 §5.2.2: the filtration `F¹(M) ⊆ M` of the crystalline realization, whose
  reduction corresponds to `ω_A ⊆ H¹_dR(A/V)`.
* Va3 §5.4.1 and §5.4.2: this is the filtration that Grothendieck–Messing
  deformation theory *deforms*; a lift of `A` corresponds to a lift of this
  filtration.

## What is proved here

For an **actual** `F`-`V` module `M` (in particular for the Dieudonné module of
an actual `p`-divisible group constructed in
`RequestProject/Crystalline/HomWittCandidateModule.lean`):

* `verImage M = V(M)` is an **actual `Λ`-submodule** of `M` (not merely an
  additive subgroup — this uses the `σ⁻¹`-semilinearity of `V`);
* likewise `frobImage M = F(M)`;
* `p·M ⊆ V(M)` and `p·M ⊆ F(M)`, because `V F = F V = p`;
* consequently the **quotient `M / V(M)` is killed by `p`**, i.e. it is a module
  over `Λ/pΛ`.  For the Dieudonné module of a `p`-divisible group over a
  perfect field `k` this is the statement that the Hodge-filtration quotient is
  a `k`-vector space, the one that gets identified with `Lie` of the dual in the
  de Rham comparison (see `DieudonneCrystalBoundaries.lean`).

`FilteredFVModule` packages an `F`-`V` module together with such a filtration.
It is the carrier on which Grothendieck–Messing will act in a later round.

## Main declarations

* `Va3.Dieudonne.FVModule.verImage`, `Va3.Dieudonne.FVModule.frobImage`.
* `Va3.Dieudonne.FVModule.p_smul_mem_verImage`.
* `Va3.Dieudonne.FVModule.verQuotient_p_smul_eq_zero` — the quotient is a
  `Λ/pΛ`-module.
* `Va3.Dieudonne.FilteredFVModule` and
  `Va3.Dieudonne.FVModule.verImageFiltered` — the canonical Hodge-filtered object.
-/

universe u v

namespace Va3
namespace Dieudonne

namespace FVModule

variable {Λ : Type u} [CommRing Λ] {sigma : Λ ≃+* Λ} {p : ℕ}

/-- **The image of the Verschiebung, `V(M) ⊆ M`.**

It is an actual `Λ`-submodule: `a • V m = V (σ a • m)` by the
`σ⁻¹`-semilinearity of `V`.  For the classical contravariant Dieudonné module
of a `p`-divisible group **over a perfect field** this submodule is the Hodge
filtration; that identification is a theorem of classical Dieudonné theory and
is not proved here, and it does not apply over Vasiu's base ring `R_e`. -/
def verImage (M : FVModule.{u, v} Λ sigma p) : Submodule Λ M.carrier where
  carrier := Set.range M.V
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro x y ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, map_add _ _ _⟩
  smul_mem' := by
    rintro a x ⟨m, rfl⟩
    exact ⟨sigma a • m, M.V_semilinear a m⟩

/-- **The image of the Frobenius, `F(M) ⊆ M`**, again an actual `Λ`-submodule
(here by the `σ`-semilinearity of `F`). -/
def frobImage (M : FVModule.{u, v} Λ sigma p) : Submodule Λ M.carrier where
  carrier := Set.range M.F
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro x y ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, map_add _ _ _⟩
  smul_mem' := by
    rintro a x ⟨m, rfl⟩
    exact ⟨sigma.symm a • m, by rw [M.F_semilinear, sigma.apply_symm_apply]⟩

@[simp] theorem mem_verImage_iff (M : FVModule.{u, v} Λ sigma p) (x : M.carrier) :
    x ∈ M.verImage ↔ ∃ m, M.V m = x := Iff.rfl

@[simp] theorem mem_frobImage_iff (M : FVModule.{u, v} Λ sigma p) (x : M.carrier) :
    x ∈ M.frobImage ↔ ∃ m, M.F m = x := Iff.rfl

/-- `p · M ⊆ V(M)`, because `V F = p`. -/
theorem p_smul_mem_verImage (M : FVModule.{u, v} Λ sigma p) (m : M.carrier) :
    (p : Λ) • m ∈ M.verImage := ⟨M.F m, M.V_F m⟩

/-- `p · M ⊆ F(M)`, because `F V = p`. -/
theorem p_smul_mem_frobImage (M : FVModule.{u, v} Λ sigma p) (m : M.carrier) :
    (p : Λ) • m ∈ M.frobImage := ⟨M.V m, M.F_V m⟩

/-- **The quotient by the image of the Verschiebung is killed by `p`.**

`M / V(M)` is therefore a module over `Λ/pΛ`; for `Λ = W(k)` that is a
`k`-vector space.  Classically, over a perfect field, this quotient is
identified with `Lie` of the dual `p`-divisible group; that identification is
not proved here. -/
theorem verQuotient_p_smul_eq_zero (M : FVModule.{u, v} Λ sigma p)
    (x : M.carrier ⧸ M.verImage) : (p : Λ) • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    rw [← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2 (M.p_smul_mem_verImage m)

/-- The corresponding statement for the Frobenius image. -/
theorem frobQuotient_p_smul_eq_zero (M : FVModule.{u, v} Λ sigma p)
    (x : M.carrier ⧸ M.frobImage) : (p : Λ) • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    rw [← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2 (M.p_smul_mem_frobImage m)

end FVModule

/-- **A filtered `F`-`V` module**: an actual `F`-`V` module together with an
actual `Λ`-submodule `Fil` containing `p·M`.

This is the *shape* of Va3 §5.2.2's `(M, Φ_M, F¹(M))`.  It is a carrier only:
nothing here says that a given `Fil` is Vasiu's `F¹(M)`. -/
structure FilteredFVModule (Λ : Type u) [CommRing Λ] (sigma : Λ ≃+* Λ) (p : ℕ) where
  /-- The underlying `F`-`V` module. -/
  toFVModule : FVModule.{u, v} Λ sigma p
  /-- The Hodge filtration `F¹(M) ⊆ M`. -/
  Fil : Submodule Λ toFVModule.carrier
  /-- `p·M ⊆ F¹(M)`, so that the quotient is a `Λ/pΛ`-module. -/
  p_smul_mem : ∀ m, (p : Λ) • m ∈ Fil

namespace FilteredFVModule

variable {Λ : Type u} [CommRing Λ] {sigma : Λ ≃+* Λ} {p : ℕ}

/-- The graded quotient `M / F¹(M)`. -/
abbrev quotient (M : FilteredFVModule.{u, v} Λ sigma p) : Type v :=
  M.toFVModule.carrier ⧸ M.Fil

/-- The quotient of a filtered `F`-`V` module is killed by `p`. -/
theorem quotient_p_smul_eq_zero (M : FilteredFVModule.{u, v} Λ sigma p)
    (x : M.quotient) : (p : Λ) • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    rw [← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2 (M.p_smul_mem m)

end FilteredFVModule

namespace FVModule

variable {Λ : Type u} [CommRing Λ] {sigma : Λ ≃+* Λ} {p : ℕ}

/-- **The `V`-image-filtered object** attached to an `F`-`V` module: the
filtration is the image of the Verschiebung.

For the classical Dieudonné module of a `p`-divisible group over a perfect
field this submodule is the Hodge filtration; that is a theorem of classical
Dieudonné theory which is not proved here, and it is *not* Vasiu's definition
of `F¹(M)` over `R_e`. -/
def verImageFiltered (M : FVModule.{u, v} Λ sigma p) : FilteredFVModule.{u, v} Λ sigma p where
  toFVModule := M
  Fil := M.verImage
  p_smul_mem := M.p_smul_mem_verImage

end FVModule

end Dieudonne
end Va3
