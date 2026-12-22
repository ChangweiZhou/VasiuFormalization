import RequestProject.Foundations.FlatGenericDensity

/-!
# Flatness makes the generic locus dense: the scheme-level statement

This file globalises the affine core of
`RequestProject/Foundations/FlatGenericDensity.lean`
(`VasiuICM.Foundations.dense_basicOpen_algebraMap_of_flat`) to schemes, which is
the step `CURRENT_FRONTIER.md` describes as "the affine-local transfer of the
`Flat` morphism property".  It is the flatness half of the geometric input of
Va3 6.2.3's field `N` (see
`RequestProject/Conditional/Va3NormalFlatClopenExtensionFromInputs.lean`): over a
base ring `O` and for a **flat** morphism of schemes `f : Y ⟶ Spec O`, the locus
in `Y` where a nonzerodivisor `ϖ` of `O` is invertible is dense.  For `O` a
discrete valuation ring with uniformizer `ϖ` this says that no irreducible
component of a flat `O`-scheme lies in the special fibre — Va3's "flatness rules
out vertical components" of Va3 3.2.1 2).

## Contents (no `sorry`, no new axioms)

* `not_isNilpotent_map_of_flat` — the ring-homomorphism form of the affine core:
  a flat ring map sends a nonzerodivisor of the source to a non-nilpotent element
  of a nontrivial target.
* `dense_basicOpen_appTop_of_flat` — for a flat `f : Y ⟶ Spec O`, the basic open
  of the pullback of `ϖ` is dense in `Y`.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace VasiuICM.Foundations

/-- The ring-homomorphism form of
`VasiuICM.Foundations.dense_basicOpen_algebraMap_of_flat`: for a **flat** ring map
`φ : O → A` with `A` nontrivial, the image of a nonzerodivisor `ϖ` of `O` is not
nilpotent.  This is the pointwise input for the affine-local globalisation of the
flatness half of Va3 6.2.3's field `N`. -/
theorem not_isNilpotent_map_of_flat {O A : Type*} [CommRing O] [CommRing A] [Nontrivial A]
    {φ : O →+* A} (hφ : φ.Flat) {ϖ : O} (hϖ : ϖ ∈ nonZeroDivisors O) :
    ¬ IsNilpotent (φ ϖ) := by
  letI := φ.toAlgebra
  haveI : Module.Flat O A := hφ
  rintro ⟨n, hn⟩
  have hreg : IsSMulRegular A (ϖ ^ n) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (pow_mem hϖ n)
  have hmap : φ (ϖ ^ n) = 0 := by rw [map_pow]; exact hn
  have h0 : (ϖ ^ n) • (1 : A) = (ϖ ^ n) • (0 : A) := by
    rw [smul_zero, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one, hmap]
  exact one_ne_zero (hreg h0)

/-- **The invertibility locus of a nonzerodivisor of the base is dense in a flat
scheme over it.**  This is the scheme-level form of
`VasiuICM.Foundations.dense_basicOpen_algebraMap_of_flat`: for a flat morphism
`f : Y ⟶ Spec O` and a nonzerodivisor `ϖ` of `O`, the basic open of the pullback
of `ϖ` is dense in `Y`.

The proof works on the affine opens `Spec A` of `Y`, which form a basis:
flatness of `f` gives flatness of `O → A`
(`AlgebraicGeometry.HasRingHomProperty.appLE` for the `Flat` morphism property),
so by `not_isNilpotent_map_of_flat` the image of `ϖ` in `A` is not nilpotent, and
hence its basic open meets every nonempty affine open of `Y`. -/
theorem dense_basicOpen_appTop_of_flat {O : Type} [CommRing O] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (CommRingCat.of O)) [Flat f] {ϖ : O} (hϖ : ϖ ∈ nonZeroDivisors O) :
    Dense ((Y.basicOpen (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ)) :
      Y.Opens) : Set Y) := by
  set r : Γ(Spec (CommRingCat.of O), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ with hr
  set s : Γ(Y, ⊤) := f.appTop r with hs
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨V, hVmem, hxV, hVU⟩ := (Scheme.isBasis_affineOpens Y).exists_subset_of_mem_open hx hU
  obtain ⟨V, hVaff, rfl⟩ := hVmem
  have hflat : RingHom.Flat (f.appLE ⊤ V le_top).hom :=
    HasRingHomProperty.appLE (Q := RingHom.Flat) @Flat f inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨V, hVaff⟩ le_top
  have hnt : Nontrivial Γ(Y, V) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have h10 : (1 : Γ(Y, V)) = 0 := Subsingleton.elim _ _
    have hbot : V = ⊥ := by
      rw [← Y.basicOpen_one (U := V), h10, Scheme.basicOpen_zero]
    exact absurd hxV (by rw [hbot]; simp)
  have hψflat : RingHom.Flat (((f.appLE ⊤ V le_top).hom).comp
      ((Scheme.ΓSpecIso (CommRingCat.of O)).inv).hom) :=
    RingHom.Flat.comp (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (CommRingCat.of O)).inv))) hflat
  have hnil : ¬ IsNilpotent ((f.appLE ⊤ V le_top).hom r) :=
    not_isNilpotent_map_of_flat hψflat hϖ
  have hres : Y.basicOpen ((f.appLE ⊤ V le_top) r) = V ⊓ Y.basicOpen s := by
    rw [hs, Scheme.Hom.appLE]
    simp [Scheme.basicOpen_res]
  refine Set.Nonempty.mono (Set.inter_subset_inter_left _ hVU) ?_
  have hne2 : Y.basicOpen ((f.appLE ⊤ V le_top) r) ≠ ⊥ := fun h =>
    hnil ((Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hVaff.isCompact _).2 h)
  have hnonempty : ((Y.basicOpen ((f.appLE ⊤ V le_top) r) : Y.Opens) : Set Y).Nonempty := by
    by_contra h
    exact hne2 ((Opens.not_nonempty_iff_eq_bot _).1 h)
  rw [hres] at hnonempty
  simpa using! hnonempty

end VasiuICM.Foundations

/-! ## Soundness check -/

#print axioms VasiuICM.Foundations.not_isNilpotent_map_of_flat
#print axioms VasiuICM.Foundations.dense_basicOpen_appTop_of_flat
