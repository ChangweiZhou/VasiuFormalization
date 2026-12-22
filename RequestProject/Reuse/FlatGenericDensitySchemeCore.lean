import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-! Exact theorem-body extraction from RequestProject/Foundations/FlatGenericDensitySchemes.lean,
M1156 commit 2b51888f6e779eda387fedead8a0914b063ce5ed,
Git blob 9282a6bbe49d24862bc7c8e2d8bac7950c57f0f5.
Imports/documentation are narrowed and the namespace is renamed to avoid
collisions with the original module; both theorem statements and proof bodies
are retained. The original import's umbrella Mathlib is not used.
This proves density from actual flatness, with no neighborhood Noetherianness. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace VasiuICM.RecoveredFlatGenericDensity

/-- The ring-homomorphism form of
`VasiuICM.RecoveredFlatGenericDensity.dense_basicOpen_algebraMap_of_flat`: for a **flat** ring map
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
`VasiuICM.RecoveredFlatGenericDensity.dense_basicOpen_algebraMap_of_flat`: for a flat morphism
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

end VasiuICM.RecoveredFlatGenericDensity

/-! ## Soundness check -/

#print axioms VasiuICM.RecoveredFlatGenericDensity.not_isNilpotent_map_of_flat
#print axioms VasiuICM.RecoveredFlatGenericDensity.dense_basicOpen_appTop_of_flat

