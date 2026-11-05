import RequestProject.Reuse.RootsOfUnitySheafKernelDiagram

/-! The unique roots-of-unity kernel lift preserves the existing internal group operations. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]

/-- The same sheafified inclusion is monic, by its kernel pullback and terminal corner. -/
theorem rootsUnitySheafKernelInclusion_mono :
    Mono ((rootsUnityLeftExactSheafification R).1.map
      (rootsUnityInclusionOver R (Nat.dvd_mul_right m n))) := by
  have hp := (rootsUnitySheafKernel_diagram R m n).2.1
  obtain ⟨ht⟩ := (rootsUnitySheafKernel_diagram R m n).1
  refine ⟨?_⟩
  intro T a b hab
  exact hp.hom_ext hab (ht.hom_ext _ _)

/-- Compatibility is forced by the factorization through the actual monic group inclusion. -/
theorem rootsUnitySheafKernelLift_isMonHom
    (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))))
    (a : T ⟶ rootsUnityCommGroupSheaf R (m * n))
    (l : T.X ⟶ (rootsUnityCommGroupSheaf R m).X)
    (hl : l ≫ (CommGrp.forget _).map (rootsUnityCommGroupSheafKernelInclusion R m n) =
      (CommGrp.forget _).map a) : IsMonHom l := by
  let j : (rootsUnityCommGroupSheaf R m).X ⟶
      (rootsUnityCommGroupSheaf R (m * n)).X :=
    (CommGrp.forget _).map (rootsUnityCommGroupSheafKernelInclusion R m n)
  let aa : T.X ⟶ (rootsUnityCommGroupSheaf R (m * n)).X := (CommGrp.forget _).map a
  haveI : IsMonHom aa := a.hom.hom.isMonHom_hom
  haveI : IsMonHom j :=
    (rootsUnityCommGroupSheafKernelInclusion R m n).hom.hom.isMonHom_hom
  have hlj : l ≫ j = aa := hl
  haveI : Mono j := rootsUnitySheafKernelInclusion_mono R m n
  apply isMonHom_of_pointwise
  · intro Y
    apply (cancel_mono j).1
    simp only [Category.assoc, hlj, MonObj.one_comp]
  · intro Y x y
    apply (cancel_mono j).1
    simp only [Category.assoc, hlj, MonObj.mul_comp]

/-- The actual sheaf kernel lifting property holds in internal commutative groups. -/
theorem rootsUnityCommGroupKernel_existsUnique_lift :
    let F := (rootsUnityLeftExactSheafification R).1
    ∀ (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))))
      (a : T ⟶ rootsUnityCommGroupSheaf R (m * n))
      (b : T.X ⟶ F.obj (𝟙_ (Over (Spec (CommRingCat.of R)))))
      (_ : (CommGrp.forget _).map a ≫ F.map (rootsUnityPowerMapOver R m n) =
        b ≫ F.map (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj))),
      ∃! l : T ⟶ rootsUnityCommGroupSheaf R m,
        l ≫ rootsUnityCommGroupSheafKernelInclusion R m n = a := by
  dsimp only
  intro T a b h
  let U := CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))
  obtain ⟨l₀, hl, hu⟩ := rootsUnitySheafKernel_existsUnique_lift R m n T.X (U.map a) b h
  let l : T.X ⟶ (rootsUnityCommGroupSheaf R m).X := l₀
  have hl' : l ≫ U.map (rootsUnityCommGroupSheafKernelInclusion R m n) = U.map a := hl.1
  letI : IsMonHom l := rootsUnitySheafKernelLift_isMonHom R m n T a l hl'
  let L : T ⟶ rootsUnityCommGroupSheaf R m := InducedCategory.homMk (Grp.homMk l)
  have hL : L ≫ rootsUnityCommGroupSheafKernelInclusion R m n = a := by
    apply U.map_injective
    rw [U.map_comp]
    change l ≫ U.map (rootsUnityCommGroupSheafKernelInclusion R m n) = U.map a
    exact hl'
  refine ⟨L, hL, ?_⟩
  intro k hk
  apply U.map_injective
  haveI : Mono (U.map (rootsUnityCommGroupSheafKernelInclusion R m n)) :=
    rootsUnitySheafKernelInclusion_mono R m n
  apply (cancel_mono (U.map (rootsUnityCommGroupSheafKernelInclusion R m n))).1
  simpa only [← U.map_comp, hk, hL]

/-- The same internal-group inclusion is monic; the power map retains its established epi. -/
theorem rootsUnityCommGroupKernel_mono_epi :
    Mono (rootsUnityCommGroupSheafKernelInclusion R m n) ∧
      Epi (rootsUnityCommGroupSheafPower R m n) := by
  let U := CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))
  haveI : Mono (U.map (rootsUnityCommGroupSheafKernelInclusion R m n)) :=
    rootsUnitySheafKernelInclusion_mono R m n
  exact ⟨U.mono_of_mono_map inferInstance, rootsUnityCommGroupSheafPower_epi R m n⟩
end VasiuICM
