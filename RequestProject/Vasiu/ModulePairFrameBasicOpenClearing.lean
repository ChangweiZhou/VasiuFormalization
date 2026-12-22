import RequestProject.Vasiu.ModulePairPowerGluing
import RequestProject.Vasiu.ModulePairLocalizedOverlap

/-! # Actual denominator clearing on a two-frame cover

The numerators, common denominator, overlap correction and global section are
all constructed. No surjectivity premise for original section restriction is used.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

theorem pair_frame_exists_eq_pow_smul
    (T U V : X.Opens) (hUT : U ≤ T) (hVT : V ≤ T) (hcover : T ≤ U ⊔ V)
    (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U)
    (hU : IsCompact U.1) (hU' : IsQuasiSeparated U.1)
    (η : Γ(M, V)) (hη : IsFrameOn η V)
    (hV : IsCompact V.1) (hV' : IsQuasiSeparated V.1)
    (hI : IsCompact (U ⊓ V).1)
    (f : Γ(X, T)) (x : Γ(M, X.basicOpen f)) :
    ∃ (n : ℕ) (z : Γ(M, T)),
      M.presheaf.map (homOfLE (X.basicOpen_le f)).op z =
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ^ n • x := by
  obtain ⟨n, a, b, ha, hb⟩ := pair_frame_exists_common_denominator M T U V hUT hVT
    ξ hξ hU hU' η hη hV hV' f x
  have hd := pair_localized_overlap_eq_zero M T U V hUT hVT f x n a b ha hb
  let ξI : Γ(M, U ⊓ V) := M.presheaf.map (homOfLE inf_le_left).op ξ
  have hξI : IsFrameOn ξI (U ⊓ V) :=
    (hξ.map (homOfLE (show U ⊓ V ≤ U from inf_le_left))).mono inf_le_left
  obtain ⟨k, hk⟩ := frame_exists_pow_smul_eq_zero ξI hξI hI
    (X.presheaf.map (homOfLE (show U ⊓ V ≤ T from inf_le_left.trans hUT)).op f)
    (M.presheaf.map (homOfLE inf_le_left).op a -
      M.presheaf.map (homOfLE inf_le_right).op b) hd
  obtain ⟨z, hzU, hzV⟩ := pair_exists_gluing_of_pow_smul_overlap_eq_zero M
    T U V hUT hVT hcover f a b k hk
  refine ⟨k + n, z, ?_⟩
  have eU := congrArg (M.presheaf.map
    (homOfLE (X.basicOpen_le (X.presheaf.map (homOfLE hUT).op f))).op) hzU
  have eV := congrArg (M.presheaf.map
    (homOfLE (X.basicOpen_le (X.presheaf.map (homOfLE hVT).op f))).op) hzV
  simp only [M.map_smul, map_pow, RGlue.res_res, RGlue.res_res'] at eU eV
  rw [ha] at eU
  rw [hb] at eV
  simp only [RGlue.res_res', smul_smul, ← pow_add] at eU eV
  have hDcover : X.basicOpen f ≤
      X.basicOpen (X.presheaf.map (homOfLE hUT).op f) ⊔
        X.basicOpen (X.presheaf.map (homOfLE hVT).op f) := by
    rw [X.basicOpen_res, X.basicOpen_res]
    intro p hp
    rcases hcover (X.basicOpen_le f hp) with h | h
    · exact Or.inl ⟨h, hp⟩
    · exact Or.inr ⟨h, hp⟩
  apply sub_eq_zero.mp
  apply section_eq_zero_of_pair_restrictions M (X.basicOpen f)
    (X.basicOpen (X.presheaf.map (homOfLE hUT).op f))
    (X.basicOpen (X.presheaf.map (homOfLE hVT).op f))
    (sectionBasicOpen_restriction_le hUT f)
    (sectionBasicOpen_restriction_le hVT f) hDcover
  · rw [map_sub, M.map_smul, map_pow, RGlue.res_res, RGlue.res_res']
    exact sub_eq_zero.mpr eU
  · rw [map_sub, M.map_smul, map_pow, RGlue.res_res, RGlue.res_res']
    exact sub_eq_zero.mpr eV

/-- The actual basic-open restriction has exactly power-torsion kernel. -/
theorem pair_frame_exists_pow_smul_eq_zero_of_basicOpen
    (T U V : X.Opens) (hUT : U ≤ T) (hVT : V ≤ T) (hcover : T ≤ U ⊔ V)
    (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U) (hU : IsCompact U.1)
    (η : Γ(M, V)) (hη : IsFrameOn η V) (hV : IsCompact V.1)
    (f : Γ(X, T)) (x : Γ(M, T))
    (hx : M.presheaf.map (homOfLE (X.basicOpen_le f)).op x = 0) :
    ∃ n : ℕ, f ^ n • x = 0 := by
  apply pair_frame_exists_pow_smul_eq_zero M T U V hUT hVT hcover ξ hξ hU η hη hV f x
  · have h := congrArg (M.presheaf.map (homOfLE (sectionBasicOpen_restriction_le hUT f)).op) hx
    simpa only [RGlue.res_res, map_zero] using! h
  · have h := congrArg (M.presheaf.map (homOfLE (sectionBasicOpen_restriction_le hVT f)).op) hx
    simpa only [RGlue.res_res, map_zero] using! h

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.pair_frame_exists_eq_pow_smul
#print axioms AlgebraicGeometry.Scheme.Modules.pair_frame_exists_pow_smul_eq_zero_of_basicOpen
