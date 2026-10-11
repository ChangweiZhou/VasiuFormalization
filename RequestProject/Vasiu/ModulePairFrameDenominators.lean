import RequestProject.Vasiu.ModuleFrameBasicOpenClearing

/-! # A common denominator for two actual frame charts

Both local numerators are produced from the given section on the actual basic
open. The common exponent is obtained by multiplying the two local denominators.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

theorem sectionBasicOpen_restriction_le {T U : X.Opens} (hUT : U ≤ T) (f : Γ(X, T)) :
    X.basicOpen (X.presheaf.map (homOfLE hUT).op f) ≤ X.basicOpen f :=
  (X.basicOpen_res f (homOfLE hUT).op).trans_le inf_le_right

theorem pair_frame_exists_common_denominator
    (T U V : X.Opens) (hUT : U ≤ T) (hVT : V ≤ T)
    (ξ : Γ(M, U)) (hξ : IsFrameOn ξ U)
    (hU : IsCompact U.1) (hU' : IsQuasiSeparated U.1)
    (η : Γ(M, V)) (hη : IsFrameOn η V)
    (hV : IsCompact V.1) (hV' : IsQuasiSeparated V.1)
    (f : Γ(X, T)) (x : Γ(M, X.basicOpen f)) :
    ∃ (n : ℕ) (a : Γ(M, U)) (b : Γ(M, V)),
      M.presheaf.map
          (homOfLE (X.basicOpen_le (X.presheaf.map (homOfLE hUT).op f))).op a =
        (X.presheaf.map
          (homOfLE (X.basicOpen_le (X.presheaf.map (homOfLE hUT).op f))).op
          (X.presheaf.map (homOfLE hUT).op f)) ^ n •
          M.presheaf.map (homOfLE (sectionBasicOpen_restriction_le hUT f)).op x ∧
      M.presheaf.map
          (homOfLE (X.basicOpen_le (X.presheaf.map (homOfLE hVT).op f))).op b =
        (X.presheaf.map
          (homOfLE (X.basicOpen_le (X.presheaf.map (homOfLE hVT).op f))).op
          (X.presheaf.map (homOfLE hVT).op f)) ^ n •
          M.presheaf.map (homOfLE (sectionBasicOpen_restriction_le hVT f)).op x := by
  obtain ⟨m, a, ha⟩ := frame_exists_eq_pow_smul ξ hξ hU hU'
    (X.presheaf.map (homOfLE hUT).op f)
    (M.presheaf.map (homOfLE (sectionBasicOpen_restriction_le hUT f)).op x)
  obtain ⟨n, b, hb⟩ := frame_exists_eq_pow_smul η hη hV hV'
    (X.presheaf.map (homOfLE hVT).op f)
    (M.presheaf.map (homOfLE (sectionBasicOpen_restriction_le hVT f)).op x)
  refine ⟨m + n, (X.presheaf.map (homOfLE hUT).op f) ^ n • a,
    (X.presheaf.map (homOfLE hVT).op f) ^ m • b, ?_, ?_⟩
  · rw [M.map_smul, map_pow, ha, smul_smul, ← pow_add, Nat.add_comm n m]
  · rw [M.map_smul, map_pow, hb, smul_smul, ← pow_add]

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.pair_frame_exists_common_denominator
