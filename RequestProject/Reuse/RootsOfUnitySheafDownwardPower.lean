import RequestProject.Reuse.RootsOfUnityPrimePowerSheafDiagram

/-! Epimorphism and native power readbacks for the stored prime-power sheaf downward arrows. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R]

private theorem rootsUnity_sheaf_power_of_literal_action (N m n : ℕ)
    [NeZero N] [NeZero m] [NeZero n] (hN : N = m * n) (hdiv : n ∣ N)
    (f : (rootsUnityCommGroupScheme R N).overObj ⟶ (rootsUnityCommGroupScheme R n).overObj)
    (hf : ∀ (Y : Over (Spec (CommRingCat.of R)))
      (a : Y ⟶ (rootsUnityCommGroupScheme R N).overObj),
      (rootsUnitySchemePointEquiv R n Y (a ≫ f)).val.val =
        (rootsUnitySchemePointEquiv R N Y a).val.val ^ m) :
    Epi ((rootsUnityLeftExactSheafification R).1.map f) ∧
      (rootsUnityLeftExactSheafification R).1.map f ≫
          (rootsUnityLeftExactSheafification R).1.map (rootsUnityInclusionOver R hdiv) =
        (𝟙 (rootsUnityCommGroupSheaf R N).X) ^ m := by
  subst N
  have h : f = rootsUnityPowerMapOver R m n := by
    apply (rootsUnitySchemePointEquiv R n ((rootsUnityCommGroupScheme R (m * n)).overObj)).injective
    apply rootsOfUnity.coe_injective
    dsimp only
    have hf' := hf ((rootsUnityCommGroupScheme R (m * n)).overObj) (𝟙 _)
    have hp := rootsUnityPowerMap_point_value R m n
      ((rootsUnityCommGroupScheme R (m * n)).overObj) (𝟙 _)
    simpa only [Category.id_comp] using! hf'.trans hp.symm
  subst f
  constructor
  · exact rootsUnityCommGroupSheafPower_underlying_epi R m n
  · let F := (rootsUnityLeftExactSheafification R).1
    letI : PreservesFiniteLimits F := (rootsUnityLeftExactSheafification R).2
    letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
    let G := rootsUnityOriginalCommGrp R (m * n)
    letI : GrpObj (F.obj G.X) := (rootsUnityCommGroupSheaf R (m * n)).grp
    change F.map (rootsUnityPowerMapOver R m n) ≫
      F.map (rootsUnityInclusionOver R (Nat.dvd_mul_left n m)) = (𝟙 _) ^ m
    rw [← F.map_comp, rootsUnityPowerMapOver_comp_inclusion]
    change F.map ((𝟙 G.X) ^ m) = (𝟙 _) ^ m
    have hpow : F.map ((𝟙 G.X) ^ m) = (F.map (𝟙 G.X)) ^ m :=
      map_pow (F.homMonoidHom (X := G.X) (M := G.X)) (𝟙 G.X) m
    have hid : F.map (𝟙 G.X) = 𝟙 (F.obj G.X) := F.map_id G.X
    have hidpow : (F.map (𝟙 G.X)) ^ m = (𝟙 (F.obj G.X)) ^ m :=
      congrArg (fun z : F.obj G.X ⟶ F.obj G.X => z ^ m) hid
    exact hpow.trans hidpow

/-- The unchanged underlying stored downward component is an epimorphism of sheaves. -/
theorem rootsUnityPrimePowerSheafDown_underlying_epi (p : ℕ) [NeZero p] (r : ℕ) :
    Epi ((CommGrp.forget _).map ((rootsUnityPrimePowerSheafDown R p).app r)) := by
  rw [rootsUnityPrimePowerSheafDown_app]
  exact (rootsUnity_sheaf_power_of_literal_action R (p ^ (r + 1)) p (p ^ r)
    (pow_succ' p r) (Nat.pow_dvd_pow p r.le_succ) (rootsUnityPrimePowerDown R p r)
    (rootsUnityPrimePowerDown_point_value R p r)).1

/-- The stored downward component is also epi in the actual internal-group category. -/
theorem rootsUnityPrimePowerSheafDown_epi (p : ℕ) [NeZero p] (r : ℕ) :
    Epi ((rootsUnityPrimePowerSheafDown R p).app r) := by
  letI := rootsUnityPrimePowerSheafDown_underlying_epi R p r
  exact (CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))).epi_of_epi_map
    inferInstance

/-- Downward map followed by the stored inclusion is the native pth-power endomorphism. -/
theorem rootsUnityPrimePowerSheafDown_comp_transition (p : ℕ) [NeZero p] (r : ℕ) :
    (CommGrp.forget _).map ((rootsUnityPrimePowerSheafDown R p).app r) ≫
        (CommGrp.forget _).map
          ((rootsUnityPrimePowerSheafDiagram R p).map (homOfLE r.le_succ)) =
      (𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + 1))).X) ^ p := by
  rw [rootsUnityPrimePowerSheafDown_app, rootsUnityPrimePowerSheafDiagram_map]
  exact (rootsUnity_sheaf_power_of_literal_action R (p ^ (r + 1)) p (p ^ r)
    (pow_succ' p r) (Nat.pow_dvd_pow p r.le_succ) (rootsUnityPrimePowerDown R p r)
    (rootsUnityPrimePowerDown_point_value R p r)).2
end VasiuICM
