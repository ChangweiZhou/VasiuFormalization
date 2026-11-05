import RequestProject.Reuse.IntrinsicTorsionMorphism
import RequestProject.Reuse.CommGroupSchemeKernelPrimePowerTorsion

/-! A bounded group-morphism kernel is already the kernel of its restriction at every larger torsion level. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}}

/-- The comparison uses the original bounded factor and the actual divisibility transition. -/
theorem boundedKernel_exists_torsionRestrictionIso
    (G H : CommGroupSchemeOver S)
    (f : G.overObj ⟶ H.overObj) [IsMonHom f]
    (h : H.overObj ⟶ G.overObj) [IsMonHom h]
    (p r k : ℕ) (hrk : r ≤ k) (hf : f ≫ h = G.mulByNOver (p ^ r)) :
    let fn := intrinsicTorsionHomOver G H f (p ^ k)
    letI : IsMonHom fn := intrinsicTorsionHomOver_isMonHom G H f (p ^ k)
    ∃ e : morphismKernelCarrier (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn ≅
        morphismKernelCarrier G H f,
      e.hom ≫ morphismKernelIncl G H f =
        morphismKernelIncl (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn ≫ G.torsionIncl (p ^ k) ∧
      e.hom ≫ morphismKernelStruct G H f =
        morphismKernelStruct (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn ∧
      e.inv ≫ morphismKernelIncl (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn =
        morphismKernelToPrimePowerTorsion G H f h p r hf ≫
          G.torsionInclusionOfDvd (Nat.pow_dvd_pow p hrk) ∧
      e.inv ≫ morphismKernelStruct (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn =
        morphismKernelStruct G H f := by
  dsimp only
  let fn := intrinsicTorsionHomOver G H f (p ^ k)
  letI : IsMonHom fn := intrinsicTorsionHomOver_isMonHom G H f (p ^ k)
  let i0 := morphismKernelIncl G H f
  let t0 := morphismKernelStruct G H f
  let i1 := morphismKernelIncl (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn
  let t1 := morphismKernelStruct (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn
  have hk0 : i0 ≫ f.left = t0 ≫ H.one := morphismKernelIncl_comp_map G H f
  have hk1 : i1 ≫ fn.left = t1 ≫ (H.torsion (p ^ k)).one :=
    morphismKernelIncl_comp_map _ _ fn
  have hnat : fn.left ≫ H.torsionIncl (p ^ k) = G.torsionIncl (p ^ k) ≫ f.left :=
    intrinsicTorsionHom_incl G H f (p ^ k)
  have hac : (i1 ≫ G.torsionIncl (p ^ k)) ≫ f.left = t1 ≫ H.one := by
    rw [Category.assoc, ← hnat, ← Category.assoc, hk1, Category.assoc,
      H.torsion_one_comp_torsionIncl]
  let a := pullback.lift (i1 ≫ G.torsionIncl (p ^ k)) t1 hac
  have hai : a ≫ i0 = i1 ≫ G.torsionIncl (p ^ k) := pullback.lift_fst _ _ _
  have hat : a ≫ t0 = t1 := pullback.lift_snd _ _ _
  let b0 := morphismKernelToPrimePowerTorsion G H f h p r hf ≫
    G.torsionInclusionOfDvd (Nat.pow_dvd_pow p hrk)
  have hb0 : b0 ≫ G.torsionIncl (p ^ k) = i0 := by
    dsimp only [b0]
    rw [Category.assoc, G.torsionInclusionOfDvd_incl,
      morphismKernelToPrimePowerTorsion_incl]
  have hbc : b0 ≫ fn.left = t0 ≫ (H.torsion (p ^ k)).one := by
    apply (cancel_mono (H.torsionIncl (p ^ k))).1
    rw [Category.assoc, hnat, ← Category.assoc, hb0, hk0,
      Category.assoc, H.torsion_one_comp_torsionIncl]
  let b := pullback.lift b0 t0 hbc
  have hbi : b ≫ i1 = b0 := pullback.lift_fst _ _ _
  have hbt : b ≫ t1 = t0 := pullback.lift_snd _ _ _
  have hab : a ≫ b = 𝟙 _ := by
    apply pullback.hom_ext
    · change (a ≫ b) ≫ i1 = (𝟙 _) ≫ i1
      rw [Category.assoc, hbi, Category.id_comp]
      apply (cancel_mono (G.torsionIncl (p ^ k))).1
      rw [Category.assoc, hb0, hai]
    · change (a ≫ b) ≫ t1 = (𝟙 _) ≫ t1
      rw [Category.assoc, hbt, hat, Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    apply pullback.hom_ext
    · change (b ≫ a) ≫ i0 = (𝟙 _) ≫ i0
      rw [Category.assoc, hai, ← Category.assoc, hbi, hb0, Category.id_comp]
    · change (b ≫ a) ≫ t0 = (𝟙 _) ≫ t0
      rw [Category.assoc, hat, hbt, Category.id_comp]
  exact ⟨⟨a, b, hab, hba⟩, hai, hat, hbi, hbt⟩
end VasiuICM.CommGroupSchemeOver
