import RequestProject.Reuse.NilpotentSplitTestMap

noncomputable section
namespace VasiuNilpotentSplitTest
universe uA uX uY
variable (A : Type uA) [CommRing A]
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]

abbrev productFst : Unitization A (X × Y) →+* Unitization A X :=
  map A (X × Y) X (NonUnitalAlgHom.fst A X Y)
abbrev productSnd : Unitization A (X × Y) →+* Unitization A Y :=
  map A (X × Y) Y (NonUnitalAlgHom.snd A X Y)

theorem product_joint_zero (z : Unitization A (X × Y))
    (hx : productFst A X Y z = 0) (hy : productSnd A X Y z = 0) : z = 0 := by
  apply Unitization.ext
  · have h := congrArg (fun x : Unitization _ _ => x.fst) hx
    simpa only [productFst, map_fst, Unitization.fst_zero] using! h
  · apply Prod.ext
    · have h := congrArg (fun x : Unitization _ _ => x.snd) hx
      simpa only [productFst, map_snd, NonUnitalAlgHom.fst_toFun, NonUnitalAlgHom.coe_mk, NonUnitalAlgHom.toDistribMulActionHom_eq_coe,
        Unitization.snd_zero, Prod.fst_zero] using! h
    · have h := congrArg (fun x : Unitization _ _ => x.snd) hy
      simpa only [productSnd, map_snd, NonUnitalAlgHom.snd_toFun, NonUnitalAlgHom.coe_mk, NonUnitalAlgHom.toDistribMulActionHom_eq_coe,
        Unitization.snd_zero, Prod.snd_zero] using! h

/-- The augmentation identity controls powers under every genuine algebra map. -/
theorem augmentation_power_image_le (φ : X →ₙₐ[A] Y) (n : ℕ) :
    Ideal.map (map A X Y φ) ((RingHom.ker (augmentation A X)) ^ n) ≤
      (RingHom.ker (augmentation A Y)) ^ n := by
  rw [Ideal.map_pow]
  apply pow_le_pow_left'
  rw [Ideal.map_le_iff_le_comap]
  intro z hz
  change augmentation A Y (map A X Y φ z) = 0
  change z.fst = 0 at hz
  exact (map_fst A X Y φ z).trans hz

/-- Genuine componentwise multiplication yields a nilpotent augmentation ideal.
Neither projection is assumed injective; they jointly detect zero. -/
theorem product_augmentation_pow_eq_bot (d e : ℕ)
    (hx : (RingHom.ker (augmentation A X)) ^ d = ⊥)
    (hy : (RingHom.ker (augmentation A Y)) ^ e = ⊥) :
    (RingHom.ker (augmentation A (X × Y))) ^ (d + e) = ⊥ := by
  have hx' : (RingHom.ker (augmentation A X)) ^ (d + e) = ⊥ := by
    rw [pow_add, hx, Ideal.bot_mul]
  have hy' : (RingHom.ker (augmentation A Y)) ^ (d + e) = ⊥ := by
    rw [pow_add, hy, Ideal.mul_bot]
  apply le_antisymm _ bot_le
  intro z hz
  apply Ideal.mem_bot.mpr
  apply product_joint_zero A X Y z
  · apply Ideal.mem_bot.mp
    rw [← hx']
    exact augmentation_power_image_le A (X × Y) X (NonUnitalAlgHom.fst A X Y) (d+e)
      (Ideal.mem_map_of_mem _ hz)
  · apply Ideal.mem_bot.mp
    rw [← hy']
    exact augmentation_power_image_le A (X × Y) Y (NonUnitalAlgHom.snd A X Y) (d+e)
      (Ideal.mem_map_of_mem _ hz)
end VasiuNilpotentSplitTest
