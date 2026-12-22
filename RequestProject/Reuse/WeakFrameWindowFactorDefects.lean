import RequestProject.Reuse.WeakFrameWindowCategory
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uR uP
variable (R : Type uR) [CommRing R] (I : Ideal R) (σ : R →+* R) (δ : I →ₛₗ[σ] R)
  (r : R) (X Y Z T : WeakFrameWindow.{uR,uP} R I σ δ)
theorem weakFrameWindowFactor_frobenius (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (a : X →ₗ[R] Y)
    (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (hb : ∀ y : Y, r • y = 0 → b.toLinearMap y = 0) (x : X) :
    b.toLinearMap (a (X.frobenius x)) = Z.frobenius (b.toLinearMap (a x)) := by
  have hfac (v : X) : r • a v = f.toLinearMap v := by
    have h := congrArg (fun m : X →ₗ[R] Y => m v) hfactor
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using! h
  have hdef : r • (a (X.frobenius x) - Y.frobenius (a x)) = 0 := by
    rw [smul_sub, hfac]
    apply sub_eq_zero.mpr
    calc
      f.toLinearMap (X.frobenius x) = Y.frobenius (f.toLinearMap x) := f.frobenius_comm x
      _ = Y.frobenius (r • a x) := congrArg Y.frobenius (hfac x).symm
      _ = r • Y.frobenius (a x) := by rw [Y.frobenius.map_smulₛₗ, hr]
  have heq : b.toLinearMap (a (X.frobenius x)) = b.toLinearMap (Y.frobenius (a x)) :=
    sub_eq_zero.mp (by simpa only [map_sub] using! hb _ hdef)
  exact heq.trans (b.frobenius_comm (a x))

theorem weakFrameWindowFactor_divided (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (a : X →ₗ[R] Y) (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (himage : ∀ y : Y, b.toLinearMap y ∈ Z.hodge) (hc : ∀ z : Z, r • z = 0 → c.toLinearMap z = 0) (q : X.hodge) :
    c.toLinearMap (b.toLinearMap (a (X.divided q))) =
      T.divided ⟨c.toLinearMap (b.toLinearMap (a (q : X))),
        c.preserves_hodge ⟨b.toLinearMap (a (q : X)), himage (a (q : X))⟩⟩ := by
  have hfac (v : X) : r • a v = f.toLinearMap v := by
    have h := congrArg (fun m : X →ₗ[R] Y => m v) hfactor
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using! h
  have hfacb (v : X) : r • b.toLinearMap (a v) = b.toLinearMap (f.toLinearMap v) := by
    rw [← b.toLinearMap.map_smul, hfac]
  let qd : Z.hodge := ⟨b.toLinearMap (a (q : X)), himage (a (q : X))⟩
  have hq : r • qd = (⟨b.toLinearMap (f.toLinearMap (q : X)),
      (f ≫ b).preserves_hodge q⟩ : Z.hodge) := by
    apply Subtype.ext
    exact hfacb (q : X)
  have hdef : r • (b.toLinearMap (a (X.divided q)) - Z.divided qd) = 0 := by
    rw [smul_sub, hfacb]
    apply sub_eq_zero.mpr
    calc
      b.toLinearMap (f.toLinearMap (X.divided q)) =
          Z.divided ⟨b.toLinearMap (f.toLinearMap (q : X)), (f ≫ b).preserves_hodge q⟩ :=
        (f ≫ b).divided_comm q
      _ = Z.divided (r • qd) := congrArg Z.divided hq.symm
      _ = r • Z.divided qd := by rw [Z.divided.map_smulₛₗ, hr]
  have heq : c.toLinearMap (b.toLinearMap (a (X.divided q))) = c.toLinearMap (Z.divided qd) :=
    sub_eq_zero.mp (by simpa only [map_sub] using! hc _ hdef)
  exact heq.trans (c.divided_comm qd)
end VasiuICM
set_option pp.universes true
#check @VasiuICM.weakFrameWindowFactor_frobenius
#print axioms VasiuICM.weakFrameWindowFactor_frobenius
#check @VasiuICM.weakFrameWindowFactor_divided
#print axioms VasiuICM.weakFrameWindowFactor_divided
