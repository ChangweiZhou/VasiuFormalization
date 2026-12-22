import RequestProject.Reuse.WeakFrameWindowFactorDefects
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uR uP
variable (R : Type uR) [CommRing R] (I : Ideal R) (σ : R →+* R) (δ : I →ₛₗ[σ] R)
  (r : R) (X Y Z T : WeakFrameWindow.{uR,uP} R I σ δ)
def weakFrameWindowFactorUpgrade (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (a : X →ₗ[R] Y) (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (himage : ∀ y : Y, b.toLinearMap y ∈ Z.hodge) (hb : ∀ y : Y, r • y = 0 → b.toLinearMap y = 0) (hc : ∀ z : Z, r • z = 0 → c.toLinearMap z = 0) : X ⟶ T := by
  exact {
    toLinearMap := c.toLinearMap.comp (b.toLinearMap.comp a)
    preserves_hodge := fun q => c.preserves_hodge ⟨b.toLinearMap (a (q : X)), himage (a (q : X))⟩
    frobenius_comm := fun x =>
      (congrArg c.toLinearMap (weakFrameWindowFactor_frobenius R I σ δ r X Y Z hr f b a hfactor hb x)).trans
        (c.frobenius_comm (b.toLinearMap (a x)))
    divided_comm := weakFrameWindowFactor_divided R I σ δ r X Y Z T hr f b c a hfactor himage hc }

theorem weakFrameWindowFactorUpgrade_linear (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (a : X →ₗ[R] Y) (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (himage : ∀ y : Y, b.toLinearMap y ∈ Z.hodge) (hb : ∀ y : Y, r • y = 0 → b.toLinearMap y = 0) (hc : ∀ z : Z, r • z = 0 → c.toLinearMap z = 0) :
    (weakFrameWindowFactorUpgrade R I σ δ r X Y Z T hr f b c a hfactor himage hb hc).toLinearMap = c.toLinearMap.comp (b.toLinearMap.comp a) := by
  rfl

theorem weakFrameWindowFactorUpgrade_scalar_factor (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (a : X →ₗ[R] Y) (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (himage : ∀ y : Y, b.toLinearMap y ∈ Z.hodge) (hb : ∀ y : Y, r • y = 0 → b.toLinearMap y = 0) (hc : ∀ z : Z, r • z = 0 → c.toLinearMap z = 0) :
    (r • (LinearMap.id : T →ₗ[R] T)).comp (weakFrameWindowFactorUpgrade R I σ δ r X Y Z T hr f b c a hfactor himage hb hc).toLinearMap =
      (f ≫ b ≫ c).toLinearMap := by
  have hfac (v : X) : r • a v = f.toLinearMap v := by
    have h := congrArg (fun m : X →ₗ[R] Y => m v) hfactor
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using! h
  apply LinearMap.ext
  intro x
  change r • c.toLinearMap (b.toLinearMap (a x)) = c.toLinearMap (b.toLinearMap (f.toLinearMap x))
  rw [← c.toLinearMap.map_smul, ← b.toLinearMap.map_smul, hfac]
end VasiuICM
set_option pp.universes true
#check @VasiuICM.weakFrameWindowFactorUpgrade
#print axioms VasiuICM.weakFrameWindowFactorUpgrade
#check @VasiuICM.weakFrameWindowFactorUpgrade_linear
#print axioms VasiuICM.weakFrameWindowFactorUpgrade_linear
#check @VasiuICM.weakFrameWindowFactorUpgrade_scalar_factor
#print axioms VasiuICM.weakFrameWindowFactorUpgrade_scalar_factor
