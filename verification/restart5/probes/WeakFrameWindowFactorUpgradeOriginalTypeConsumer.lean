import RequestProject.Reuse.WeakFrameWindowFactorUpgrade
set_option pp.universes true
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uR uP
variable (R : Type uR) [CommRing R] (I : Ideal R) (σ : R →+* R) (δ : I →ₛₗ[σ] R)
  (r : R) (X Y Z T : WeakFrameWindow.{uR,uP} R I σ δ)
def consume_weakFrameWindowFactorUpgrade (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (a : X →ₗ[R] Y) (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (himage : ∀ y : Y, b.toLinearMap y ∈ Z.hodge) (hb : ∀ y : Y, r • y = 0 → b.toLinearMap y = 0) (hc : ∀ z : Z, r • z = 0 → c.toLinearMap z = 0) : X ⟶ T := weakFrameWindowFactorUpgrade R I σ δ r X Y Z T hr f b c a hfactor himage hb hc

def consume_weakFrameWindowFactorUpgrade_linear (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (a : X →ₗ[R] Y) (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (himage : ∀ y : Y, b.toLinearMap y ∈ Z.hodge) (hb : ∀ y : Y, r • y = 0 → b.toLinearMap y = 0) (hc : ∀ z : Z, r • z = 0 → c.toLinearMap z = 0) :
    (weakFrameWindowFactorUpgrade R I σ δ r X Y Z T hr f b c a hfactor himage hb hc).toLinearMap = c.toLinearMap.comp (b.toLinearMap.comp a) := weakFrameWindowFactorUpgrade_linear R I σ δ r X Y Z T hr f b c a hfactor himage hb hc

def consume_weakFrameWindowFactorUpgrade_scalar_factor (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (a : X →ₗ[R] Y) (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (himage : ∀ y : Y, b.toLinearMap y ∈ Z.hodge) (hb : ∀ y : Y, r • y = 0 → b.toLinearMap y = 0) (hc : ∀ z : Z, r • z = 0 → c.toLinearMap z = 0) :
    (r • (LinearMap.id : T →ₗ[R] T)).comp (weakFrameWindowFactorUpgrade R I σ δ r X Y Z T hr f b c a hfactor himage hb hc).toLinearMap =
      (f ≫ b ≫ c).toLinearMap := weakFrameWindowFactorUpgrade_scalar_factor R I σ δ r X Y Z T hr f b c a hfactor himage hb hc

def reconstruct_factor_upgrade (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (a : X →ₗ[R] Y) (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (himage : ∀ y : Y, b.toLinearMap y ∈ Z.hodge) (hb : ∀ y : Y, r • y = 0 → b.toLinearMap y = 0) (hc : ∀ z : Z, r • z = 0 → c.toLinearMap z = 0) : X ⟶ T := by
  exact {
    toLinearMap := c.toLinearMap.comp (b.toLinearMap.comp a)
    preserves_hodge := fun q => c.preserves_hodge ⟨b.toLinearMap (a (q : X)), himage (a (q : X))⟩
    frobenius_comm := fun x =>
      (congrArg c.toLinearMap (weakFrameWindowFactor_frobenius R I σ δ r X Y Z hr f b a hfactor hb x)).trans
        (c.frobenius_comm (b.toLinearMap (a x)))
    divided_comm := weakFrameWindowFactor_divided R I σ δ r X Y Z T hr f b c a hfactor himage hc }

theorem consume_factor_upgrade_body (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (a : X →ₗ[R] Y) (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (himage : ∀ y : Y, b.toLinearMap y ∈ Z.hodge) (hb : ∀ y : Y, r • y = 0 → b.toLinearMap y = 0) (hc : ∀ z : Z, r • z = 0 → c.toLinearMap z = 0) :
    weakFrameWindowFactorUpgrade R I σ δ r X Y Z T hr f b c a hfactor himage hb hc = ({
    toLinearMap := c.toLinearMap.comp (b.toLinearMap.comp a)
    preserves_hodge := fun q => c.preserves_hodge ⟨b.toLinearMap (a (q : X)), himage (a (q : X))⟩
    frobenius_comm := fun x =>
      (congrArg c.toLinearMap (weakFrameWindowFactor_frobenius R I σ δ r X Y Z hr f b a hfactor hb x)).trans
        (c.frobenius_comm (b.toLinearMap (a x)))
    divided_comm := weakFrameWindowFactor_divided R I σ δ r X Y Z T hr f b c a hfactor himage hc } : X ⟶ T) := by
  rfl

theorem consume_factor_upgrade_hodge (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (a : X →ₗ[R] Y) (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (himage : ∀ y : Y, b.toLinearMap y ∈ Z.hodge) (hb : ∀ y : Y, r • y = 0 → b.toLinearMap y = 0) (hc : ∀ z : Z, r • z = 0 → c.toLinearMap z = 0) (q : X.hodge) :
    c.toLinearMap (b.toLinearMap (a (q : X))) ∈ T.hodge :=
  (weakFrameWindowFactorUpgrade R I σ δ r X Y Z T hr f b c a hfactor himage hb hc).preserves_hodge q

theorem consume_factor_upgrade_frobenius (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (a : X →ₗ[R] Y) (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (himage : ∀ y : Y, b.toLinearMap y ∈ Z.hodge) (hb : ∀ y : Y, r • y = 0 → b.toLinearMap y = 0) (hc : ∀ z : Z, r • z = 0 → c.toLinearMap z = 0) (x : X) :
    c.toLinearMap (b.toLinearMap (a (X.frobenius x))) =
      T.frobenius (c.toLinearMap (b.toLinearMap (a x))) :=
  (weakFrameWindowFactorUpgrade R I σ δ r X Y Z T hr f b c a hfactor himage hb hc).frobenius_comm x

theorem consume_factor_upgrade_divided (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (a : X →ₗ[R] Y) (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (himage : ∀ y : Y, b.toLinearMap y ∈ Z.hodge) (hb : ∀ y : Y, r • y = 0 → b.toLinearMap y = 0) (hc : ∀ z : Z, r • z = 0 → c.toLinearMap z = 0) (q : X.hodge) :
    c.toLinearMap (b.toLinearMap (a (X.divided q))) =
      T.divided ⟨c.toLinearMap (b.toLinearMap (a (q : X))),
        (weakFrameWindowFactorUpgrade R I σ δ r X Y Z T hr f b c a hfactor himage hb hc).preserves_hodge q⟩ :=
  (weakFrameWindowFactorUpgrade R I σ δ r X Y Z T hr f b c a hfactor himage hb hc).divided_comm q
end VasiuICM
