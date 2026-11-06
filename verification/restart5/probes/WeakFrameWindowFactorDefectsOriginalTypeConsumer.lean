import RequestProject.Reuse.WeakFrameWindowFactorDefects
set_option pp.universes true
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uR uP
variable (R : Type uR) [CommRing R] (I : Ideal R) (σ : R →+* R) (δ : I →ₛₗ[σ] R)
  (r : R) (X Y Z T : WeakFrameWindow.{uR,uP} R I σ δ)
def consume_weakFrameWindowFactor_frobenius (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (a : X →ₗ[R] Y)
    (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (hb : ∀ y : Y, r • y = 0 → b.toLinearMap y = 0) (x : X) :
    b.toLinearMap (a (X.frobenius x)) = Z.frobenius (b.toLinearMap (a x)) := weakFrameWindowFactor_frobenius R I σ δ r X Y Z hr f b a hfactor hb x

def consume_weakFrameWindowFactor_divided (hr : σ r = r) (f : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (a : X →ₗ[R] Y) (hfactor : (r • (LinearMap.id : Y →ₗ[R] Y)).comp a = f.toLinearMap) (himage : ∀ y : Y, b.toLinearMap y ∈ Z.hodge) (hc : ∀ z : Z, r • z = 0 → c.toLinearMap z = 0) (q : X.hodge) :
    c.toLinearMap (b.toLinearMap (a (X.divided q))) =
      T.divided ⟨c.toLinearMap (b.toLinearMap (a (q : X))),
        c.preserves_hodge ⟨b.toLinearMap (a (q : X)), himage (a (q : X))⟩⟩ := weakFrameWindowFactor_divided R I σ δ r X Y Z T hr f b c a hfactor himage hc q

end VasiuICM
