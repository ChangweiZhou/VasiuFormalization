import RequestProject.Vasiu.GroupDifferentialPullbackEndpointsCore

/-! Exact unchanged declaration split from GroupDifferentialPullbackEndpoints
SHA256 de3dd2cb92b9021bc8c7e2396874dc2a62a9df640cfb4dd38b1893e52ec3da6d.
Only file boundaries/imports change; fixed per-file checking budget retained. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ModulePullbackCoherence
open Scheme.Modules
variable {X Y Z P Q : Scheme.{u}}

/-- Solving the square identity for its evaluated endpoint gives the
transport used in the original identity comparison. -/
theorem square_endpoint_transport (e : X ⟶ P) (t : P ⟶ Q)
    (h : X ⟶ Y) (d : Y ⟶ Q) (p : Q ⟶ Z) (q : P ⟶ Z)
    (a : Y ⟶ Z) (b : X ⟶ Z)
    (he : e ≫ t = h ≫ d) (ht : t ≫ p = q)
    (ha : d ≫ p = a) (hb : e ≫ q = b) (hab : h ≫ a = b)
    (M : Z.Modules) :
    ((pullback e).mapIso (endpoint t p q ht M)).symm ≪≫
      square e t h d he ((pullback p).obj M) ≪≫
      (pullback h).mapIso (endpoint d p a ha M) ≪≫ endpoint h a b hab M =
    endpoint e q b hb M := by
  have hs := congrArg
    (fun E => ((pullback e).mapIso (endpoint t p q ht M)).symm ≪≫ E)
    (square_endpoints e t h d p q a b he ht ha hb hab M)
  simpa only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans] using! hs.symm


end VasiuICM.ModulePullbackCoherence

#print axioms VasiuICM.ModulePullbackCoherence.square_endpoint_transport
