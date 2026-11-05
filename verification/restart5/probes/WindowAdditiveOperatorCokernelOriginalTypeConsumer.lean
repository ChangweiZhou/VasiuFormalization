import RequestProject.Reuse.WindowAdditiveOperatorCokernel
noncomputable section
universe uA uP uP' uP''
namespace WindowAdditiveOriginalConsumer
open VasiuICM
variable {A : Type uA} [CommRing A] {σ : A →+* A}
variable {P : Type uP} [AddCommGroup P] [Module A P]
variable {P' : Type uP'} [AddCommGroup P'] [Module A P']
variable {P'' : Type uP''} [AddCommGroup P''] [Module A P'']

def consume_windowAdditiveDifferential (Q : Submodule A P) (D : Q →ₛₗ[σ] P) : Q →+ P :=
  VasiuICM.windowAdditiveDifferential Q D

theorem consume_windowAdditiveDifferential_apply (Q : Submodule A P) (D : Q →ₛₗ[σ] P) (q : Q) :
    windowAdditiveDifferential Q D q = D q - (q : P) :=
  VasiuICM.windowAdditiveDifferential_apply Q D q

def consume_windowAdditiveCokernel (Q : Submodule A P) (D : Q →ₛₗ[σ] P) : Type uP :=
  VasiuICM.windowAdditiveCokernel Q D

theorem consume_windowAdditiveDifferential_range_le
    (Q : Submodule A P) (D : Q →ₛₗ[σ] P)
    (Q' : Submodule A P') (D' : Q' →ₛₗ[σ] P')
    (f : P →ₗ[A] P') (fQ : Q →ₗ[A] Q')
    (hQ : ∀ q : Q, (fQ q : P') = f (q : P))
    (hD : ∀ q : Q, f (D q) = D' (fQ q)) :
    (windowAdditiveDifferential Q D).range ≤
      (windowAdditiveDifferential Q' D').range.comap f.toAddMonoidHom :=
  VasiuICM.windowAdditiveDifferential_range_le Q D Q' D' f fQ hQ hD

def consume_windowAdditiveCokernelMap
    (Q : Submodule A P) (D : Q →ₛₗ[σ] P)
    (Q' : Submodule A P') (D' : Q' →ₛₗ[σ] P')
    (f : P →ₗ[A] P') (fQ : Q →ₗ[A] Q')
    (hQ : ∀ q : Q, (fQ q : P') = f (q : P))
    (hD : ∀ q : Q, f (D q) = D' (fQ q)) :
    windowAdditiveCokernel Q D →+ windowAdditiveCokernel Q' D' :=
  VasiuICM.windowAdditiveCokernelMap Q D Q' D' f fQ hQ hD

theorem consume_windowAdditiveCokernelMap_mk
    (Q : Submodule A P) (D : Q →ₛₗ[σ] P)
    (Q' : Submodule A P') (D' : Q' →ₛₗ[σ] P')
    (f : P →ₗ[A] P') (fQ : Q →ₗ[A] Q')
    (hQ : ∀ q : Q, (fQ q : P') = f (q : P))
    (hD : ∀ q : Q, f (D q) = D' (fQ q)) (x : P) :
    windowAdditiveCokernelMap Q D Q' D' f fQ hQ hD
        (QuotientAddGroup.mk' (windowAdditiveDifferential Q D).range x) =
      QuotientAddGroup.mk' (windowAdditiveDifferential Q' D').range (f x) :=
  VasiuICM.windowAdditiveCokernelMap_mk Q D Q' D' f fQ hQ hD x

theorem consume_windowAdditiveCokernelMap_id (Q : Submodule A P) (D : Q →ₛₗ[σ] P) :
    windowAdditiveCokernelMap Q D Q D (LinearMap.id) (LinearMap.id)
      (fun _ => rfl) (fun _ => rfl) = AddMonoidHom.id (windowAdditiveCokernel Q D) :=
  VasiuICM.windowAdditiveCokernelMap_id Q D

theorem consume_windowAdditiveCokernelMap_comp
    (Q : Submodule A P) (D : Q →ₛₗ[σ] P)
    (Q' : Submodule A P') (D' : Q' →ₛₗ[σ] P')
    (Q'' : Submodule A P'') (D'' : Q'' →ₛₗ[σ] P'')
    (f : P →ₗ[A] P') (fQ : Q →ₗ[A] Q')
    (g : P' →ₗ[A] P'') (gQ : Q' →ₗ[A] Q'')
    (hQ : ∀ q : Q, (fQ q : P') = f (q : P))
    (hD : ∀ q : Q, f (D q) = D' (fQ q))
    (kQ : ∀ q : Q', (gQ q : P'') = g (q : P'))
    (kD : ∀ q : Q', g (D' q) = D'' (gQ q)) :
    (windowAdditiveCokernelMap Q' D' Q'' D'' g gQ kQ kD).comp
        (windowAdditiveCokernelMap Q D Q' D' f fQ hQ hD) =
      windowAdditiveCokernelMap Q D Q'' D'' (g.comp f) (gQ.comp fQ)
        (fun q => (kQ (fQ q)).trans (congrArg g (hQ q)))
        (fun q => (congrArg g (hD q)).trans (kD (fQ q))) :=
  VasiuICM.windowAdditiveCokernelMap_comp Q D Q' D' Q'' D'' f fQ g gQ hQ hD kQ kD

end WindowAdditiveOriginalConsumer
