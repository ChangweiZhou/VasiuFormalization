import RequestProject.Vasiu.IdealPowerCompatibleIdempotents
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] (a : Ideal R)
variable {X : Scheme.{u}} (p : X ⟶ Spec (.of R))

theorem idealPowerCompatibleIdempotents_ext
    (z w : ∀ n : ℕ, Γ(idealPowerFamily a p n,⊤))
    (hz : ∀ n, IsIdempotentElem (z n)) (hw : ∀ n, IsIdempotentElem (w n))
    (hzc : ∀ m n (h : m ≤ n), (idealPowerFamilyInclusion a p h).appTop.hom (z n) = z m)
    (hwc : ∀ m n (h : m ≤ n), (idealPowerFamilyInclusion a p h).appTop.hom (w n) = w m)
    (h0 : z 0 = w 0) : z = w := by
  funext n
  exact (idealPowerFamily_idempotent_unique_lift a p n (z 0) (hz 0)).unique
    ⟨hz n,hzc 0 n (Nat.zero_le n)⟩
    ⟨hw n,(hwc 0 n (Nat.zero_le n)).trans h0.symm⟩

end VasiuICM
#print axioms VasiuICM.idealPowerCompatibleIdempotents_ext
