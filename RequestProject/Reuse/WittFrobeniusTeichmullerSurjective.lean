import RequestProject.Reuse.WittTeichmullerShiftDecomposition

noncomputable section
namespace VasiuICM
universe u
variable (p : ℕ) [Fact p.Prime] (A B : Type u) [CommRing A] [CommRing B]

theorem wittFrobenius_teichmuller_surjective (f : A →+* B) (hf : Function.Surjective f)
    (hp : IsRegular (p:A)) (b : B) :
    WittVector.frobenius (WittVector.teichmuller p b) = WittVector.teichmuller p (b^p) := by
  obtain ⟨a,rfl⟩ := hf b
  calc
    WittVector.frobenius (WittVector.teichmuller p (f a)) =
        WittVector.frobenius (WittVector.map f (WittVector.teichmuller p a)) := by
      rw [WittVector.map_teichmuller]
    _ = WittVector.map f (WittVector.frobenius (WittVector.teichmuller p a)) :=
      ((WittVector.frobenius_isPoly p).map f (WittVector.teichmuller p a)).symm
    _ = WittVector.teichmuller p ((f a)^p) := by
      rw [wittFrobenius_teichmuller_regular p A hp,WittVector.map_teichmuller,map_pow]
end VasiuICM
