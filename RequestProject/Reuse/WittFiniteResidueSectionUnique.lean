import RequestProject.Reuse.WittFiniteResidueSectionTeichUnique
import RequestProject.Reuse.WittTeichmullerLocalHomExt

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A k : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable [Field k] [Fintype k] [CharP k p] [PerfectRing k p]

theorem wittFiniteResidueSection_unique (hp : IsRegular (p : A)) (ρ : A →+* k)
    (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal A)
    (s t : WittVector p k →+* WittVector p A)
    (hs : (WittVector.map ρ).comp s = RingHom.id (WittVector p k))
    (ht : (WittVector.map ρ).comp t = RingHom.id (WittVector p k)) : s=t := by
  have hpm : (p:A) ∈ IsLocalRing.maximalIdeal A := by
    rw [← hker]
    change ρ (p:A) = 0
    simp
  apply RingHom.ext
  intro a
  apply wittGhost_injective_of_regular p A hp
  funext n
  have he := wittTeichmullerLocalHom_ext p k A hpm
    ((WittVector.ghostComponent n).comp s) ((WittVector.ghostComponent n).comp t)
    (fun b => congrArg (WittVector.ghostComponent n)
      (wittFiniteResidueSection_teich_unique p A k hp ρ hker s t hs ht b))
  exact RingHom.congr_fun he a

end VasiuICM
