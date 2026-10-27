import RequestProject.Vasiu.NoetherImageEquiv
import RequestProject.Vasiu.RegularDiagonalQuotientAnnihilator

/-! Quotient-coordinate transport factored over abstract rings, so concrete
prime-localization instances need not be unfolded inside the calculation. -/
noncomputable section
namespace VasiuICM
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

theorem noetherImage_quotient_change
    (μR : R →+* T) (μS : S →+* T) (r t a : R)
    (ht : μR t = 0) (hra : r = t*a)
    (E : R ⧸ Ideal.span {r} ≃+* S)
    {ψ : R ⧸ Ideal.span {r} →+* T}
    (hE : μS.comp E.toRingHom = ψ)
    (hψ : ∀ x : R, ψ (Ideal.Quotient.mk (Ideal.span {r}) x) = μR x) :
    noetherDiagonalImage μS =
      noetherDiagonalImage (regularDiagonalQuotientMap μR t a ht) := by
  have hJ : Ideal.span ({t*a} : Set R) = Ideal.span {r} :=
    congrArg (fun x : R => Ideal.span {x}) hra.symm
  let E' : R ⧸ Ideal.span {t*a} ≃+* S :=
    (Ideal.quotEquivOfEq hJ).trans E
  have hE' : μS.comp E'.toRingHom = regularDiagonalQuotientMap μR t a ht := by
    apply RingHom.ext
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    change μS (E (Ideal.Quotient.mk (Ideal.span {r}) x)) = μR x
    exact (RingHom.congr_fun hE (Ideal.Quotient.mk (Ideal.span {r}) x)).trans (hψ x)
  have htransport := noetherDiagonalImage_comp_equiv E' μS
  rw [hE'] at htransport
  exact htransport.symm

end VasiuICM
#print axioms VasiuICM.noetherImage_quotient_change

