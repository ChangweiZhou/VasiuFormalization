import RequestProject.Reuse.AffineRingHomDescentFromMaximalLifts

/-! The over-ground version of coordinatewise affine descent. The original
structural algebra maps are preserved by injectivity, with no finite-type or
Noetherian-affine premise. -/
noncomputable section
namespace VasiuICM
variable (R A S B : Type*) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S] [Algebra R B]

theorem affineAlgHom_existsUnique_of_maximal_local_lifts
    (f : B →ₐ[R] S) (hinj : Function.Injective (algebraMap A S))
    (hlocal : ∀ (m : Ideal A) [m.IsMaximal],
      ∃ g : B →+* Localization.AtPrime m, ∀ b : B,
        affineLocalCoefficientMap A S m (g b) =
          LocalizedModule.mkLinearMap m.primeCompl S (f b)) :
    ∃! g : B →ₐ[R] A, (IsScalarTower.toAlgHom R A S).comp g = f := by
  obtain ⟨g,hg,huniq⟩ := affineRingHom_existsUnique_of_maximal_local_lifts A S
    f.toRingHom hinj hlocal
  have hscalar (r : R) : g (algebraMap R B r) = algebraMap R A r := by
    apply hinj
    calc
      algebraMap A S (g (algebraMap R B r)) = f (algebraMap R B r) :=
        DFunLike.congr_fun hg _
      _ = algebraMap R S r := f.commutes r
      _ = algebraMap A S (algebraMap R A r) := IsScalarTower.algebraMap_apply R A S r
  let G : B →ₐ[R] A := { g with commutes' := hscalar }
  refine ⟨G,?_,?_⟩
  · ext b
    exact DFunLike.congr_fun hg b
  · intro G' hG'
    have heq : G'.toRingHom = g := huniq G'.toRingHom (by
      ext b
      exact DFunLike.congr_fun hG' b)
    ext b
    exact DFunLike.congr_fun heq b
end VasiuICM
#print axioms VasiuICM.affineAlgHom_existsUnique_of_maximal_local_lifts
