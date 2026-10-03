import RequestProject.Vasiu.WeierstrassCubicTriplingMarkedFibrePushout

/-! # Coefficient transport of the actual monic marked-fibre presentation

This is the affine ring pushout needed for the second marking over the first
trisection extension. Its root map is the canonical AdjoinRoot map. It does
not assert a base-change theorem for arbitrary projective curve families.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open CategoryTheory Limits Polynomial TripleFormula
universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (f : A →+* B) (a1 a3 p : A)

theorem fibreXPolynomial_map :
    (fibreXPolynomial a1 a3 p).map f = fibreXPolynomial (f a1) (f a3) (f p) := by
  simp only [fibreXPolynomial, npoly, psi3, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_ofNat]

/-- The actual coefficient map sends the distinguished X root to the same X root. -/
def fibreCoefficientMap : AffineMarkedFibreRing a1 a3 p →+*
    AffineMarkedFibreRing (f a1) (f a3) (f p) :=
  AdjoinRoot.map f (fibreXPolynomial a1 a3 p)
    (fibreXPolynomial (f a1) (f a3) (f p)) (by rw [fibreXPolynomial_map])

@[simp] theorem fibreCoefficientMap_base (a : A) :
    fibreCoefficientMap f a1 a3 p (algebraMap A (AffineMarkedFibreRing a1 a3 p) a) =
      algebraMap B (AffineMarkedFibreRing (f a1) (f a3) (f p)) (f a) :=
  AdjoinRoot.map_of _ _ _ _ _

@[simp] theorem fibreCoefficientMap_root :
    fibreCoefficientMap f a1 a3 p (fibreRoot a1 a3 p) =
      fibreRoot (f a1) (f a3) (f p) := AdjoinRoot.map_root _ _ _ _

/-- The monic presentation is transported by its explicit ring universal property. -/
theorem fibreCoefficient_isPushout :
    IsPushout (CommRingCat.ofHom f)
      (CommRingCat.ofHom (algebraMap A (AffineMarkedFibreRing a1 a3 p)))
      (CommRingCat.ofHom (algebraMap B (AffineMarkedFibreRing (f a1) (f a3) (f p))))
      (CommRingCat.ofHom (fibreCoefficientMap f a1 a3 p)) := by
  let w : CommRingCat.ofHom f ≫
      CommRingCat.ofHom (algebraMap B (AffineMarkedFibreRing (f a1) (f a3) (f p))) =
      CommRingCat.ofHom (algebraMap A (AffineMarkedFibreRing a1 a3 p)) ≫
        CommRingCat.ofHom (fibreCoefficientMap f a1 a3 p) := by
    ext a
    exact (fibreCoefficientMap_base f a1 a3 p a).symm
  apply IsPushout.of_isColimit (c := PushoutCocone.mk _ _ w)
  apply PushoutCocone.isColimitAux'
  intro s
  have hw : s.inl.hom.comp f = s.inr.hom.comp (AdjoinRoot.of (fibreXPolynomial a1 a3 p)) :=
    congrArg CommRingCat.Hom.hom s.condition
  have hr : (fibreXPolynomial (f a1) (f a3) (f p)).eval₂ s.inl.hom
      (s.inr.hom (fibreRoot a1 a3 p)) = 0 := by
    rw [← fibreXPolynomial_map, Polynomial.eval₂_map, hw, ← Polynomial.hom_eval₂]
    change s.inr.hom ((fibreXPolynomial a1 a3 p).eval₂
      (AdjoinRoot.of (fibreXPolynomial a1 a3 p)) (AdjoinRoot.root (fibreXPolynomial a1 a3 p))) = 0
    rw [AdjoinRoot.eval₂_root, map_zero]
  let d : AffineMarkedFibreRing (f a1) (f a3) (f p) →+* s.pt :=
    AdjoinRoot.lift s.inl.hom (s.inr.hom (fibreRoot a1 a3 p)) hr
  have hd_base (b : B) : d (algebraMap B (AffineMarkedFibreRing (f a1) (f a3) (f p)) b) = s.inl b := AdjoinRoot.lift_of _
  have hd_root : d (fibreRoot (f a1) (f a3) (f p)) = s.inr (fibreRoot a1 a3 p) :=
    AdjoinRoot.lift_root _
  refine ⟨CommRingCat.ofHom d, ?_, ?_, ?_⟩
  · ext b
    exact hd_base b
  · apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      change d (fibreCoefficientMap f a1 a3 p (algebraMap A _ a)) = s.inr (algebraMap A _ a)
      rw [fibreCoefficientMap_base, hd_base]
      exact DFunLike.congr_fun hw a
    · change d (fibreCoefficientMap f a1 a3 p (fibreRoot a1 a3 p)) = s.inr (fibreRoot a1 a3 p)
      rw [fibreCoefficientMap_root, hd_root]
  · intro k hleft hright
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro b
      change k.hom (algebraMap B (AffineMarkedFibreRing (f a1) (f a3) (f p)) b) = d (algebraMap B (AffineMarkedFibreRing (f a1) (f a3) (f p)) b)
      rw [hd_base]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hleft) b
    · have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hright) (fibreRoot a1 a3 p)
      change k.hom (fibreCoefficientMap f a1 a3 p (fibreRoot a1 a3 p)) = _ at h
      rw [fibreCoefficientMap_root] at h
      change k.hom (fibreRoot (f a1) (f a3) (f p)) = d (fibreRoot (f a1) (f a3) (f p))
      rw [hd_root]
      exact h

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.fibreCoefficientMap_root
#print axioms VasiuICM.WeierstrassCubic.Tripling.fibreCoefficient_isPushout
