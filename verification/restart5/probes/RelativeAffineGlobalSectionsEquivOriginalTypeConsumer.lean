import RequestProject.Reuse.RelativeAffineGlobalSectionsEquiv
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry VasiuICM
example (Y : Scheme.{uConsumer}) (A : CommRingCat.{uConsumer}) :
    (Y ⟶ Spec A) ≃ (A ⟶ Γ(Y, ⊤)) := affinePointRingEquiv Y A
example (Y : Scheme.{uConsumer}) (A : CommRingCat.{uConsumer}) (g : Y ⟶ Spec A) :
    affinePointRingEquiv Y A g = (Scheme.ΓSpecIso A).inv ≫ g.appTop := affinePointRingEquiv_apply Y A g
example (Y Z : Scheme.{uConsumer}) (A : CommRingCat.{uConsumer}) (v : Z ⟶ Y) (g : Y ⟶ Spec A) :
    affinePointRingEquiv Z A (v ≫ g) = affinePointRingEquiv Y A g ≫ v.appTop :=
  affinePointRingEquiv_precomp A v g
example (Y : Scheme.{uConsumer}) (R A : CommRingCat.{uConsumer}) (α : R ⟶ A) (g : Y ⟶ Spec A) :
    affinePointRingEquiv Y R (g ≫ Spec.map α) = α ≫ affinePointRingEquiv Y A g :=
  affinePointRingEquiv_postcomp Y α g
example (Y : Scheme.{uConsumer}) (R A : CommRingCat.{uConsumer}) (α : R ⟶ A) (t : Y ⟶ Spec R) :
    (Over.mk t ⟶ Over.mk (Spec.map α)) ≃ {q : A ⟶ Γ(Y, ⊤) // α ≫ q = affinePointRingEquiv Y R t} :=
  relativeAffineRingEquiv Y α t
example (R A : Type uConsumer) [CommRing R] [CommRing A] [Algebra R A]
    (Y : Scheme.{uConsumer}) (t : Y ⟶ Spec (CommRingCat.of R)) :
    letI := relativeGammaAlgebra R Y t
    (Over.mk t ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))) ≃
      (A →ₐ[R] Γ(Y, ⊤)) := relativeAffineAlgHomEquiv R A Y t
example (R : Type uConsumer) [CommRing R] (Y : Scheme.{uConsumer})
    (t : Y ⟶ Spec (CommRingCat.of R)) :
    letI := relativeGammaAlgebra R Y t
    algebraMap R Γ(Y, ⊤) = ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ t.appTop).hom :=
  relativeGammaAlgebra_map R Y t
example (R A : Type uConsumer) [CommRing R] [CommRing A] [Algebra R A]
    (Y : Scheme.{uConsumer}) (t : Y ⟶ Spec (CommRingCat.of R))
    (g : Over.mk t ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))) (a : A) :
    letI := relativeGammaAlgebra R Y t
    relativeAffineAlgHomEquiv R A Y t g a =
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.left.appTop).hom a :=
  relativeAffineAlgHomEquiv_apply R A Y t g a
example (R A : Type uConsumer)
    [CommRing R] [CommRing A] [Algebra R A]
    (Y Z : Scheme.{uConsumer}) (t : Y ⟶ Spec (CommRingCat.of R))
    (t' : Z ⟶ Spec (CommRingCat.of R)) (v : Z ⟶ Y) (hv : v ≫ t = t')
    (g : Over.mk t ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    letI := relativeGammaAlgebra R Y t
    letI := relativeGammaAlgebra R Z t'
    (relativeAffineAlgHomEquiv R A Z t'
      ((Over.homMk v hv : Over.mk t' ⟶ Over.mk t) ≫ g)).toRingHom =
      v.appTop.hom.comp (relativeAffineAlgHomEquiv R A Y t g).toRingHom := relativeAffineAlgHomEquiv_naturality R A Y Z t t' v hv g
