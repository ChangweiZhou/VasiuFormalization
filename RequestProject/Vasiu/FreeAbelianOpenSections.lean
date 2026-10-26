/- Rebuilt from narrow durable donor source in ChangweiZhou/arithmetic-cohomology,
commit 03b36f2e8cb87677f89b0db236195dbfa1380832. Exact paths and Git blobs
are retained in the companion provenance JSON. Donor files have no separate
copyright header; no copyright attribution has been removed. -/
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! Free-abelian-open section representation; exact narrow donor extraction. -/
noncomputable section

universe w v u

namespace VasiuICM

open CategoryTheory Opposite Abelian

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}]

/-- The free abelian sheaf `ℤ[U]` on the representable presheaf `yoneda U`. -/
abbrev freeAbelianOpen (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}] (U : C) :
    Sheaf J AddCommGrpCat.{v} :=
  (presheafToSheaf J _).obj (yoneda.obj U ⋙ AddCommGrpCat.free)

/-- The tautological section `1_U ∈ ℤ[U](U)`. -/
def gen (U : C) : (freeAbelianOpen J U).val.obj (op U) :=
  (toSheafify J (yoneda.obj U ⋙ AddCommGrpCat.free)).app (op U) (FreeAbelianGroup.of (𝟙 U))

/-- `Hom(ℤ[U], F) ≃ F(U)`, the composite of the sheafification adjunction, `free ⊣ forget` and
the Yoneda lemma. -/
def freeAbelianOpenHomEquiv (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    (freeAbelianOpen J U ⟶ F) ≃ F.val.obj (op U) :=
  ((sheafificationAdjunction J _).homEquiv _ _).trans
    (((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _).trans yonedaEquiv)

lemma freeAbelianOpenHomEquiv_apply (U : C) (F : Sheaf J AddCommGrpCat.{v})
    (φ : freeAbelianOpen J U ⟶ F) : freeAbelianOpenHomEquiv U F φ = φ.val.app (op U) (gen U) := by
  simp [freeAbelianOpenHomEquiv, gen, yonedaEquiv]
  rfl

/-- `Hom(ℤ[U], F) ≃+ F(U)`, given by `φ ↦ φ(1_U)`. -/
def freeAbelianOpenHomAddEquiv (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    (freeAbelianOpen J U ⟶ F) ≃+ F.val.obj (op U) where
  toEquiv := freeAbelianOpenHomEquiv U F
  map_add' φ ψ := by
    simp only [Equiv.toFun_as_coe, freeAbelianOpenHomEquiv_apply]
    rfl

lemma freeAbelianOpenHomAddEquiv_apply (U : C) (F : Sheaf J AddCommGrpCat.{v})
    (φ : freeAbelianOpen J U ⟶ F) : freeAbelianOpenHomAddEquiv U F φ = φ.val.app (op U) (gen U) :=
  freeAbelianOpenHomEquiv_apply U F φ


end VasiuICM


#print axioms VasiuICM.freeAbelianOpenHomAddEquiv
#print axioms VasiuICM.freeAbelianOpenHomAddEquiv_apply
