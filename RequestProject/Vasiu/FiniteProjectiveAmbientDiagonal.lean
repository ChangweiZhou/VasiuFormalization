import RequestProject.Vasiu.ProjectiveClosedImmersionProduct
import RequestProject.Vasiu.PolynomialProjectiveUnitSection
import Mathlib.Data.Fintype.Option

/-! The actual finite proper ambient construction, retaining a produced
closed projective embedding throughout its SAME empty/option fiber-product
induction. All diagonal and coordinate projection readbacks are retained. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] {T : Scheme.{u}} (t : T ⟶ Spec (.of R))

private abbrev FiniteProjectiveAmbientStatement (ι : Type v) : Prop :=
  ∀ (Z : ι → Scheme.{u}) (q : ∀ i, Z i ⟶ Spec (.of R)) (a : ∀ i, T ⟶ Z i)
    (κ : ι → Type) (_ : ∀ i, Fintype (κ i)) (_ : ∀ i, Nonempty (κ i))
    (c : ∀ i, Z i ⟶ Proj (MvPolynomial.homogeneousSubmodule (κ i) R)),
    (∀ i, IsProper (q i)) → (∀ i, a i ≫ q i = t) →
    (∀ i, IsClosedImmersion (c i)) →
    (∀ i, c i ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec (κ i) R = q i) →
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (.of R)) (d : T ⟶ P)
      (κP : Type) (_ : Fintype κP) (_ : Nonempty κP)
      (cP : P ⟶ Proj (MvPolynomial.homogeneousSubmodule κP R)),
      IsProper p ∧ IsClosedImmersion cP ∧
      cP ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec κP R = p ∧
      d ≫ p = t ∧ ∀ i, ∃ ρ : P ⟶ Z i, ρ ≫ q i = p ∧ d ≫ ρ = a i

private theorem finiteProjectiveAmbientStatement (ι : Type v) [Finite ι] :
    FiniteProjectiveAmbientStatement t ι := by
  apply Finite.induction_empty_option (P := FiniteProjectiveAmbientStatement t) ?_ ?_ ?_ ι
  · intro α β e ih Z q a κ hκ hne c hq ha hc hbase
    obtain ⟨P,p,d,κP,hκP,hneP,cP,hp,hcP,hcbase,hd,hρ⟩ := ih
      (fun i => Z (e i)) (fun i => q (e i)) (fun i => a (e i))
      (fun i => κ (e i)) (fun i => hκ (e i)) (fun i => hne (e i))
      (fun i => c (e i)) (fun i => hq (e i)) (fun i => ha (e i))
      (fun i => hc (e i)) (fun i => hbase (e i))
    refine ⟨P,p,d,κP,hκP,hneP,cP,hp,hcP,hcbase,hd,?_⟩
    intro i
    obtain ⟨k,rfl⟩ := e.surjective i
    exact hρ k
  · intro Z q a κ hκ hne c hq ha hc hbase
    refine ⟨Spec (.of R),𝟙 _,t,Unit,inferInstance,inferInstance,
      polynomialProjectiveUnitSection R,inferInstance,inferInstance,
      polynomialProjectiveUnitSection_structure R,by simp,?_⟩
    intro i
    exact PEmpty.elim i
  · intro α hα ih Z q a κ hκ hne c hq ha hc hbase
    obtain ⟨P,p,d,κP,hκP,hneP,cP,hp,hcP,hcbase,hd,hρ⟩ := ih
      (fun i => Z (some i)) (fun i => q (some i)) (fun i => a (some i))
      (fun i => κ (some i)) (fun i => hκ (some i)) (fun i => hne (some i))
      (fun i => c (some i)) (fun i => hq (some i)) (fun i => ha (some i))
      (fun i => hc (some i)) (fun i => hbase (some i))
    letI : Fintype κP := hκP
    letI : Nonempty κP := hneP
    letI : Fintype (κ none) := hκ none
    letI : Nonempty (κ none) := hne none
    letI : IsProper p := hp
    letI : IsProper (q none) := hq none
    letI : IsClosedImmersion cP := hcP
    letI : IsClosedImmersion (c none) := hc none
    let d' : T ⟶ pullback p (q none) := pullback.lift d (a none) (hd.trans (ha none).symm)
    refine ⟨pullback p (q none),pullback.fst p (q none) ≫ p,d',κP × κ none,
      inferInstance,inferInstance,
      projectiveClosedEmbeddingProduct p (q none) cP (c none) hcbase (hbase none),
      inferInstance,inferInstance,
      projectiveClosedEmbeddingProduct_structure p (q none) cP (c none) hcbase (hbase none),?_,?_⟩
    · simpa [d',Category.assoc] using! hd
    · intro i
      cases i with
      | none => exact ⟨pullback.snd p (q none),pullback.condition.symm,by simp [d']⟩
      | some i =>
        obtain ⟨ρ,hρq,hdρ⟩ := hρ i
        refine ⟨pullback.fst p (q none) ≫ ρ,?_,?_⟩
        · simpa only [Category.assoc,hρq]
        · simpa [d',Category.assoc] using! hdρ

theorem exists_finite_projective_ambient_diagonal {ι : Type v} [Finite ι]
    (Z : ι → Scheme.{u}) (q : ∀ i, Z i ⟶ Spec (.of R)) (a : ∀ i, T ⟶ Z i)
    (κ : ι → Type) [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (c : ∀ i, Z i ⟶ Proj (MvPolynomial.homogeneousSubmodule (κ i) R))
    (hq : ∀ i, IsProper (q i)) (ha : ∀ i, a i ≫ q i = t)
    (hc : ∀ i, IsClosedImmersion (c i))
    (hbase : ∀ i, c i ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec (κ i) R = q i) :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (.of R)) (d : T ⟶ P) (ρ : ∀ i, P ⟶ Z i)
      (κP : Type) (_ : Fintype κP) (_ : Nonempty κP)
      (cP : P ⟶ Proj (MvPolynomial.homogeneousSubmodule κP R)),
      IsProper p ∧ IsClosedImmersion cP ∧
      cP ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec κP R = p ∧
      d ≫ p = t ∧ ∀ i, ρ i ≫ q i = p ∧ d ≫ ρ i = a i := by
  classical
  obtain ⟨P,p,d,κP,hκP,hneP,cP,hp,hcP,hcbase,hd,hρ⟩ :=
    finiteProjectiveAmbientStatement t ι Z q a κ (fun _ => inferInstance)
      (fun _ => inferInstance) c hq ha hc hbase
  choose ρ hρq hdρ using hρ
  exact ⟨P,p,d,ρ,κP,hκP,hneP,cP,hp,hcP,hcbase,hd,fun i => ⟨hρq i,hdρ i⟩⟩

end VasiuICM
#print axioms VasiuICM.exists_finite_projective_ambient_diagonal
