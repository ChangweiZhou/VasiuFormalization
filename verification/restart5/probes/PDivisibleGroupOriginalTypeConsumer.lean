import RequestProject.Crystalline.PDivisibleGroup
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry VasiuICM
variable (S : Scheme.{uConsumer}) (p : ℕ)
example (stage : ℕ → CommGroupSchemeOver S)
    (finite : ∀ n, IsFiniteLocallyFreeMorphism (stage n).hom)
    (transition : ∀ n, (stage n).carrier ⟶ (stage (n+1)).carrier)
    (over : ∀ n, transition n ≫ (stage (n+1)).hom = (stage n).hom)
    (closed : ∀ n, IsClosedImmersion (transition n))
    (killed : ∀ n, (stage n).mulByN (p^n) = (stage n).hom ≫ (stage n).one)
    (e : ∀ n, (stage n).carrier ≅ (stage (n+1)).torsionCarrier (p^n))
    (he : ∀ n, (e n).hom ≫ (stage (n+1)).torsionIncl (p^n) = transition n) :
    PDivisibleGroup S p := ⟨stage, finite, transition, over, closed, killed, e, he⟩
example (G : PDivisibleGroup S p) : TorsionTowerData S := G.toTorsionTowerData
example (k : ℕ) : (CommGroupSchemeOver.trivial S).mulByN k = 𝟙 S := CommGroupSchemeOver.trivial_mulByN S k
example : (CommGroupSchemeOver.trivial S).one = 𝟙 S := CommGroupSchemeOver.trivial_one S
example (k : ℕ) : S ⟶ (CommGroupSchemeOver.trivial S).torsionCarrier k := PDivisibleGroup.trivialTorsionHom S k
example (k : ℕ) : S ≅ (CommGroupSchemeOver.trivial S).torsionCarrier k := PDivisibleGroup.trivialTorsionIso S k
example (k : ℕ) : (PDivisibleGroup.trivialTorsionIso S k).hom ≫ (CommGroupSchemeOver.trivial S).torsionStruct k = 𝟙 S := PDivisibleGroup.trivialTorsionIso_hom_comp_struct S k
example : PDivisibleGroup S p := PDivisibleGroup.trivial S p
