import Mathlib

open Finset

def CliqueGluingStrongDominationLowerBound.IsStrongDominatingSet
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop :=
  ∀ x, x ∉ D → ∃ y ∈ D, G.Adj x y ∧ G.degree x ≤ G.degree y

noncomputable def CliqueGluingStrongDominationLowerBound.strongDominationNumber
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {k | ∃ D : Finset V,
    CliqueGluingStrongDominationLowerBound.IsStrongDominatingSet G D ∧ D.card = k}

noncomputable def CliqueGluingStrongDominationLowerBound.embedRight
    {r : ℕ} {V1 V2 : Type*} [DecidableEq V2] (A : Fin r ↪ V1) (B : Fin r ↪ V2)
    (w : V2) : (V1 ⊕ {w : V2 // w ∉ Set.range B}) :=
  if h : w ∈ Set.range B then .inl (A (B.invOfMemRange ⟨w, h⟩)) else .inr ⟨w, h⟩

noncomputable def CliqueGluingStrongDominationLowerBound.glue
    {r : ℕ} {V1 V2 : Type*} [DecidableEq V2] (G1 : SimpleGraph V1) (G2 : SimpleGraph V2)
    (A : Fin r ↪ V1) (B : Fin r ↪ V2) : SimpleGraph ((V1 ⊕ {w : V2 // w ∉ Set.range B})) :=
  SimpleGraph.fromRel fun p q =>
    (∃ a b, p = .inl a ∧ q = .inl b ∧ G1.Adj a b) ∨
      (∃ a b, p = CliqueGluingStrongDominationLowerBound.embedRight A B a ∧
        q = CliqueGluingStrongDominationLowerBound.embedRight A B b ∧ G2.Adj a b)

def CliqueGluingStrongDominationLowerBound.X
    {r : ℕ} {V1 : Type*} [Fintype V1] [DecidableEq V1] (G1 : SimpleGraph V1) [DecidableRel G1.Adj]
    (A : Fin r ↪ V1) (i : Fin r) : Finset V1 :=
  G1.neighborFinset (A i) \ univ.map A

def CliqueGluingStrongDominationLowerBound.sigmaXY
    {r : ℕ} {V1 V2 : Type*} [Fintype V1] [DecidableEq V1] [Fintype V2] [DecidableEq V2]
    (G1 : SimpleGraph V1) [DecidableRel G1.Adj] (G2 : SimpleGraph V2) [DecidableRel G2.Adj]
    (A : Fin r ↪ V1) (B : Fin r ↪ V2) : ℕ :=
  ∑ i, (CliqueGluingStrongDominationLowerBound.X G1 A i).card +
    ∑ i, (CliqueGluingStrongDominationLowerBound.X G2 B i).card

open Classical in
def target : Prop :=
  ∀ (r : ℕ), 2 ≤ r →
    ∀ (V1 V2 : Type) [Fintype V1] [DecidableEq V1] [Fintype V2] [DecidableEq V2]
      (G1 : SimpleGraph V1) (G2 : SimpleGraph V2) (A : Fin r ↪ V1) (B : Fin r ↪ V2),
      G1.Connected → G2.Connected → r + 1 ≤ Fintype.card V1 → r + 1 ≤ Fintype.card V2 →
      G1.IsClique (Set.range A) → G2.IsClique (Set.range B) →
      (CliqueGluingStrongDominationLowerBound.strongDominationNumber G1 : ℤ) +
          CliqueGluingStrongDominationLowerBound.strongDominationNumber G2 -
          1 - CliqueGluingStrongDominationLowerBound.sigmaXY G1 G2 A B ≤
        CliqueGluingStrongDominationLowerBound.strongDominationNumber
          (CliqueGluingStrongDominationLowerBound.glue G1 G2 A B)

def wishpool_target_prop : Prop := target
