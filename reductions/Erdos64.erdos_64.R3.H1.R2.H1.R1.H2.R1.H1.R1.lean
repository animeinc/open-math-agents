import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1
import Mathlib

/-!
Four-way structural split of the unified order bound `H1` for `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1`:
- `H1`: Non-cubic graph with a degree `>= 4` vertex lying in a triangle (`23 <= |V|`).
- `H2`: Non-cubic graph with a degree `>= 4` vertex lying in no triangle (`23 <= |V|`).
- `H3`: Cubic graph with two adjacent triangles (`30 <= |V|`).
- `H4`: Cubic graph with an isolated triangle (`30 <= |V|`).

Credit: @animeinc
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ v0 : V, 4 ≤ G.degree v0 ∧ ∃ a b : V, G.Adj v0 a ∧ G.Adj v0 b ∧ G.Adj a b) →
    23 ≤ Fintype.card V

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ v0 : V, 4 ≤ G.degree v0 ∧ ∀ a b : V, G.Adj v0 a → G.Adj v0 b → ¬ G.Adj a b) →
    23 ≤ Fintype.card V

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x : V, G.degree x = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ a b c x y z : V,
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
      G.Adj a x ∧ x ≠ b ∧ x ≠ c) →
    30 ≤ Fintype.card V

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ x : V, G.degree x = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ a b c x y z : V,
      G.Adj a b → G.Adj b c → G.Adj c a →
      G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj a x → x = b ∨ x = c) →
    30 ≤ Fintype.card V

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1.H1 := by
  intro hH1 hH2 hH3 hH4 V G _ _ hmin hcyc
  constructor
  · rintro ⟨v0, hv4⟩
    by_cases ht : ∃ a b : V, G.Adj v0 a ∧ G.Adj v0 b ∧ G.Adj a b
    · exact hH1 V G hmin hcyc ⟨v0, hv4, ht⟩
    · push Not at ht
      exact hH2 V G hmin hcyc ⟨v0, hv4, ht⟩
  · intro hcub htri
    by_cases hadj : ∃ a b c x y z : V,
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
        G.Adj a x ∧ x ≠ b ∧ x ≠ c
    · exact hH3 V G hcub hcyc hadj
    · obtain ⟨a, b, t, hab, hat, htb⟩ := htri
      refine hH4 V G hcub hcyc ⟨a, b, t, hab, htb.symm, hat.symm⟩ ?_
      intro a' b' c' x' y' z' h1 h2 h3 h4 h5 h6 h7
      by_contra hnot
      push Not at hnot
      exact hadj ⟨a', b', c', x', y', z', h1, h2, h3, h4, h5, h6, h7, hnot.1, hnot.2⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1
