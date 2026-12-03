import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3_H2_R1
import Mathlib

/-!
Four-way split of unified sharp order bound `H1` for `Erdos64.erdos_64.R3.H1.R3.H2.R1`:
- `H1`: Cubic triangle-free `32 <= |V|` (and girth `>= 7 => 38 <= |V|`).
- `H2`: Non-cubic triangle-free `25 <= |V|`.
- `H3`: Non-cubic general `23 <= |V|`.
- `H4`: Cubic with triangle `30 <= |V|`.

Credit: @animeinc
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V →
    (∀ v : V, G.degree v = 3) →
    (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    32 ≤ Fintype.card V ∧
      ((¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 5 ∨ c.length = 6)) →
        38 ≤ Fintype.card V)

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ v0 : V, 4 ≤ G.degree v0) →
    25 ≤ Fintype.card V

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ v0 : V, 4 ≤ G.degree v0) →
    23 ≤ Fintype.card V

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 3) →
    (∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    30 ≤ Fintype.card V

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1.H1 :=
  fun h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H1_R1
