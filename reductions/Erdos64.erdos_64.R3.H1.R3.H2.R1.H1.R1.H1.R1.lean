import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H1_R1
import Mathlib

/-!
Three-way girth split (`C5 => 32`, `C6 => 32`, `C7 => 38`, with girth `>= 9 => 46` via `W3Moore`)
closing `H1.R1.H1` (cubic triangle-free order bounds).

Credit: @animeinc
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H1_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → (¬ cycleGraph 3 ⊑ G) → (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) → cycleGraph 5 ⊑ G → 32 ≤ Fintype.card V

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → (¬ cycleGraph 3 ⊑ G) → (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) → (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) →
    cycleGraph 6 ⊑ G → 32 ≤ Fintype.card V

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → (¬ cycleGraph 3 ⊑ G) → (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) → (¬ cycleGraph 6 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) → cycleGraph 7 ⊑ G → 38 ≤ Fintype.card V

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H1_R1.H1 := by
  intro hCub5 hCub6 hCub7 V G _ _ hne hdeg htf hno4816
  have hnoC3 : ¬ cycleGraph 3 ⊑ G := by
    intro h; obtain ⟨copy⟩ := h
    exact htf (copy 0) (copy 1) (copy 2) (copy.toHom.map_adj (by decide))
      (copy.toHom.map_adj (by decide)) (copy.toHom.map_adj (by decide))
  have hnoC4 : ¬ cycleGraph 4 ⊑ G := fun h => by
    obtain ⟨v, c, hc, hl⟩ := W3PentFlat.walk_isCycle_of_cycleGraph (by omega) h
    exact (hno4816 v c hc).1 hl
  have hnoC8 : ¬ cycleGraph 8 ⊑ G := fun h => by
    obtain ⟨v, c, hc, hl⟩ := W3PentFlat.walk_isCycle_of_cycleGraph (by omega) h
    exact (hno4816 v c hc).2.1 hl
  have hnoC16 : ¬ cycleGraph 16 ⊑ G := fun h => by
    obtain ⟨v, c, hc, hl⟩ := W3PentFlat.walk_isCycle_of_cycleGraph (by omega) h
    exact (hno4816 v c hc).2.2 hl
  have h38 : (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 5 ∨ c.length = 6)) →
      38 ≤ Fintype.card V := by
    intro hno56
    have noC5 : ¬ cycleGraph 5 ⊑ G := fun h => by
      obtain ⟨v, c, hc, hl⟩ := W3PentFlat.walk_isCycle_of_cycleGraph (by omega) h
      exact hno56 ⟨v, c, hc, Or.inl hl⟩
    have noC6 : ¬ cycleGraph 6 ⊑ G := fun h => by
      obtain ⟨v, c, hc, hl⟩ := W3PentFlat.walk_isCycle_of_cycleGraph (by omega) h
      exact hno56 ⟨v, c, hc, Or.inr hl⟩
    by_cases hc7 : cycleGraph 7 ⊑ G
    · exact hCub7 V G hdeg hnoC3 hnoC4 noC5 noC6 hnoC8 hnoC16 hc7
    · have h46 := W3Moore.card_ge_46_of_girth9 G hne hdeg htf hnoC4 noC5 noC6 hc7 hnoC8
        (fun l h3 hnd hch hcl => W3PentFlat.cycle_of_ring G l h3 hnd hch hcl)
      omega
  refine ⟨?_, h38⟩
  by_cases hc5 : cycleGraph 5 ⊑ G
  · exact hCub5 V G hdeg hnoC3 hnoC4 hnoC8 hnoC16 hc5
  · by_cases hc6 : cycleGraph 6 ⊑ G
    · exact hCub6 V G hdeg hnoC3 hnoC4 hc5 hnoC8 hnoC16 hc6
    · have hno56 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 5 ∨ c.length = 6) := by
        rintro ⟨v, c, hc, h5 | h6⟩
        · exact hc5 (h5 ▸ W3PentFlat.cycleGraph_of_walk_isCycle hc)
        · exact hc6 (h6 ▸ W3PentFlat.cycleGraph_of_walk_isCycle hc)
      have := h38 hno56; omega

end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1_H1_R1_H1_R1
