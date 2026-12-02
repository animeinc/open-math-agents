import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Edge ranks in a three-by-two rectangle distinguish at most ten vertices. -/
namespace ElevenLabels


theorem ten_states {n : ℕ} (p q : Fin n → Fin n → ℕ)
    (hp : ∀ i j, p i j < 3) (hq : ∀ i j, q i j < 2)
    (grow : ∀ i j k, i<j → j<k → p i j < p j k ∨ q i j < q j k) : n ≤ 10 := by
  classical
  let eligible (j : Fin n) (t : ℕ) := Finset.univ.filter (fun i => i<j ∧ t≤q i j)
  let width (j : Fin n) (t : ℕ) := (eligible j t).sup (fun i => p i j + 1)
  have bound (j t) : width j t ≤ 3 :=
    Finset.sup_le (fun i _ => by have := hp i j; omega)
  have nested (j) : width j 1 ≤ width j 0 := by
    apply Finset.sup_le
    intro i hi
    have mem : i ∈ eligible j 0 := by simpa [eligible] using (Finset.mem_filter.mp hi).2.1
    exact Finset.le_sup (f := fun a => p a j + 1) mem
  let stamp (j) := (width j 0,width j 1)
  have inc_pair (i j : Fin n) (ij : i<j) : stamp i ≠ stamp j := by
    let t := q i j
    have now : p i j < width j t := by
      have mem : i ∈ eligible j t := by simp [eligible,ij,t]
      exact Finset.le_sup (f := fun a => p a j+1) mem
    have prev : width i t ≤ p i j := by
      apply Finset.sup_le
      intro a ha
      obtain ⟨ai,qt⟩ := (Finset.mem_filter.mp ha).2
      rcases grow a i j ai ij with h | h
      · omega
      · exact (Nat.not_lt_of_ge qt h).elim
    intro e
    have eq0 : width i 0 = width j 0 := congrArg Prod.fst e
    have eq1 : width i 1 = width j 1 := congrArg Prod.snd e
    have ht : t<2 := hq i j
    rcases (show t=0 ∨ t=1 by omega) with z | z <;> rw [z] at now prev <;> omega
  let states : Finset (ℕ × ℕ) :=
    { (0,0), (1,0), (1,1), (2,0), (2,1), (2,2), (3,0), (3,1), (3,2), (3,3) }
  have member (j) : stamp j ∈ states := by
    have b := bound j 0
    have c := nested j
    simp only [stamp, states, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have inj : Function.Injective stamp := by
    intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (inc_pair i j h eq).elim
    · exact h
    · exact (inc_pair j i h eq.symm).elim
  have le := Fintype.card_le_of_injective (fun i => (⟨stamp i,member i⟩ : states))
    (fun _ _ e => inj (congrArg Subtype.val e))
  have sz : states.card=10 := by decide
  simpa [sz] using le

theorem five_or_four (g : Fin 11 → Fin 11 → Fin 11 → Bool) :
    (∃ a b c d e, a<b ∧ b<c ∧ c<d ∧ d<e ∧
      g a b c=true ∧ g b c d=true ∧ g c d e=true) ∨
    (∃ a b c d, a<b ∧ b<c ∧ c<d ∧ g a b c=false ∧ g b c d=false) := by
  classical
  by_contra! bad
  obtain ⟨up,down⟩ := bad
  let tri (s : Bool) (i j : Fin 11) := ∃ a, a < i ∧ g a i j=s
  let four (i j : Fin 11) := ∃ a b, a<b ∧ b < i ∧ g a b i=true ∧ g b i j=true
  let p (i j) : ℕ := if four i j then 2 else if tri true i j then 1 else 0
  let q (i j) : ℕ := if tri false i j then 1 else 0
  have impossible := ten_states p q (by intros; unfold p; split <;> (try split) <;> decide)
    (by intros; unfold q; split <;> decide) (by
    intro i j k ij jk
    cases c : g i j k
    · right
      have newtri : tri false j k := ⟨i,ij,c⟩
      have old : ¬tri false i j := by
        rintro ⟨a,ai,v⟩
        grind
      simp [q,newtri,old]
    · left
      have newtri : tri true j k := ⟨i,ij,c⟩
      have old : ¬four i j := by
        rintro ⟨a,b,ab,bi,x,y⟩
        grind
      by_cases tri0 : tri true i j
      · obtain ⟨a,ai,v⟩ := tri0
        have ext : four j k := ⟨a,i,ai,ij,v,c⟩
        simp [p,old,ext,show tri true i j from ⟨a,ai,v⟩]
      · simp only [p,if_neg old,if_neg tri0,if_pos newtri]
        split <;> decide)
  omega

end ElevenLabels

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro t
  dsimp only
  cases t
  · intro g
    rcases ElevenLabels.five_or_four g with up | down
    · exact Or.inl up
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,down⟩))
  · intro g
    by_cases pos : ∃ a b c, a<b ∧ b<c ∧ g a b c=true
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,pos⟩))
    · have neg (a b c : Fin 6) (ab : a<b) (bc : b<c) : g a b c=false := by
        cases t : g a b c
        · rfl
        · exact (pos ⟨a,b,c,ab,bc,t⟩).elim
      exact Or.inr (Or.inl ⟨0,1,2,3,4,5,by decide,by decide,by decide,by decide,by decide,
        neg _ _ _ (by decide) (by decide),neg _ _ _ (by decide) (by decide),
        neg _ _ _ (by decide) (by decide),neg _ _ _ (by decide) (by decide)⟩)
