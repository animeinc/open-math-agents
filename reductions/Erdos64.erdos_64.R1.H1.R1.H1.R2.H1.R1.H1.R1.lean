import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1
import Mathlib

/-! Five-terminal pentagon reduction of Erdos64.erdos_64.R1.H1.R1.H1.R2.H1.R1.H1,
    splitting off the 16-cycle case and the small-order bound 32 <= |V|.
    Credit: @animeinc -/

-- === From PortFrameFlat.lean ===
/-! The five spokes of a pentagon in a cubic graph of girth at least five.
The ring construction is from the Erdős 64 reduction R4. -/

namespace W3PentFlat

open SimpleGraph Finset Function

theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i



variable {V : Type*} {G : SimpleGraph V}

private theorem noSquare (no4 : ¬cycleGraph 4 ⊑ G)
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (da : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d) : False := by
  apply no4
  apply cycle_of_ring G [a,b,c,d] (by simp)
  · simp [ab.ne,bc.ne,cd.ne,da.ne.symm,ac,bd]
  · simp [ab,bc,cd]
  · simpa using da

/-- Realize a prescribed pentagon as the rim of a cubic pentagon frame. -/
theorem exists_frame [Fintype V] [DecidableRel G.Adj] (copy : (cycleGraph 5).Copy G)
    (cubic : ∀ v, G.degree v = 3)
    (no3 : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ c p : Fin 5 → V, c = (copy : Fin 5 → V) ∧
      Injective c ∧ Injective p ∧ (∀ i j, c i ≠ p j) ∧
      (∀ i, G.Adj (c i) (c (i+1))) ∧ (∀ i, G.Adj (c i) (p i)) ∧
      ∀ i x, G.Adj (c i) x ↔ x = c (i-1) ∨ x = c (i+1) ∨ x = p i := by
  classical
  let c := (copy : Fin 5 → V)
  have cinj : Injective c := copy.injective
  have rim (i : Fin 5) : G.Adj (c i) (c (i+1)) := by
    have step : ∀ i : Fin 5, (cycleGraph 5).Adj i (i+1) := by decide
    exact copy.toHom.map_adj (step i)
  have prev (i : Fin 5) : G.Adj (c i) (c (i-1)) := by
    simpa only [sub_add_cancel] using (rim (i-1)).symm
  have near (i j : Fin 5) (h : (cycleGraph 5).Adj i j) : G.Adj (c i) (c j) :=
    copy.toHom.map_adj h
  have split : ∀ i j : Fin 5, i ≠ j → (cycleGraph 5).Adj i j ∨
      ∃ k, (cycleGraph 5).Adj i k ∧ (cycleGraph 5).Adj k j := by decide
  have direction : ∀ i j : Fin 5, (cycleGraph 5).Adj i j → j=i-1 ∨ j=i+1 := by decide
  have diff : ∀ i : Fin 5, i-1 ≠ i+1 := by decide
  have third (i : Fin 5) : ∃ x : V, G.Adj (c i) x ∧ x ≠ c (i-1) ∧ x ≠ c (i+1) := by
    have h : ({c (i-1),c (i+1)} : Finset V).card < (G.neighborFinset (c i)).card := by
      simp [cinj.ne (diff i), cubic]
    obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card h
    refine ⟨x, ?_⟩
    simpa [mem_neighborFinset, not_or] using And.intro hx hn
  choose p spoke hm hp using third
  have dis (i j : Fin 5) : c i ≠ p j := by
    intro he
    have adj := spoke j
    rw [← he] at adj
    rcases split j i (cinj.ne_iff.mp adj.ne) with hij | ⟨k,hjk,hki⟩
    · rcases direction j i hij with h | h
      · exact hm j (he ▸ congrArg c h)
      · exact hp j (he ▸ congrArg c h)
    · exact no3 _ _ _ adj (near _ _ hki).symm (near _ _ hjk).symm
  have pinj : Injective p := by
    intro i j he
    by_contra hn
    have h := spoke j
    rw [← he] at h
    rcases split i j hn with hij | ⟨k,hik,hkj⟩
    · exact no3 _ _ _ (near _ _ hij) h (spoke i).symm
    · exact noSquare no4 (near _ _ hik) (near _ _ hkj) h (spoke i).symm (cinj.ne hn) (dis k i)
  refine ⟨c,p,rfl,cinj,pinj,dis,rim,spoke,?_⟩
  intro i x
  have eq : {c (i-1), c (i+1), p i} = G.neighborFinset (c i) := by
    apply eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (G.mem_neighborFinset ..).2 (prev i)
      · exact (G.mem_neighborFinset ..).2 (rim i)
      · exact (G.mem_neighborFinset ..).2 (spoke i)
    · simp [cinj.ne (diff i), dis, cubic]
  rw [← G.mem_neighborFinset, ← eq]
  simp

/-- External edges run only between diagonally opposite spokes. -/
theorem port_diagonal {c p : Fin 5 → V} (disjoint : ∀ i j, c i ≠ p j)
    (rim : ∀ i, G.Adj (c i) (c (i+1))) (spoke : ∀ i, G.Adj (c i) (p i)) (no4 : ¬cycleGraph 4 ⊑ G) {i j : Fin 5}
    (h : G.Adj (p i) (p j)) : j=i+2 ∨ i=j+2 := by
  have forward (a b : Fin 5) (ab : G.Adj (p a) (p b)) (eq : b=a+1) : False := by
    subst b
    exact noSquare no4 (spoke a) ab (spoke _).symm (rim a).symm
      (disjoint _ _) (disjoint _ _).symm
  have index : ∀ a b : Fin 5, a ≠ b → b ≠ a+1 → a ≠ b+1 → b=a+2 ∨ a=b+2 := by decide
  exact index _ _ (fun e => h.ne (congrArg p e)) (forward i j h) (forward j i h.symm)


private theorem shared_octagon {c p : Fin 5 → V} (cinj : Injective c) (pinj : Injective p)
    (disjoint : ∀ i j, c i ≠ p j) (rim : ∀ i, G.Adj (c i) (c (i+1)))
    (spoke : ∀ i, G.Adj (c i) (p i))
    (e : G.Adj (p 0) (p 2)) (f : G.Adj (p 2) (p 4)) :
    cycleGraph 8 ⊑ G := by
  apply cycle_of_ring G [p 0,p 2,p 4,c 4,c 3,c 2,c 1,c 0] (by simp)
  · simp [pinj.eq_iff, cinj.eq_iff, fun i j => (disjoint i j).symm]
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨e,f,(spoke 4).symm,(rim 3).symm,(rim 2).symm,(rim 1).symm,
      (rim 0).symm⟩
  · exact fun _ => spoke 0

private theorem separate_octagon {c p : Fin 5 → V} (cinj : Injective c) (pinj : Injective p)
    (disjoint : ∀ i j, c i ≠ p j) (rim : ∀ i, G.Adj (c i) (c (i+1)))
    (spoke : ∀ i, G.Adj (c i) (p i))
    (e : G.Adj (p 0) (p 2)) (f : G.Adj (p 1) (p 3)) :
    cycleGraph 8 ⊑ G := by
  apply cycle_of_ring G [p 0,p 2,c 2,c 3,p 3,p 1,c 1,c 0] (by simp)
  · simp [pinj.eq_iff, cinj.eq_iff, disjoint, fun i j => (disjoint i j).symm]
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨e,(spoke 2).symm,rim 2,spoke 3,f.symm,(spoke 1).symm,
      (rim 0).symm⟩
  · exact fun _ => spoke 0

/-- At most one of the five possible diagonal edges among the exterior neighbors occurs. -/
theorem diagonal_unique {c p : Fin 5 → V} (cinj : Injective c) (pinj : Injective p)
    (disjoint : ∀ i j, c i ≠ p j) (rim : ∀ i, G.Adj (c i) (c (i+1)))
    (spoke : ∀ i, G.Adj (c i) (p i)) (no8 : ¬cycleGraph 8 ⊑ G)
    {a b : Fin 5} (ea : G.Adj (p a) (p (a+2)))
    (eb : G.Adj (p b) (p (b+2))) : a=b := by
  let E (x : Fin 5) := G.Adj (p x) (p (x+2))
  have cs (s : Fin 5) : Injective (fun i => c (s+i)) :=
    fun _ _ h => add_left_cancel (cinj h)
  have ps (s : Fin 5) : Injective (fun i => p (s+i)) :=
    fun _ _ h => add_left_cancel (pinj h)
  have rs (s i : Fin 5) : G.Adj (c (s+i)) (c (s+(i+1))) := by
    simpa [add_assoc] using rim (s+i)
  have skip1 (s : Fin 5) (hs : E s) (h : E (s+1)) : False := by
    apply no8 (separate_octagon (cs s) (ps s) (fun i j => disjoint (s+i) (s+j)) (rs s) (fun i => spoke (s+i)) ?_ ?_)
    · simpa [E] using hs
    · simpa [E,add_assoc] using h
  have skip2 (s : Fin 5) (hs : E s) (h : E (s+2)) : False := by
    apply no8 (shared_octagon (cs s) (ps s) (fun i j => disjoint (s+i) (s+j)) (rs s) (fun i => spoke (s+i)) ?_ ?_)
    · simpa [E] using hs
    · simpa [E,add_assoc] using h
  have split : ∀ a b : Fin 5, a=b ∨ b=a+1 ∨ a=b+1 ∨ b=a+2 ∨ a=b+2 := by decide
  rcases split a b with h | h | h | h | h
  · exact h
  · subst b; exact (skip1 a ea eb).elim
  · subst a; exact (skip1 b eb ea).elim
  · subst b; exact (skip2 a ea eb).elim
  · subst a; exact (skip2 b eb ea).elim

/-- All edges internal to the port set have the same unordered endpoints. -/
theorem port_edge_unique {c p : Fin 5 → V} (cinj : Injective c) (pinj : Injective p)
    (disjoint : ∀ i j, c i ≠ p j) (rim : ∀ i, G.Adj (c i) (c (i+1)))
    (spoke : ∀ i, G.Adj (c i) (p i)) (no4 : ¬cycleGraph 4 ⊑ G)
    (no8 : ¬cycleGraph 8 ⊑ G) {i j k l : Fin 5}
    (ij : G.Adj (p i) (p j)) (kl : G.Adj (p k) (p l)) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  rcases port_diagonal disjoint rim spoke no4 ij with h | h <;>
    rcases port_diagonal disjoint rim spoke no4 kl with h' | h'
  · subst j; subst l
    obtain rfl := diagonal_unique cinj pinj disjoint rim spoke no8 ij kl
    exact Or.inl ⟨rfl,rfl⟩
  · subst j; subst k
    obtain rfl := diagonal_unique cinj pinj disjoint rim spoke no8 ij kl.symm
    exact Or.inr ⟨rfl,rfl⟩
  · subst i; subst l
    obtain rfl := diagonal_unique cinj pinj disjoint rim spoke no8 ij.symm kl
    exact Or.inr ⟨rfl,rfl⟩
  · subst i; subst k
    obtain rfl := diagonal_unique cinj pinj disjoint rim spoke no8 ij.symm kl.symm
    exact Or.inl ⟨rfl,rfl⟩

theorem port_matching {c p : Fin 5 → V} (cinj : Injective c) (pinj : Injective p)
    (disjoint : ∀ i j, c i ≠ p j) (rim : ∀ i, G.Adj (c i) (c (i+1)))
    (spoke : ∀ i, G.Adj (c i) (p i)) (no4 : ¬cycleGraph 4 ⊑ G)
    (no8 : ¬cycleGraph 8 ⊑ G) {i j k : Fin 5}
    (ij : G.Adj (p i) (p j)) (ik : G.Adj (p i) (p k)) : j=k := by
  rcases port_edge_unique cinj pinj disjoint rim spoke no4 no8 ij ik with ⟨_, h⟩ | ⟨h,h'⟩
  · exact h
  · exact h'.trans h

end W3PentFlat

-- === From CoreDegree.lean ===
/-! Boundary and degrees after excising the five vertices of a cubic pentagon. -/

namespace W3PentFlat

open SimpleGraph Finset Function
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {c p : Fin 5 → V}

/-- Delete five distinct vertices. -/
theorem core_order [Fintype V] (hc : Injective c) :
    Fintype.card V = Fintype.card (↥(Set.range c)ᶜ) + 5 := by
  have heq := Fintype.card_congr (Equiv.ofInjective c hc)
  have hle := Fintype.card_le_of_injective _ hc
  rw [Fintype.card_fin] at heq hle
  rw [Fintype.card_compl_set, ← heq]
  omega

/-- Each crossing edge is the spoke of a unique rim vertex. -/
theorem core_boundary (dis : ∀ i j, c i ≠ p j)
    (neighbors : ∀ i x, G.Adj (c i) x ↔ x = c (i-1) ∨ x = c (i+1) ∨ x = p i) :
    let S := (Set.range c)ᶜ
    let t : Fin 5 → S := fun i => ⟨p i, fun ⟨k,hk⟩ => dis k i hk⟩
    ∀ (x : S) (y : V), y ∉ S → G.Adj x.val y → ∃ i, x = t i ∧ y = c i := by
  dsimp only
  intro x y hy hxy
  obtain ⟨i,rfl⟩ := Classical.not_not.mp hy
  rcases (neighbors i _).1 hxy.symm with h | h | h
  · exact (x.property ⟨i-1, h.symm⟩).elim
  · exact (x.property ⟨i+1, h.symm⟩).elim
  · exact ⟨i,Subtype.ext h,rfl⟩

/-- The five exterior endpoints lose exactly their single spoke. All other vertices
retain their full original degree. -/
theorem core_degrees [Fintype V] [DecidableRel G.Adj]
    (hp : Injective p) (dis : ∀ i j, c i ≠ p j)
    (cubic : ∀ v, G.degree v = 3)
    (spoke : ∀ i, G.Adj (c i) (p i))
    (neighbors : ∀ i x, G.Adj (c i) x ↔ x = c (i-1) ∨ x = c (i+1) ∨ x = p i) :
    let S := (Set.range c)ᶜ
    let t : Fin 5 → S := fun i => ⟨p i, fun ⟨k,hk⟩ => dis k i hk⟩
    let K := G.induce S
    (∀ i, K.degree (t i) = 2) ∧ (∀ x, (∀ i, x ≠ t i) → K.degree x = 3) := by
  let S : Set V := (Set.range c)ᶜ
  let t : Fin 5 → S := fun i => ⟨p i, fun ⟨k,hk⟩ => dis k i hk⟩
  let K := G.induce S
  change (∀ i, K.degree (t i) = 2) ∧ (∀ x, (∀ i, x ≠ t i) → K.degree x = 3)
  have cover := core_boundary dis neighbors
  change ∀ (x : S) (y : V), y ∉ S → G.Adj x.val y → ∃ i, x = t i ∧ y = c i at cover
  have tout (i : Fin 5) : c i ∉ S := fun h => h ⟨i,rfl⟩
  have tinj : Injective t := fun i j h => hp (congrArg Subtype.val h)
  constructor
  · intro i
    have eq : G.neighborFinset (p i) ∩ S.toFinset = (G.neighborFinset (p i)).erase (c i) := by
      ext y
      simp only [mem_inter, Set.mem_toFinset, mem_erase]
      constructor
      · rintro ⟨hy,hs⟩
        exact ⟨fun he => tout i (he ▸ hs),hy⟩
      · rintro ⟨hne,hy⟩
        refine ⟨hy,?_⟩
        by_contra h
        obtain ⟨j,hj,hyj⟩ := cover (t i) y h ((G.mem_neighborFinset ..).1 hy)
        exact hne (hyj.trans (congrArg c (tinj hj).symm))
    have h := congrArg Finset.card (G.map_neighborFinset_induce (t i))
    change _ = (G.neighborFinset (p i) ∩ S.toFinset).card at h
    rw [eq, Finset.card_erase_of_mem ((G.mem_neighborFinset ..).2 (spoke i).symm),
      Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, cubic] at h
    exact h
  · intro x hx
    have keep : G.neighborSet x.val ⊆ S := by
      intro y h
      by_contra h'
      obtain ⟨i,hi,_⟩ := cover x y h' h
      exact hx i hi
    exact (degree_induce_of_neighborSet_subset keep).trans (cubic x.val)

end W3PentFlat

-- === From ComponentsFlat.lean ===
namespace W3PentFlat

open SimpleGraph
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} {S : Set V}

private theorem component_has_crossing
    {p : Fin 5 → S} {c : Fin 5 → V}
    (cover : ∀ (x : S) (y : V), y ∉ S → G.Adj x y →
      ∃ i, x = p i ∧ y = c i) (outside : ∃ y, y ∉ S)
    {H : SimpleGraph V} (leG : H ≤ G) (conn : H.Connected)
    (C : (G.induce S).ConnectedComponent) :
    ∃ i, p i ∈ C.supp ∧ H.Adj (p i : V) (c i) := by
  obtain ⟨x,hx⟩ := C.nonempty_supp
  obtain ⟨y,hy⟩ := outside
  obtain ⟨w⟩ := conn.preconnected (x : V) y
  let T : Set V := Subtype.val '' C.supp
  have hxin : (x : V) ∈ T := ⟨x, hx, rfl⟩
  have hyout : y ∉ T := by
    rintro ⟨z, _, rfl⟩
    exact hy z.property
  obtain ⟨⟨⟨a,b⟩,hab⟩, _, ha, hb⟩ := w.exists_boundary_dart T hxin hyout
  obtain ⟨u,hu,rfl⟩ := ha
  have hbout : b ∉ S := by
    intro h
    have adj : (G.induce S).Adj u ⟨b,h⟩ := leG hab
    exact hb ⟨⟨b,h⟩, (C.mem_supp_congr_adj adj).mp hu, rfl⟩
  obtain ⟨i,rfl,rfl⟩ := cover u b hbout (leG hab)
  exact ⟨i,hu,hab⟩

/-- Every exterior component contains the endpoints of two different spokes.
No regularity or finiteness assumption is needed once the boundary is specified. -/
theorem two_ports_per_component
    {p : Fin 5 → S} {c : Fin 5 → V}
    (cover : ∀ (x : S) (y : V), y ∉ S → G.Adj x y →
      ∃ i, x = p i ∧ y = c i) (outside : ∃ y, y ∉ S)
    (conn : G.Connected) (unbridged : ∀ i, ¬G.IsBridge s((p i : V),c i))
    (C : (G.induce S).ConnectedComponent) :
    ∃ i j, i ≠ j ∧ p i ∈ C.supp ∧ p j ∈ C.supp := by
  obtain ⟨i,hi,_⟩ := component_has_crossing cover outside le_rfl conn C
  obtain ⟨j,hj,hadj⟩ := component_has_crossing cover outside (G.deleteEdges_le _)
    (conn.connected_delete_edge_of_not_isBridge (unbridged i)) C
  refine ⟨i,j,?_,hi,hj⟩
  rintro rfl
  simp at hadj

/-- Deleting any one exterior edge leaves every vertex joined to a terminal. -/
theorem reachable_port_after_edge_deletion
    {p : Fin 5 → S} {c : Fin 5 → V}
    (cover : ∀ (x : S) (y : V), y ∉ S → G.Adj x y →
      ∃ i, x = p i ∧ y = c i) (outside : ∃ y, y ∉ S)
    (conn : G.Connected) (unbridged : ∀ ⦃a b⦄, G.Adj a b → ¬G.IsBridge s(a,b))
    (e : Sym2 S) (x : S) :
    ∃ i, ((G.induce S).deleteEdges {e}).Reachable x (p i) := by
  induction e using Sym2.ind with
  | h a b =>
    let H := G.deleteEdges {s((a : V),(b : V))}
    have leG : H ≤ G := G.deleteEdges_le _
    have hconn : H.Connected := by
      by_cases ab : G.Adj (a : V) (b : V)
      · exact conn.connected_delete_edge_of_not_isBridge (unbridged ab)
      · have eq : H = G := deleteEdges_eq_self.mpr (by simpa using ab)
        exact eq.symm ▸ conn
    have hcover (v : S) (y : V) (hy : y ∉ S) (adj : H.Adj v y) :=
      cover v y hy (leG adj)
    obtain ⟨i,hi,_⟩ := component_has_crossing hcover outside le_rfl hconn
      ((H.induce S).connectedComponentMk x)
    have lift : H.induce S ≤ (G.induce S).deleteEdges {s(a,b)} := by
      intro v w adj
      obtain ⟨hv,ne⟩ := deleteEdges_adj.mp (show H.Adj (v : V) (w : V) from adj)
      refine deleteEdges_adj.mpr ⟨hv,?_⟩
      intro he
      apply ne
      exact congrArg (Sym2.map Subtype.val) (Set.mem_singleton_iff.mp he)
    exact ⟨i, (ConnectedComponent.exact hi).symm.mono lift⟩

/-- Five spokes form a single component or are distributed as two and three. -/
theorem exterior_components_classification [Finite V]
    {p : Fin 5 → S} {c : Fin 5 → V}
    (cover : ∀ (x : S) (y : V), y ∉ S → G.Adj x y →
      ∃ i, x = p i ∧ y = c i) (outside : ∃ y, y ∉ S)
    (conn : G.Connected) (unbridged : ∀ i, ¬G.IsBridge s((p i : V),c i)) :
    (G.induce S).Connected ∨
    ∃ C D : (G.induce S).ConnectedComponent, C ≠ D ∧
      (∀ K, K = C ∨ K = D) ∧ Nat.card {i // (G.induce S).connectedComponentMk (p i) = C} = 2 ∧
      Nat.card {i // (G.induce S).connectedComponentMk (p i) = D} = 3 := by
  classical
  let _ := Fintype.ofFinite ((G.induce S).ConnectedComponent)
  let portCount (C : (G.induce S).ConnectedComponent) :=
    (Finset.univ.filter fun i => (G.induce S).connectedComponentMk (p i) = C).card
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have lower (C : (G.induce S).ConnectedComponent) : 2 ≤ portCount C := by
    obtain ⟨i,j,hij,hi,hj⟩ := two_ports_per_component cover outside conn unbridged C
    apply Finset.one_lt_card_iff.mpr
    exact ⟨i,j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hij⟩
  have total : (∑ C : (G.induce S).ConnectedComponent, portCount C) = 5 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin 5)))
      (t := (Finset.univ : Finset (G.induce S).ConnectedComponent))
      (f := fun i => (G.induce S).connectedComponentMk (p i))
      (fun _ _ => Finset.mem_univ _)
    simpa [portCount] using h.symm
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset (G.induce S).ConnectedComponent))
    (fun K _ => lower K)
  rw [total] at bound
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at bound
  by_cases ss : Subsingleton (G.induce S).ConnectedComponent
  · have : Nonempty S := ⟨p 0⟩
    exact Or.inl ⟨fun u v => ConnectedComponent.exact (ss.elim _ _)⟩
  · right
    have : Nontrivial (G.induce S).ConnectedComponent := not_subsingleton_iff_nontrivial.mp ss
    have two := Fintype.one_lt_card (α := (G.induce S).ConnectedComponent)
    have cardTwo : (Finset.univ : Finset (G.induce S).ConnectedComponent).card = 2 := by
      rw [Finset.card_univ]
      omega
    obtain ⟨A,B,hab,all⟩ := Finset.card_eq_two.mp cardTwo
    have coverAB (K : (G.induce S).ConnectedComponent) : K = A ∨ K = B := by
      have h := Finset.mem_univ K
      rw [all] at h
      simpa using h
    rw [all] at total
    simp [hab] at total
    have hA := lower A
    have hB := lower B
    by_cases h : portCount A = 2
    · exact ⟨A,B,hab,coverAB,h,by change portCount B = 3; omega⟩
    · exact ⟨B,A,hab.symm,fun K => (coverAB K).symm,by change portCount B = 2; omega,
        by change portCount A = 3; omega⟩

end W3PentFlat

-- === From Linkage.lean ===
/-! Lifting one or two disjoint paths through an excised pentagon. -/

namespace W3Linkage
open SimpleGraph
variable {X V : Type*} {K : SimpleGraph X} {G : SimpleGraph V}

private theorem chain_join {l r : List V} {u v : V}
    (a : l.IsChain G.Adj) (b : r.IsChain G.Adj)
    (last : l.getLast? = some u) (first : r.head? = some v) (edge : G.Adj u v) :
    (l ++ r).IsChain G.Adj := by
  apply a.append b
  simpa [last,first] using edge

private theorem cut_disjoint (f : X → V) (c : Fin 5 → V)
    (sep : ∀ x i, f x ≠ c i) (l : List X) (r : List (Fin 5)) :
    (l.map f).Disjoint (r.map c) := by
  apply List.disjoint_iff_ne.mpr
  intro x hx y hy
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact sep u i

private theorem disjoint_images {A B : Type*} (f : A → B) (hf : Function.Injective f)
    {l r : List A} (h : l.Disjoint r) : (l.map f).Disjoint (r.map f) := by
  apply List.disjoint_iff_ne.mpr
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  exact fun e => List.disjoint_iff_ne.mp h u hu v hv (hf e)

private theorem block_properties (f : X → V) (c : Fin 5 → V) (t : Fin 5 → X)
    (finj : Function.Injective f) (cinj : Function.Injective c)
    (sep : ∀ x i, f x ≠ c i)
    (inside : ∀ ⦃x y⦄, K.Adj x y → G.Adj (f x) (f y))
    (rim : ∀ ⦃i j⦄, (cycleGraph 5).Adj i j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (f (t i)))
    (a : List (Fin 5)) (ha : a ≠ []) (da : a.Nodup) (ca : a.IsChain (cycleGraph 5).Adj)
    {x : X} (p : K.Walk x (t (a.head ha))) (hp : p.IsPath) :
    let l := p.support.map f ++ a.map c
    l.Nodup ∧ l.IsChain G.Adj ∧ l.head? = some (f x) ∧
      l.getLast? = some (c (a.getLast ha)) ∧ l.length = p.length + 1 + a.length := by
  dsimp only
  have dp := hp.support_nodup.map finj
  have dc := da.map cinj
  have cp : (p.support.map f).IsChain G.Adj :=
    (List.isChain_map f).mpr (p.isChain_adj_support.imp inside)
  have cc : (a.map c).IsChain G.Adj := (List.isChain_map c).mpr (ca.imp rim)
  have np : p.support.map f ≠ [] := by simp
  have nc : a.map c ≠ [] := by simpa using ha
  have pl : (p.support.map f).getLast? = some (f (t (a.head ha))) := by
    rw [List.getLast?_eq_some_getLast np,List.getLast_map,p.getLast_support]
  have ah : (a.map c).head? = some (c (a.head ha)) := by
    rw [List.head?_eq_some_head nc,List.head_map]
  refine ⟨List.nodup_append.mpr ⟨dp,dc,List.disjoint_iff_ne.mp (cut_disjoint f c sep _ _)⟩,
    chain_join cp cc pl ah (spoke _).symm, ?_, ?_, by simp [p.length_support]⟩
  · rw [List.head?_eq_some_head (by simp [np,nc]), List.head_append_of_ne_nil np,
      List.head_map,p.head_support]
  · rw [List.getLast?_eq_some_getLast (by simp [np,nc]), List.getLast_append_of_ne_nil _ nc,
      List.getLast_map]

theorem lift_one (f : X → V) (c : Fin 5 → V) (t : Fin 5 → X)
    (finj : Function.Injective f) (cinj : Function.Injective c)
    (sep : ∀ x i, f x ≠ c i)
    (inside : ∀ ⦃x y⦄, K.Adj x y → G.Adj (f x) (f y))
    (rim : ∀ ⦃i j⦄, (cycleGraph 5).Adj i j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (f (t i)))
    (a : List (Fin 5)) (ha : a ≠ []) (da : a.Nodup) (ca : a.IsChain (cycleGraph 5).Adj)
    (p : K.Walk (t (a.getLast ha)) (t (a.head ha))) (hp : p.IsPath)
    {n : ℕ} (size : p.length + 1 + a.length = n) (hn : 3 ≤ n) : cycleGraph n ⊑ G := by
  let l := p.support.map f ++ a.map c
  obtain ⟨nd,adj,hd,tl,len⟩ := block_properties f c t finj cinj sep inside rim spoke a ha da ca p hp
  change l.Nodup at nd
  change l.IsChain G.Adj at adj
  change l.head? = _ at hd
  change l.getLast? = _ at tl
  change l.length = _ at len
  have eq := len.trans size
  rw [← eq]
  apply W3PentFlat.cycle_of_ring G l (by omega) nd adj
  intro h
  rw [List.head?_eq_some_head h] at hd
  rw [List.getLast?_eq_some_getLast h] at tl
  rw [Option.some.inj hd, Option.some.inj tl]
  exact spoke _

theorem lift_two (f : X → V) (c : Fin 5 → V) (t : Fin 5 → X)
    (finj : Function.Injective f) (cinj : Function.Injective c)
    (sep : ∀ x i, f x ≠ c i)
    (inside : ∀ ⦃x y⦄, K.Adj x y → G.Adj (f x) (f y))
    (rim : ∀ ⦃i j⦄, (cycleGraph 5).Adj i j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (f (t i)))
    (a b : List (Fin 5)) (ha : a ≠ []) (hb : b ≠ []) (da : a.Nodup) (db : b.Nodup)
    (ca : a.IsChain (cycleGraph 5).Adj) (cb : b.IsChain (cycleGraph 5).Adj)
    (ab : a.Disjoint b)
    (p : K.Walk (t (b.getLast hb)) (t (a.head ha)))
    (q : K.Walk (t (a.getLast ha)) (t (b.head hb)))
    (hp : p.IsPath) (hq : q.IsPath) (pq : p.support.Disjoint q.support)
    {n : ℕ} (size : p.length + q.length + a.length + b.length + 2 = n)
    (hn : 3 ≤ n) : cycleGraph n ⊑ G := by
  let l := p.support.map f ++ a.map c
  let r := q.support.map f ++ b.map c
  obtain ⟨dl,cl,hl,tl,ll⟩ := block_properties f c t finj cinj sep inside rim spoke a ha da ca p hp
  obtain ⟨dr,cr,hr,tr,lr⟩ := block_properties f c t finj cinj sep inside rim spoke b hb db cb q hq
  have dis : l.Disjoint r := by
    dsimp only [l,r]
    rw [List.disjoint_append_left,List.disjoint_append_right,List.disjoint_append_right]
    exact ⟨⟨disjoint_images f finj pq,cut_disjoint f c sep _ _⟩,
      ⟨(cut_disjoint f c sep _ _).symm,disjoint_images c cinj ab⟩⟩
  have nod : (l++r).Nodup := List.nodup_append.mpr ⟨dl,dr,List.disjoint_iff_ne.mp dis⟩
  have path : (l++r).IsChain G.Adj := chain_join cl cr tl hr (spoke _)
  have len : (l++r).length = n := by
    change l.length = _ at ll
    change r.length = _ at lr
    rw [List.length_append,ll,lr]
    omega
  rw [← len]
  apply W3PentFlat.cycle_of_ring G (l++r) (by omega) nod path
  intro h
  have nl : l ≠ [] := by simp [l,ha]
  have nr : r ≠ [] := by simp [r,hb]
  change l.head? = _ at hl
  change r.getLast? = _ at tr
  rw [List.head?_eq_some_head nl] at hl
  rw [List.getLast?_eq_some_getLast nr] at tr
  rw [List.head_append_of_ne_nil nl, List.getLast_append_of_ne_nil _ nr,
    Option.some.inj hl, Option.some.inj tr]
  exact spoke _

end W3Linkage

-- === From Numeric.lean ===
/-! Numeric length shifts for the possible rim linkages. -/

namespace W3Linkage
open SimpleGraph
variable {X V : Type*} {K : SimpleGraph X} {G : SimpleGraph V}

private theorem disjoint_reverse_path {a b d e : X} (p : K.Walk a b) (q : K.Walk d e)
    (h : p.support.Disjoint q.support) : p.support.Disjoint q.reverse.support := by
  simpa only [q.support_reverse,List.disjoint_reverse_right] using h

theorem lift_lengths (f : X → V) (c : Fin 5 → V) (t : Fin 5 → X)
    (finj : Function.Injective f) (cinj : Function.Injective c)
    (sep : ∀ x i, f x ≠ c i)
    (inside : ∀ ⦃x y⦄, K.Adj x y → G.Adj (f x) (f y))
    (rim : ∀ ⦃i j⦄, (cycleGraph 5).Adj i j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (f (t i)))
    {n : ℕ} (hn : 3 ≤ n) (certificate :
    let pathAt (a b : Fin 5) (d : ℕ) : Prop :=
      ∃ p : K.Walk (t a) (t b), p.IsPath ∧ p.length + d = n
    let pairAt (a b c d : Fin 5) (s : ℕ) : Prop :=
      ∃ (p : K.Walk (t a) (t b)) (q : K.Walk (t c) (t d)),
        p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧ p.length + q.length + s = n
    ∃ m : Fin 5,
      pathAt m (m+1) 3 ∨ pathAt m (m+1) 6 ∨ pathAt m (m+2) 4 ∨ pathAt m (m+2) 5 ∨
      pairAt (m+1) (m+2) (m+3) (m+4) 7 ∨ pairAt (m+1) (m+4) (m+2) (m+3) 6 ∨
      pairAt (m+1) (m+3) (m+2) (m+4) 6 ∨ pairAt (m+1) (m+3) (m+2) (m+4) 7) : cycleGraph n ⊑ G := by
  dsimp only at certificate
  obtain ⟨m,h⟩ := certificate
  let z (i : Fin 5) := c (m+i)
  let u (i : Fin 5) := t (m+i)
  have zi : Function.Injective z := cinj.comp (add_right_injective m)
  have zs (x i) : f x ≠ z i := sep x (m+i)
  have zr : ∀ ⦃i j⦄, (cycleGraph 5).Adj i j → G.Adj (z i) (z j) := by
    intro i j e
    have rot : ∀ a b d : Fin 5, (cycleGraph 5).Adj b d → (cycleGraph 5).Adj (a+b) (a+d) := by decide
    exact rim (rot m i j e)
  have sp (i) : G.Adj (z i) (f (u i)) := spoke (m+i)
  rcases h with h|h|h|h|h|h|h|h
  · obtain ⟨p,hp,len⟩ := h
    let a : List (Fin 5) := [1,0]
    have heq : (t m) = (u (a.getLast (by decide))) := by simp [u,a]
    let pp := p.copy heq (rfl : t (m+1) = t (m+1))
    apply lift_one f z u finj zi zs inside zr sp a (by decide) (by decide) (by decide) pp
    · exact (Walk.isPath_copy p heq _).2 hp
    · change pp.length + 1 + a.length = n
      rw [show pp.length = p.length from Walk.length_copy p heq _]
      simpa [a,Nat.add_assoc] using len
    · exact hn
  · obtain ⟨p,hp,len⟩ := h
    let a : List (Fin 5) := [1,2,3,4,0]
    have heq : (t m) = (u (a.getLast (by decide))) := by simp [u,a]
    let pp := p.copy heq (rfl : t (m+1) = t (m+1))
    apply lift_one f z u finj zi zs inside zr sp a (by decide) (by decide) (by decide) pp
    · exact (Walk.isPath_copy p heq _).2 hp
    · change pp.length + 1 + a.length = n
      rw [show pp.length = p.length from Walk.length_copy p heq _]
      simpa [a,Nat.add_assoc] using len
    · exact hn
  · obtain ⟨p,hp,len⟩ := h
    let a : List (Fin 5) := [2,1,0]
    have heq : (t m) = (u (a.getLast (by decide))) := by simp [u,a]
    let pp := p.copy heq (rfl : t (m+2) = t (m+2))
    apply lift_one f z u finj zi zs inside zr sp a (by decide) (by decide) (by decide) pp
    · exact (Walk.isPath_copy p heq _).2 hp
    · change pp.length + 1 + a.length = n
      rw [show pp.length = p.length from Walk.length_copy p heq _]
      simpa [a,Nat.add_assoc] using len
    · exact hn
  · obtain ⟨p,hp,len⟩ := h
    let a : List (Fin 5) := [2,3,4,0]
    have heq : (t m) = (u (a.getLast (by decide))) := by simp [u,a]
    let pp := p.copy heq (rfl : t (m+2) = t (m+2))
    apply lift_one f z u finj zi zs inside zr sp a (by decide) (by decide) (by decide) pp
    · exact (Walk.isPath_copy p heq _).2 hp
    · change pp.length + 1 + a.length = n
      rw [show pp.length = p.length from Walk.length_copy p heq _]
      simpa [a,Nat.add_assoc] using len
    · exact hn
  · obtain ⟨p,q,hp,hq,dis,len⟩ := h
    let a : List (Fin 5) := [2, 3]
    let b : List (Fin 5) := [4, 0, 1]
    apply lift_two f z u finj zi zs inside zr sp a b (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by simp [a,b,List.disjoint_iff_ne]) p q hp
    · exact hq
    · exact dis
    · simpa [a,b,Nat.add_assoc] using len
    · exact hn
  · obtain ⟨p,q,hp,hq,dis,len⟩ := h
    let a : List (Fin 5) := [4, 3]
    let b : List (Fin 5) := [2, 1]
    apply lift_two f z u finj zi zs inside zr sp a b (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by simp [a,b,List.disjoint_iff_ne]) p q.reverse hp
    · exact hq.reverse
    · exact disjoint_reverse_path p q dis
    · simpa [a,b,Nat.add_assoc] using len
    · exact hn
  · obtain ⟨p,q,hp,hq,dis,len⟩ := h
    let a : List (Fin 5) := [3, 4]
    let b : List (Fin 5) := [2, 1]
    apply lift_two f z u finj zi zs inside zr sp a b (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by simp [a,b,List.disjoint_iff_ne]) p q.reverse hp
    · exact hq.reverse
    · exact disjoint_reverse_path p q dis
    · simpa [a,b,Nat.add_assoc] using len
    · exact hn
  · obtain ⟨p,q,hp,hq,dis,len⟩ := h
    let a : List (Fin 5) := [3, 2]
    let b : List (Fin 5) := [4, 0, 1]
    apply lift_two f z u finj zi zs inside zr sp a b (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by simp [a,b,List.disjoint_iff_ne]) p q hp
    · exact hq
    · exact dis
    · simpa [a,b,Nat.add_assoc] using len
    · exact hn

end W3Linkage

namespace W3Linkage
open SimpleGraph

theorem screen_paths_16 {X V : Type*} {K : SimpleGraph X} {G : SimpleGraph V}
    (f : X → V) (c : Fin 5 → V) (t : Fin 5 → X)
    (finj : Function.Injective f) (cinj : Function.Injective c)
    (sep : ∀ x i, f x ≠ c i)
    (inside : ∀ ⦃x y⦄, K.Adj x y → G.Adj (f x) (f y))
    (rim : ∀ ⦃i j⦄, (cycleGraph 5).Adj i j → G.Adj (c i) (c j))
    (spoke : ∀ i, G.Adj (c i) (f (t i)))
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) (i : Fin 5) :
    (∀ p : K.Walk (t i) (t (i+1)), p.IsPath →
      p.length ≠ 1 ∧ p.length ≠ 2 ∧ p.length ≠ 5 ∧ p.length ≠ 10 ∧ p.length ≠ 13) ∧
    (∀ p : K.Walk (t i) (t (i+2)), p.IsPath →
      p.length ≠ 3 ∧ p.length ≠ 4 ∧ p.length ≠ 11 ∧ p.length ≠ 12) := by
  have ban4 := fun cert => no4 (lift_lengths f c t finj cinj sep inside rim spoke (n:=4) (by decide) cert)
  have ban8 := fun cert => no8 (lift_lengths f c t finj cinj sep inside rim spoke (n:=8) (by decide) cert)
  have ban16 := fun cert => no16 (lift_lengths f c t finj cinj sep inside rim spoke (n:=16) (by decide) cert)
  constructor
  · intro p hp
    refine ⟨fun h => ban4 ⟨i, Or.inl ⟨p, hp, by omega⟩⟩,
      fun h => ban8 ⟨i, Or.inr (Or.inl ⟨p, hp, by omega⟩)⟩,
      fun h => ban8 ⟨i, Or.inl ⟨p, hp, by omega⟩⟩,
      fun h => ban16 ⟨i, Or.inr (Or.inl ⟨p, hp, by omega⟩)⟩,
      fun h => ban16 ⟨i, Or.inl ⟨p, hp, by omega⟩⟩⟩
  · intro p hp
    refine ⟨fun h => ban8 ⟨i, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, by omega⟩)))⟩,
      fun h => ban8 ⟨i, Or.inr (Or.inr (Or.inl ⟨p, hp, by omega⟩))⟩,
      fun h => ban16 ⟨i, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, by omega⟩)))⟩,
      fun h => ban16 ⟨i, Or.inr (Or.inr (Or.inl ⟨p, hp, by omega⟩))⟩⟩

end W3Linkage

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H1_R1
open SimpleGraph

/-- Every finite cubic graph with a pentagon and no 3-, 4-, 8-, or 16-cycle has at least 32 vertices. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → (¬ cycleGraph 3 ⊑ G) → (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) → cycleGraph 5 ⊑ G → 32 ≤ Fintype.card V

/-- Connected five-terminal core after excising a pentagon, avoiding 3-, 4-, 8-, and 16-cycles. -/
def H2 : Prop :=
  ∀ (X : Type) (K : SimpleGraph X) [Fintype X] [DecidableRel K.Adj] (t : Fin 5 → X),
    Function.Injective t → 27 ≤ Fintype.card X →
    (∀ i, K.degree (t i) = 2) → (∀ x, (∀ i, x ≠ t i) → K.degree x = 3) →
    (∀ x y z, K.Adj x y → K.Adj y z → ¬ K.Adj z x) →
    ¬ cycleGraph 4 ⊑ K → ¬ cycleGraph 8 ⊑ K → ¬ cycleGraph 16 ⊑ K →
    (∀ e : Sym2 X, ∀ x : X, ∃ i, (K.deleteEdges {e}).Reachable x (t i)) →
    (∀ i j l m, K.Adj (t i) (t j) → K.Adj (t l) (t m) → s(i,j) = s(l,m)) →
    (∀ i, (∀ p : K.Walk (t i) (t (i+1)), p.IsPath →
            p.length ≠ 1 ∧ p.length ≠ 2 ∧ p.length ≠ 5 ∧ p.length ≠ 10 ∧ p.length ≠ 13) ∧
          (∀ p : K.Walk (t i) (t (i+2)), p.IsPath →
            p.length ≠ 3 ∧ p.length ≠ 4 ∧ p.length ≠ 11 ∧ p.length ≠ 12)) →
    K.Connected → ∃ k : ℕ, 4 ≤ k ∧ (cycleGraph (2^k) ⊑ K ∨
    let pathAt (a b : Fin 5) (d : ℕ) : Prop :=
      ∃ p : K.Walk (t a) (t b), p.IsPath ∧ p.length + d = 2^k
    let pairAt (a b c d : Fin 5) (s : ℕ) : Prop :=
      ∃ (p : K.Walk (t a) (t b)) (q : K.Walk (t c) (t d)),
        p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧ p.length + q.length + s = 2^k
    ∃ m : Fin 5,
      pathAt m (m+1) 3 ∨ pathAt m (m+1) 6 ∨ pathAt m (m+2) 4 ∨ pathAt m (m+2) 5 ∨
      pairAt (m+1) (m+2) (m+3) (m+4) 7 ∨ pairAt (m+1) (m+4) (m+2) (m+3) 6 ∨
      pairAt (m+1) (m+3) (m+2) (m+4) 6 ∨ pairAt (m+1) (m+3) (m+2) (m+4) 7)

/-- Two-component (2+3) five-terminal core after excising a pentagon, avoiding 3-, 4-, 8-, and 16-cycles. -/
def H3 : Prop :=
  ∀ (X : Type) (K : SimpleGraph X) [Fintype X] [DecidableRel K.Adj] (t : Fin 5 → X),
    Function.Injective t → 27 ≤ Fintype.card X →
    (∀ i, K.degree (t i) = 2) → (∀ x, (∀ i, x ≠ t i) → K.degree x = 3) →
    (∀ x y z, K.Adj x y → K.Adj y z → ¬ K.Adj z x) →
    ¬ cycleGraph 4 ⊑ K → ¬ cycleGraph 8 ⊑ K → ¬ cycleGraph 16 ⊑ K →
    (∀ e : Sym2 X, ∀ x : X, ∃ i, (K.deleteEdges {e}).Reachable x (t i)) →
    (∀ i j l m, K.Adj (t i) (t j) → K.Adj (t l) (t m) → s(i,j) = s(l,m)) →
    (∀ i, (∀ p : K.Walk (t i) (t (i+1)), p.IsPath →
            p.length ≠ 1 ∧ p.length ≠ 2 ∧ p.length ≠ 5 ∧ p.length ≠ 10 ∧ p.length ≠ 13) ∧
          (∀ p : K.Walk (t i) (t (i+2)), p.IsPath →
            p.length ≠ 3 ∧ p.length ≠ 4 ∧ p.length ≠ 11 ∧ p.length ≠ 12)) →
    (∃ C D : K.ConnectedComponent, C ≠ D ∧ (∀ E, E = C ∨ E = D) ∧
      Nat.card {i // K.connectedComponentMk (t i) = C} = 2 ∧
      Nat.card {i // K.connectedComponentMk (t i) = D} = 3) → ∃ k : ℕ, 4 ≤ k ∧ (cycleGraph (2^k) ⊑ K ∨
    let pathAt (a b : Fin 5) (d : ℕ) : Prop :=
      ∃ p : K.Walk (t a) (t b), p.IsPath ∧ p.length + d = 2^k
    let pairAt (a b c d : Fin 5) (s : ℕ) : Prop :=
      ∃ (p : K.Walk (t a) (t b)) (q : K.Walk (t c) (t d)),
        p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧ p.length + q.length + s = 2^k
    ∃ m : Fin 5,
      pathAt m (m+1) 3 ∨ pathAt m (m+1) 6 ∨ pathAt m (m+2) 4 ∨ pathAt m (m+2) 5 ∨
      pairAt (m+1) (m+2) (m+3) (m+4) 7 ∨ pairAt (m+1) (m+4) (m+2) (m+3) 6 ∨
      pairAt (m+1) (m+3) (m+2) (m+4) 6 ∨ pairAt (m+1) (m+3) (m+2) (m+4) 7)

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1.H1 := by
  classical
  intro small connected separate V G _ _ conn cub br tri no4 no8 pent _
  by_cases h16 : cycleGraph 16 ⊑ G
  · exact ⟨4, by decide, h16⟩
  have no3 {a b d : V} : G.Adj a b → G.Adj b d → G.Adj d a → False :=
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1.forbid_triangle G tri
  have hthree : ¬cycleGraph 3 ⊑ G := by
    rintro ⟨f⟩
    exact no3 (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 0 1))
      (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 1 2))
      (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 2 0))
  have lower := small V G cub hthree no4 no8 h16 pent
  obtain ⟨ring⟩ := pent
  obtain ⟨c, p, rfl, ci, pi, dis, rim, sp, nb⟩ :=
    W3PentFlat.exists_frame ring cub (fun _ _ _ => no3) no4
  let c := (ring : Fin 5 → V)
  let S : Set V := (Set.range c)ᶜ
  let K := G.induce S
  let t (i : Fin 5) : S := ⟨p i, fun ⟨j, h⟩ => dis j i h⟩
  have ti : Function.Injective t := fun _ _ e => pi (congrArg Subtype.val e)
  have avoid (x : S) (i : Fin 5) : x.val ≠ c i := fun e => x.property ⟨i, e.symm⟩
  have rmap : ∀ ⦃i j⦄, (cycleGraph 5).Adj i j → G.Adj (c i) (c j) := fun _ _ e => ring.toHom.map_adj e
  have incl : ∀ ⦃x y : S⦄, K.Adj x y → G.Adj x.val y.val := fun _ _ e => e
  have spoke (i : Fin 5) : G.Adj (c i) (t i).val := sp i
  have cover := W3PentFlat.core_boundary dis nb
  have outside : ∃ v, v ∉ S := ⟨c 0, fun h => h ⟨0, rfl⟩⟩
  obtain ⟨dt, dx⟩ := W3PentFlat.core_degrees pi dis cub sp nb
  have order := W3PentFlat.core_order (c := c) ci
  change Fintype.card V = Fintype.card S + 5 at order
  have large : 27 ≤ Fintype.card S := by omega
  have tris : ∀ x y z : S, K.Adj x y → K.Adj y z → ¬ K.Adj z x := fun _ _ _ => no3
  have forbid (n : ℕ) (no : ¬cycleGraph n ⊑ G) : ¬cycleGraph n ⊑ K :=
    fun e => no (e.trans ⟨Copy.induce G S⟩)
  have safe := W3PentFlat.reachable_port_after_edge_deletion cover outside conn br
  have unique (i j l m : Fin 5) (a : K.Adj (t i) (t j)) (b : K.Adj (t l) (t m)) :
      s(i, j) = s(l, m) := by
    rcases W3PentFlat.port_edge_unique ci pi dis rim sp no4 no8 a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  have lengths := W3Linkage.screen_paths_16 Subtype.val c t Subtype.val_injective ci avoid
    (@incl) (@rmap) spoke no4 no8 h16
  have cw := connected S K t ti large dt dx tris (forbid 4 no4) (forbid 8 no8) (forbid 16 h16) safe unique lengths
  have sw := separate S K t ti large dt dx tris (forbid 4 no4) (forbid 8 no8) (forbid 16 h16) safe unique lengths
  have kind := W3PentFlat.exterior_components_classification cover outside conn (fun i => br (sp i).symm)
  obtain ⟨k, hk, alt⟩ := kind.elim cw sw
  refine ⟨k, by omega, ?_⟩
  rcases alt with e | cert
  · exact e.trans ⟨Copy.induce G S⟩
  · apply W3Linkage.lift_lengths Subtype.val c t Subtype.val_injective ci avoid
      (@incl) (@rmap) spoke _ cert
    exact le_trans (by decide : 3 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hk)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H1_R1
