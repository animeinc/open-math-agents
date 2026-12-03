import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
# A pentagon in a quartic graph without squares or octagons

An unmarked pentagon has ten distinct exterior neighbors. The edges joining
different sectors form a matching, and every exterior vertex meets at most
two of the ten. Triangular pentagon edges instead permit independent detours:
all cycle lengths from five through five plus the number of such edges occur.

H1 is a finite order test through 32 vertices. H2 and H3 ask for longer
dyadic cycles in the remaining unmarked and marked cases, respectively.
The numerical order bounds in this reduction use H1.
-/

namespace Pentagon64
open SimpleGraph Finset Function

-- The ring-to-copy conversion is from OMA reduction Erdos64.erdos_64.R4.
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

private theorem step5 (i : Fin 5) : (cycleGraph 5).Adj i (i+1) := by
  revert i
  decide

/-- A four-edge path between adjacent vertices of a pentagon makes an octagon
when its three internal vertices are distinct and outside the pentagon. -/
theorem octagon_of_spokes (c : (cycleGraph 5).Copy G) (i : Fin 5) {x z y : V}
    (hx : x ∉ Set.range c) (hy : y ∉ Set.range c) (hz : z ∉ Set.range c)
    (hxy : x ≠ y) (ex : G.Adj (c i) x) (ez : G.Adj x z)
    (ey : G.Adj z y) (ef : G.Adj y (c (i+1))) : cycleGraph 8 ⊑ G := by
  let f (k : Fin 5) := c (k+i)
  have hi : Injective f := fun a b h => add_right_cancel (c.injective h)
  have he (j : Fin 5) : G.Adj (f j) (f (j+1)) := by
    simpa [f, add_assoc, add_comm, add_left_comm] using c.toHom.map_adj (step5 (j+i))
  have nr {u : V} (hu : u ∉ Set.range c) (j : Fin 5) : u ≠ f j :=
    fun h => hu ⟨j+i,h.symm⟩
  have ex0 : G.Adj (f 0) x := by simpa [f] using ex
  have ef1 : G.Adj y (f 1) := by simpa [f, add_comm] using ef
  apply cycle_of_ring G [x,z,y,f 1,f 2,f 3,f 4,f 0] (by simp)
  · simp [hxy, ez.ne, ey.ne, nr hx, nr hy, nr hz, hi.eq_iff]
  · simpa using And.intro ez (And.intro ey (And.intro ef1
      (And.intro (he 1) (And.intro (he 2) (And.intro (he 3) (he 4))))))
  · simpa using ex0

/-- Any exterior point sees at most two distinct spokes of an injectively
labeled pentagon collar: their base vertices form an independent set in C5. -/
theorem spoke_capacity (c : (cycleGraph 5).Copy G) (p : Fin 5 × Fin 2 ↪ V)
    (outside : ∀ a, p a ∉ Set.range c) (spoke : ∀ a, G.Adj (c a.1) (p a))
    (sq : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (h8 : ¬cycleGraph 8 ⊑ G) {z : V} (hz : z ∉ Set.range c)
    [DecidableRel G.Adj] :
    (univ.filter (fun a => G.Adj (p a) z)).card ≤ 2 := by
  let R (a b : Fin 5 × Fin 2) := a.1 ≠ b.1 ∧ a.1+1 ≠ b.1 ∧ b.1+1 ≠ a.1
  have rel {a b : Fin 5 × Fin 2} (hab : a ≠ b) (ha : G.Adj (p a) z)
      (hb : G.Adj (p b) z) : R a b := by
    have ne : p a ≠ p b := p.injective.ne hab
    have fwd {s t : Fin 5 × Fin 2} (hst : s ≠ t) (hs : G.Adj (p s) z)
        (ht : G.Adj (p t) z) (eq : s.1+1 = t.1) : False := by
      exact h8 (octagon_of_spokes c s.1 (outside s) (outside t) hz (p.injective.ne hst)
        (spoke s) hs ht.symm (eq ▸ (spoke t).symm))
    refine ⟨?_, fwd hab ha hb, fwd hab.symm hb ha⟩
    intro eq
    rcases sq (p a) z (p b) (c a.1) ha hb.symm (eq ▸ (spoke b).symm) (spoke a) with e | e
    · exact ne e
    · exact hz ⟨_,e.symm⟩
  by_contra! h
  obtain ⟨a,b,d,ha,hb,hd,hab,had,hbd⟩ := two_lt_card_iff.mp h
  have ra := rel hab (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have rb := rel had (mem_filter.mp ha).2 (mem_filter.mp hd).2
  have rc := rel hbd (mem_filter.mp hb).2 (mem_filter.mp hd).2
  have impossible : ∀ a b d : Fin 5, (a ≠ b ∧ a+1 ≠ b ∧ b+1 ≠ a) →
      (a ≠ d ∧ a+1 ≠ d ∧ d+1 ≠ a) → ¬(b ≠ d ∧ b+1 ≠ d ∧ d+1 ≠ b) := by decide
  exact impossible _ _ _ ra rb rc

private theorem pentagon_dist (i j : Fin 5) (h : i ≠ j) :
    (cycleGraph 5).Adj i j ∨ ∃ k, (cycleGraph 5).Adj i k ∧ (cycleGraph 5).Adj k j := by
  revert i j
  decide

/-- Label the two off-pentagon neighbours at each base vertex. The local
triangle exclusion is required only for edges of the distinguished pentagon. -/
theorem label_spokes [Fintype V] [DecidableRel G.Adj] (c : (cycleGraph 5).Copy G)
    (deg : ∀ i, G.degree (c i) = 4)
    (bare : ∀ i j, (cycleGraph 5).Adj i j → ∀ x, G.Adj (c i) x → ¬ G.Adj (c j) x)
    (sq : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) :
    ∃ p : Fin 5 × Fin 2 ↪ V, (∀ a, p a ∉ Set.range c) ∧
      (∀ a, G.Adj (c a.1) (p a)) ∧
      (∀ z, z ∉ Set.range c → ∀ i, G.Adj (c i) z → ∃ j, p (i,j) = z) := by
  classical
  let S : Finset V := univ.image c
  have inS (x : V) : x ∈ S ↔ x ∈ Set.range c := by simp [S,Set.mem_range]
  have chord (i j : Fin 5) : G.Adj (c i) (c j) ↔ (cycleGraph 5).Adj i j := by
    refine ⟨fun e => ?_, c.toHom.map_adj⟩
    rcases pentagon_dist i j (fun eq => e.ne (congrArg c eq)) with yes | ⟨k,ik,kj⟩
    · exact yes
    · exact (bare i k ik (c j) e (c.toHom.map_adj kj)).elim
  have uniq {x : V} (hx : x ∉ Set.range c) {i j : Fin 5}
      (h : G.Adj (c i) x) (g : G.Adj (c j) x) : i=j := by
    by_contra ne
    rcases pentagon_dist i j ne with ij | ⟨k,ik,kj⟩
    · exact bare i j ij x h g
    · rcases sq (c i) x (c j) (c k) h g.symm (c.toHom.map_adj kj).symm
          (c.toHom.map_adj ik).symm with eq | eq
      · exact ne (c.injective eq)
      · exact hx ⟨_,eq.symm⟩
  let A (i : Fin 5) := G.neighborFinset (c i) \ S
  have count (i : Fin 5) : (A i).card = 2 := by
    have eq : G.neighborFinset (c i) ∩ S = ((cycleGraph 5).neighborFinset i).image c := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,rfl⟩ := (inS x).1 (mem_inter.mp hx).2
        exact mem_image.mpr ⟨j,(SimpleGraph.mem_neighborFinset _ _ _).mpr ((chord i j).1
          ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_inter.mp hx).1)),rfl⟩
      · intro h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((chord i j).2 ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)),
          (inS _).2 ⟨_,rfl⟩⟩
    have sum := card_inter_add_card_sdiff (G.neighborFinset (c i)) S
    rw [eq, card_image_of_injective _ (show Injective (⇑c) from c.injective), card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree, deg] at sum
    have two : ∀ t : Fin 5, (cycleGraph 5).degree t = 2 := by decide
    change (G.neighborFinset (c i) \ S).card = 2
    rw [two] at sum
    omega
  let lab (i : Fin 5) := ((A i).equivFinOfCardEq (count i)).symm
  let a (u : Fin 5 × Fin 2) : V := lab u.1 u.2
  have out (u : Fin 5 × Fin 2) : a u ∉ Set.range c := by
    exact fun e => (mem_sdiff.mp (lab u.1 u.2).property).2 ((inS _).2 e)
  have adj (u : Fin 5 × Fin 2) : G.Adj (c u.1) (a u) :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp (mem_sdiff.mp (lab u.1 u.2).property).1
  have inj : Injective a := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    have e : i=k := uniq (out (i,j)) (adj (i,j)) (eq ▸ adj (k,l))
    subst k
    have jl := (lab i).injective (Subtype.ext eq)
    exact Prod.ext rfl jl
  refine ⟨⟨a,inj⟩,out,adj,?_⟩
  intro z hz i iz
  have hz' : z ∈ A i := mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr iz,fun e => hz ((inS _).1 e)⟩
  obtain ⟨j,e⟩ := (lab i).surjective ⟨z,hz'⟩
  exact ⟨j,congrArg Subtype.val e⟩


private theorem remote_cross (c : (cycleGraph 5).Copy G) (p : Fin 5 × Fin 2 ↪ V)
    (outside : ∀ a, p a ∉ Set.range c) (spoke : ∀ a, G.Adj (c a.1) (p a))
    (sq : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {a b : Fin 5 × Fin 2} (h : G.Adj (p a) (p b)) : ¬(cycleGraph 5).Adj a.1 b.1 := by
  intro root
  rcases sq (c a.1) (p a) (p b) (c b.1) (spoke a) h (spoke b).symm (c.toHom.map_adj root).symm
    with h | h
  · exact outside b ⟨_,h⟩
  · exact outside a ⟨_,h.symm⟩

theorem cross_matching (c : (cycleGraph 5).Copy G) (p : Fin 5 × Fin 2 ↪ V)
    (outside : ∀ a, p a ∉ Set.range c) (spoke : ∀ a, G.Adj (c a.1) (p a))
    (sq : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (h8 : ¬cycleGraph 8 ⊑ G) {a b d : Fin 5 × Fin 2} (ab : a.1 ≠ b.1) (ad : a.1 ≠ d.1)
    (e : G.Adj (p a) (p b)) (g : G.Adj (p a) (p d)) : b = d := by
  by_contra nbd
  have nb : p b ≠ p d := p.injective.ne nbd
  have ns : b.1 ≠ d.1 := by
    intro eq
    rcases sq (p b) (p a) (p d) (c b.1) e.symm g (eq ▸ (spoke d).symm) (spoke b)
      with h | h
    · exact nb h
    · exact outside a ⟨_,h.symm⟩
  have alt : ∀ i j k : Fin 5, i ≠ j → ¬(cycleGraph 5).Adj i j →
      i ≠ k → ¬(cycleGraph 5).Adj i k → j ≠ k → j+1=k ∨ k+1=j := by decide
  rcases alt _ _ _ ab (remote_cross c p outside spoke sq e) ad (remote_cross c p outside spoke sq g) ns with h | h
  · exact h8 (octagon_of_spokes c _ (outside b) (outside d) (outside a) nb
      (spoke b) e.symm g (h ▸ (spoke d).symm))
  · exact h8 (octagon_of_spokes c _ (outside d) (outside b) (outside a) nb.symm
      (spoke d) g.symm e (h ▸ (spoke b).symm))

end Pentagon64

namespace Pentagon64
open SimpleGraph
private theorem pentagon_induced {V : Type*} {G : SimpleGraph V}
    (no4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (f : (cycleGraph 5).Copy G) {i j : Fin 5} (adj : G.Adj (f i) (f j)) :
    (cycleGraph 5).Adj i j := by
  by_contra h
  have diff := adj.ne
  have chord : ∀ a b : Fin 5, a ≠ b → ¬(cycleGraph 5).Adj a b →
      ∃ c d : Fin 5, (cycleGraph 5).Adj b c ∧ (cycleGraph 5).Adj c d ∧
        (cycleGraph 5).Adj d a ∧ a ≠ c ∧ b ≠ d := by decide
  obtain ⟨c,d,hbc,hcd,hda,hac,hbd⟩ := chord i j (fun eq => diff (congrArg f eq)) h
  exact (no4 _ _ _ _ adj (f.toHom.map_adj hbc) (f.toHom.map_adj hcd)
    (f.toHom.map_adj hda)).elim (fun e => hac (f.injective e)) (fun e => hbd (f.injective e))

private theorem triangle_outside {V : Type*} {G : SimpleGraph V}
    (no4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (f : (cycleGraph 5).Copy G) {i : Fin 5} {w : V} (h : G.Adj (f i) w ∧ G.Adj (f (i+1)) w)
    (t : Fin 5) : w ≠ f t := by
  rintro rfl
  have ht : ∀ a b : Fin 5, (cycleGraph 5).Adj a b → ¬(cycleGraph 5).Adj (a+1) b := by decide
  exact ht _ _ (pentagon_induced no4 f h.1) (pentagon_induced no4 f h.2)

private theorem triangle_unique_index {V : Type*} {G : SimpleGraph V}
    (no4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (f : (cycleGraph 5).Copy G) {i j : Fin 5} {w : V}
    (hi : G.Adj (f i) w ∧ G.Adj (f (i+1)) w) (hj : G.Adj (f j) w ∧ G.Adj (f (j+1)) w) : i = j := by
  by_contra diff
  have pair : ∀ a b : Fin 5, a ≠ b → ∃ u v m : Fin 5, (u = a ∨ u = a+1) ∧
      (v = b ∨ v = b+1) ∧ u ≠ v ∧ (cycleGraph 5).Adj u m ∧ (cycleGraph 5).Adj m v := by decide
  obtain ⟨u,v,m,hu,hv,huv,hum,hmv⟩ := pair i j diff
  have first : G.Adj (f u) w := by rcases hu with rfl|rfl <;> tauto
  have last : G.Adj (f v) w := by rcases hv with rfl|rfl <;> tauto
  exact (no4 _ _ _ _ first last.symm (f.toHom.map_adj hmv).symm
    (f.toHom.map_adj hum).symm).elim (fun e => huv (f.injective e)) (triangle_outside no4 f hi m)

end Pentagon64

namespace Pentagon64.GeneralDetour
open SimpleGraph Finset Function
private theorem fin_cycle_steps (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ((List.finRange n) ++ [0]).IsChain (fun (i j : Fin n) => j = i+1) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  simp only [List.length_append, List.length_finRange, List.length_singleton] at hi
  rw [List.getElem_append_left (i := i) (by simp; omega)]
  by_cases next : i+1 < n
  · rw [List.getElem_append_left (i := i+1) (by simpa)]
    apply Fin.ext
    simp [Fin.val_add,Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt next]
  · rw [List.getElem_append_right (i := i+1) (by simp; omega)]
    have endEq : i+1 = n := by omega
    apply Fin.ext
    simp [List.length_finRange, endEq,Fin.val_add,
      Nat.mod_eq_of_lt (show 1 < n by omega)]

theorem cycle_of_selected_detours {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (c : (cycleGraph n).Copy G) (S : Finset (Fin n)) (tip : S ↪ V)
    (outside : ∀ s, tip s ∉ Set.range c)
    (edges : ∀ s : S, G.Adj (c s.val) (tip s) ∧ G.Adj (tip s) (c (s.val+1))) :
    cycleGraph (n + S.card) ⊑ G := by
  classical
  let extra (i : Fin n) : List V := if hi : i ∈ S then [tip ⟨i,hi⟩] else []
  let block (i : Fin n) := c i :: extra i
  let ring := (List.finRange n).flatMap block
  have membership (i : Fin n) (w : V) :
      w ∈ block i ↔ w = c i ∨ ∃ hi : i ∈ S, w = tip ⟨i,hi⟩ := by
    by_cases hi : i ∈ S <;> simp [block,extra,hi]
  have nodup : ring.Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      by_cases hi : i ∈ S
      · have ne : c i ≠ tip ⟨i,hi⟩ := fun eq => outside _ ⟨i,eq⟩
        simp [block,extra,hi,ne]
      · simp [block,extra,hi]
    · apply (List.nodup_finRange n).imp
      intro i j ij w wi wj
      rcases (membership i w).mp wi with rfl | ⟨hi,rfl⟩
      · rcases (membership j _).mp wj with e | ⟨hj,e⟩
        · exact ij (c.injective e)
        · exact outside _ ⟨i,e⟩
      · rcases (membership j _).mp wj with e | ⟨hj,e⟩
        · exact outside _ ⟨j,e.symm⟩
        · exact ij (congrArg Subtype.val (tip.injective e))
  have points : ring.toFinset = (univ.image c) ∪ (univ.image tip) := by
    ext w
    simp only [List.mem_toFinset,ring,List.mem_flatMap,List.mem_finRange,true_and,
      mem_union,mem_image,mem_univ]
    constructor
    · rintro ⟨i,hi⟩
      rcases (membership _ _).mp hi with rfl | ⟨s,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨⟨i,s⟩,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨s,rfl⟩)
      · exact ⟨i,(membership _ _).mpr (Or.inl rfl)⟩
      · exact ⟨s.val,(membership _ _).mpr (Or.inr ⟨s.property,rfl⟩)⟩
  have disj : Disjoint (univ.image c) (univ.image tip) := by
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    obtain ⟨i,_,hi⟩ := mem_image.mp h₁
    obtain ⟨s,_,hs⟩ := mem_image.mp h₂
    exact outside s ⟨i,hi.trans hs.symm⟩
  have size : ring.length = n + S.card := by
    rw [← List.toFinset_card_of_nodup nodup,points,card_union_of_disjoint disj,
      card_image_of_injective (f := (c : Fin n → V)) _ (fun _ _ h => c.injective h),
      card_image_of_injective _ tip.injective]
    simp
  have rimEdge (i : Fin n) : G.Adj (c i) (c (i+1)) := by
    apply c.toHom.map_adj
    apply cycleGraph_adj'.mpr
    right
    rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have join (i : Fin n) (rest : List V) (path : (c (i+1) :: rest).IsChain G.Adj) :
      (block i ++ c (i+1) :: rest).IsChain G.Adj := by
    by_cases hi : i ∈ S
    · simpa [block,extra,hi,List.isChain_cons_cons] using
        And.intro (edges ⟨i,hi⟩).1 (And.intro (edges ⟨i,hi⟩).2 path)
    · simpa [block,extra,hi,List.isChain_cons_cons] using And.intro (rimEdge i) path
  have stretch (l : List (Fin n)) (w : Fin n)
      (path : (l ++ [w]).IsChain (fun i j => j=i+1)) :
      (l.flatMap block ++ [c w]).IsChain G.Adj := by
    induction l with
    | nil => simp
    | cons i t ih =>
      cases t with
      | nil =>
        have e : w = i+1 := by simpa using path
        subst w
        simpa using join i [] (by simp)
      | cons j t =>
        obtain ⟨e,tail⟩ : j = i+1 ∧ ((j :: t) ++ [w]).IsChain (fun i j => j=i+1) := by
          simpa only [List.cons_append,List.isChain_cons_cons] using path
        subst j
        have rest := ih tail
        simp only [List.flatMap_cons, List.append_assoc, block, List.cons_append] at rest ⊢
        exact join i _ rest
  have closed : (ring ++ [c 0]).IsChain G.Adj := stretch _ 0 (fin_cycle_steps n hn)
  have first : ∃ t, List.finRange n = (0 : Fin n) :: t := by
    cases h : List.finRange n with
    | nil =>
      have count := List.length_finRange (n := n)
      rw [h] at count
      simp at count
      omega
    | cons i t =>
      have a : (List.finRange n)[0]'(by simp; omega) = i := by simp [h]
      have e : i = 0 := by rw [← a]; apply Fin.ext; simp
      exact ⟨t,by rw [e]⟩
  have found := cycle_of_ring G ring (by omega) nodup (List.isChain_append.mp closed).1 (by
    intro ne
    obtain ⟨t,ht⟩ := first
    have head : ring.head ne = c 0 := by simp [ring,ht,block]
    rw [head]
    apply (List.isChain_append.mp closed).2.2
    · simp [List.getLast?_eq_some_getLast ne]
    · simp)
  rwa [size] at found

theorem cycle_interval_of_detours {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (c : (cycleGraph n).Copy G) (S : Finset (Fin n)) (tip : S ↪ V)
    (outside : ∀ s, tip s ∉ Set.range c)
    (edges : ∀ s : S, G.Adj (c s.val) (tip s) ∧ G.Adj (tip s) (c (s.val+1)))
    {l : ℕ} (lower : n ≤ l) (upper : l ≤ n+S.card) : cycleGraph l ⊑ G := by
  obtain ⟨T,sub,card⟩ := Finset.exists_subset_card_eq (by omega : l-n ≤ S.card)
  let incl : T ↪ S := ⟨fun t => ⟨t.val, sub t.property⟩,fun _ _ eq => Subtype.ext (congrArg (fun z : S => z.val) eq)⟩
  have h := cycle_of_selected_detours hn c T (incl.trans tip) (fun t => outside (incl t))
    (fun t => edges (incl t))
  rwa [show n+T.card = l by omega] at h

end Pentagon64.GeneralDetour

namespace Pentagon64

open SimpleGraph Finset

/-- The tips for different triangular edges of an embedded pentagon are
distinct and external. Thus all intermediate detour lengths occur. -/
theorem marked_pentagon_lengths {V : Type*} {G : SimpleGraph V}
    (sq : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (c : (cycleGraph 5).Copy G) (S : Finset (Fin 5))
    (hasTip : ∀ i ∈ S, ∃ z, G.Adj (c i) z ∧ G.Adj (c (i+1)) z)
    {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 5 + S.card) : cycleGraph n ⊑ G := by
  classical
  let tip (i : S) := (hasTip i i.property).choose
  have edge (i : S) : G.Adj (c i) (tip i) ∧ G.Adj (c (i.val+1)) (tip i) :=
    (hasTip i i.property).choose_spec
  have inject : Function.Injective tip := by
    intro i j h
    exact Subtype.ext (triangle_unique_index sq c (edge i) (h ▸ edge j))
  apply GeneralDetour.cycle_interval_of_detours (by decide : 3 ≤ 5) c S ⟨tip,inject⟩ _ _ lo hi
  · rintro s ⟨t,ht⟩
    exact triangle_outside sq c (edge s) t ht.symm
  · exact fun s => ⟨(edge s).1,(edge s).2.symm⟩

end Pentagon64

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H1_R1
open SimpleGraph Finset

/-- A finite order test through 32 vertices. Each marked edge of the
pentagon is in a triangle. The last bound applies when the marks are separated. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : (cycleGraph 5).Copy G) (S : Finset (Fin 5)),
    (∀ v, G.degree v = 4) → (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    (∀ i, i ∈ S ↔ ∃ z, G.Adj (c i) z ∧ G.Adj (c (i+1)) z) → Fintype.card V ≤ 32 →
    29 ≤ Fintype.card V ∧ (S = ∅ → 33 ≤ Fintype.card V) ∧
    (S.card = 1 → 32 ≤ Fintype.card V) ∧
    ((∀ i ∈ S, i+1 ∉ S) → 31 ≤ Fintype.card V)

/-- An unmarked pentagon has ten distinct exterior neighbors, in five pairs.
Edges between pairs form a matching. Every vertex outside the pentagon
is adjacent to at most two of those ten vertices. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : (cycleGraph 5).Copy G) (p : Fin 5 × Fin 2 ↪ V),
    (∀ v, G.degree v = 4) → (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    (∃ a b d, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a) →
    (∀ i j, (cycleGraph 5).Adj i j → ∀ x, G.Adj (c i) x → ¬ G.Adj (c j) x) →
    (∀ a, p a ∉ Set.range c) → (∀ a, G.Adj (c a.1) (p a)) →
    (∀ a b d : Fin 5 × Fin 2, a.1 ≠ b.1 → a.1 ≠ d.1 →
      G.Adj (p a) (p b) → G.Adj (p a) (p d) → b = d) →
    (∀ z, z ∉ Set.range c → ∀ i, G.Adj (c i) z → ∃ j, p (i,j) = z) →
    (∀ z, z ∉ Set.range c → (univ.filter (fun a => G.Adj (p a) z)).card ≤ 2) →
    33 ≤ Fintype.card V → ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- A marked pentagon has one or two triangular edges. Their detours
provide a hexagon and, when both are available, a heptagon. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (c : (cycleGraph 5).Copy G) (S : Finset (Fin 5)),
    (∀ v, G.degree v = 4) → (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    (∀ i, i ∈ S ↔ ∃ z, G.Adj (c i) z ∧ G.Adj (c (i+1)) z) →
    S.Nonempty → S.card ≤ 2 → (∀ n, 5 ≤ n → n ≤ 5 + S.card → cycleGraph n ⊑ G) →
    29 ≤ Fintype.card V → (S.card = 1 → 32 ≤ Fintype.card V) →
    ((∀ i ∈ S, i+1 ∉ S) → 31 ≤ Fintype.card V) →
    ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1.H1 := by
  intro finiteOrder bareCase markedCase V G _ _ _ regular square triangle pentagon _
  classical
  obtain ⟨c⟩ := pentagon
  have no4 : ¬ cycleGraph 4 ⊑ G := by
    rintro ⟨d⟩
    have edge : ∀ i : Fin 4, (cycleGraph 4).Adj i (i+1) := by decide
    have ring := square (d 0) (d 1) (d 2) (d 3) (d.toHom.map_adj (edge 0))
      (d.toHom.map_adj (edge 1)) (d.toHom.map_adj (edge 2)) (d.toHom.map_adj (edge 3))
    rcases ring with first | second
    · exact (by decide : (0 : Fin 4) ≠ 2) (d.injective first)
    · exact (by decide : (1 : Fin 4) ≠ 3) (d.injective second)
  by_cases eight : cycleGraph 8 ⊑ G
  · exact ⟨3, le_rfl, eight⟩
  let S := univ.filter (fun i : Fin 5 => ∃ z, G.Adj (c i) z ∧ G.Adj (c (i+1)) z)
  have spec (i : Fin 5) : i ∈ S ↔ ∃ z, G.Adj (c i) z ∧ G.Adj (c (i+1)) z := by simp [S]
  have bounds : 29 ≤ Fintype.card V ∧ (S = ∅ → 33 ≤ Fintype.card V) ∧
      (S.card = 1 → 32 ≤ Fintype.card V) ∧
      ((∀ i ∈ S, i+1 ∉ S) → 31 ≤ Fintype.card V) := by
    by_cases small : Fintype.card V ≤ 32
    · exact finiteOrder V G c S regular no4 eight spec small
    · exact ⟨by omega,fun _ => by omega,fun _ => by omega,fun _ => by omega⟩
  by_cases hit : S.Nonempty
  · have lengths := fun n lo hi => Pentagon64.marked_pentagon_lengths square c S
        (fun i h => (spec i).mp h) (n := n) lo hi
    have few : S.card ≤ 2 := by
      by_contra! many
      exact eight (lengths 8 (by decide) (by omega))
    obtain ⟨k,hk,hc⟩ := markedCase V G c S regular no4 eight spec hit few lengths
      bounds.1 bounds.2.2.1 bounds.2.2.2
    exact ⟨k,by omega,hc⟩
  · have bare : ∀ i j, (cycleGraph 5).Adj i j → ∀ x, G.Adj (c i) x → ¬ G.Adj (c j) x := by
      intro i j e x hi hj
      have orient : ∀ a b : Fin 5, (cycleGraph 5).Adj a b → b = a+1 ∨ a = b+1 := by decide
      rcases orient i j e with eq | eq
      · exact hit ⟨i,(spec i).mpr ⟨x,hi,eq ▸ hj⟩⟩
      · exact hit ⟨j,(spec j).mpr ⟨x,hj,eq ▸ hi⟩⟩
    obtain ⟨p,hout,hspoke,hcover⟩ := Pentagon64.label_spokes c (fun i => regular (c i)) bare square
    obtain ⟨k,hk,hc⟩ := bareCase V G c p regular no4 eight triangle bare hout hspoke
      (fun _ _ _ => Pentagon64.cross_matching c p hout hspoke square eight) hcover
      (fun _ hz => Pentagon64.spoke_capacity c p hout hspoke square eight hz)
      (bounds.2.1 (not_nonempty_iff_eq_empty.mp hit))
    exact ⟨k,by omega,hc⟩

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H1_R1
