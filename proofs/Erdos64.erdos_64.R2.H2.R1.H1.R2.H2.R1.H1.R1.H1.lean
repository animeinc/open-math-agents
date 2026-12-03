import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H1_R1
import Mathlib

/-!
# Order of quartic graphs with a pentagon and no square or octagon

For a chosen pentagon, mark the edges contained in triangles. Write P for
its exterior neighbor set, E for the set of edges within P, Q for the
vertices beyond P with two neighbors in P, and Z for those with none.
No vertex beyond the pentagon meets more than two ports. Double counting
gives 5 |P| + |Z| = 5 + |V| + 2 |E| + |Q| and |P| = 10 - |marks|.

The finite checks use explicit forbidden four- and eight-cycles. For zero
or one mark, a two-edge path through a distinct vertex in Q is encoded as
a second type of edge. The verified bounds on 2 |E| + |Q| are 12 and 8.
With two marks, Q is empty. The first layer and the forced vertices in Z
give the remaining order bounds. Every finite certificate is checked by
Lean using its ordinary trusted kernel.
-/

namespace Pentagon64Finite
open SimpleGraph

private abbrev EdgeTriangle {V : Type*} {G : SimpleGraph V}
    (f : (cycleGraph 5).Copy G) (i : Fin 5) (w : V) :=
  G.Adj (f i) w ∧ G.Adj (f (i+1)) w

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
    (f : (cycleGraph 5).Copy G) {i : Fin 5} {w : V} (h : EdgeTriangle f i w)
    (t : Fin 5) : w ≠ f t := by
  rintro rfl
  have ht : ∀ a b : Fin 5, (cycleGraph 5).Adj a b → ¬(cycleGraph 5).Adj (a+1) b := by decide
  exact ht _ _ (pentagon_induced no4 f h.1) (pentagon_induced no4 f h.2)

private theorem triangle_unique_index {V : Type*} {G : SimpleGraph V}
    (no4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (f : (cycleGraph 5).Copy G) {i j : Fin 5} {w : V}
    (hi : EdgeTriangle f i w) (hj : EdgeTriangle f j w) : i = j := by
  by_contra diff
  have pair : ∀ a b : Fin 5, a ≠ b → ∃ u v m : Fin 5, (u = a ∨ u = a+1) ∧
      (v = b ∨ v = b+1) ∧ u ≠ v ∧ (cycleGraph 5).Adj u m ∧ (cycleGraph 5).Adj m v := by decide
  obtain ⟨u,v,m,hu,hv,huv,hum,hmv⟩ := pair i j diff
  have first : G.Adj (f u) w := by rcases hu with rfl|rfl <;> tauto
  have last : G.Adj (f v) w := by rcases hv with rfl|rfl <;> tauto
  exact (no4 _ _ _ _ first last.symm (f.toHom.map_adj hmv).symm
    (f.toHom.map_adj hum).symm).elim (fun e => huv (f.injective e)) (triangle_outside no4 f hi m)

private abbrev Label := Fin 5 ⊕ Fin 3

private def edgeIndex (i j k : Fin 5) : Fin 3 → Fin 5 := ![i,j,k]

private def circuit (i j k : Fin 5) (a : Fin 8) : Label :=
  let ring := (List.finRange 5).flatMap fun t =>
    [Sum.inl t] ++ (if t = i then [Sum.inr 0] else if t = j then [Sum.inr 1]
       else if t = k then [Sum.inr 2] else [])
  (ring[a.val]?).getD (Sum.inl 0)

private def linked (i j k : Fin 5) : Label → Label → Prop
  | .inl a, .inl b => (cycleGraph 5).Adj a b
  | .inl a, .inr b => a = edgeIndex i j k b ∨ a = edgeIndex i j k b + 1
  | .inr b, .inl a => a = edgeIndex i j k b ∨ a = edgeIndex i j k b + 1
  | .inr _, .inr _ => False

private instance (i j k : Fin 5) (a b : Label) : Decidable (linked i j k a b) := by
  cases a <;> cases b <;> dsimp [linked] <;> infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem circuit_spec : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
    ∀ a b : Fin 8, (circuit i j k a = circuit i j k b → a = b) ∧
      ((cycleGraph 8).Adj a b → linked i j k (circuit i j k a) (circuit i j k b)) := by decide

theorem octagon_of_three_triangular_edges {V : Type*} {G : SimpleGraph V}
    (no4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (f : (cycleGraph 5).Copy G)
    (tri : ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∀ a ∈ [i,j,k], ∃ z, G.Adj (f a) z ∧ G.Adj (f (a+1)) z)) : cycleGraph 8 ⊑ G := by
  obtain ⟨i,j,k,hij,hik,hjk,h⟩ := tri
  have ht (a : Fin 3) : ∃ z, EdgeTriangle f (edgeIndex i j k a) z := by
    apply h
    fin_cases a <;> simp [edgeIndex]
  choose w hw using ht
  let label : Label → V := Sum.elim f w
  have idx_inj : Function.Injective (edgeIndex i j k) := by
    intro a b eq
    fin_cases a <;> fin_cases b <;> simp_all [edgeIndex]
  have label_inj : Function.Injective label := by
    intro a b he
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (f.injective he)
      | inr b => exact (triangle_outside no4 f (hw b) a he.symm).elim
    | inr a =>
      cases b with
      | inl b => exact (triangle_outside no4 f (hw a) b he).elim
      | inr b =>
        have eq : w a = w b := he
        exact congrArg Sum.inr (idx_inj (triangle_unique_index no4 f (eq ▸ hw a) (hw b)))
  have step {a : Fin 5} {b : Fin 3}
      (p : a = edgeIndex i j k b ∨ a = edgeIndex i j k b+1) : G.Adj (f a) (w b) := by
    rcases p with rfl|rfl
    · exact (hw b).1
    · exact (hw b).2
  have adj {a b : Label} (hab : linked i j k a b) : G.Adj (label a) (label b) := by
    cases a with
    | inl a =>
      cases b with
      | inl b => exact f.toHom.map_adj hab
      | inr b => exact step hab
    | inr a =>
      cases b with
      | inl b => exact (step hab).symm
      | inr b => exact False.elim hab
  have spec := circuit_spec i j k hij hik hjk
  exact ⟨⟨⟨label ∘ circuit i j k, fun {a b} ab => adj ((spec a b).2 ab)⟩,
    fun {a b} eq => (spec a b).1 (label_inj eq)⟩⟩

end Pentagon64Finite

namespace Pentagon64Finite
open SimpleGraph Finset Function

-- The ring-to-copy conversion is from OMA reduction Erdos64.erdos_64.R4.
private theorem portRing {V : Type*} (G : SimpleGraph V) (l : List V)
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

private theorem portStep (i : Fin 5) : (cycleGraph 5).Adj i (i+1) := by
  revert i
  decide

/-- A four-edge path between adjacent vertices of a pentagon makes an octagon
when its three internal vertices are distinct and outside the pentagon. -/
private theorem portOctagon (c : (cycleGraph 5).Copy G) (i : Fin 5) {x z y : V}
    (hx : x ∉ Set.range c) (hy : y ∉ Set.range c) (hz : z ∉ Set.range c)
    (hxy : x ≠ y) (ex : G.Adj (c i) x) (ez : G.Adj x z)
    (ey : G.Adj z y) (ef : G.Adj y (c (i+1))) : cycleGraph 8 ⊑ G := by
  let f (k : Fin 5) := c (k+i)
  have hi : Injective f := fun a b h => add_right_cancel (c.injective h)
  have he (j : Fin 5) : G.Adj (f j) (f (j+1)) := by
    simpa [f, add_assoc, add_comm, add_left_comm] using c.toHom.map_adj (portStep (j+i))
  have nr {u : V} (hu : u ∉ Set.range c) (j : Fin 5) : u ≠ f j :=
    fun h => hu ⟨j+i,h.symm⟩
  have ex0 : G.Adj (f 0) x := by simpa [f] using ex
  have ef1 : G.Adj y (f 1) := by simpa [f, add_comm] using ef
  apply portRing G [x,z,y,f 1,f 2,f 3,f 4,f 0] (by simp)
  · simp [hxy, ez.ne, ey.ne, nr hx, nr hy, nr hz, hi.eq_iff]
  · simpa using And.intro ez (And.intro ey (And.intro ef1
      (And.intro (he 1) (And.intro (he 2) (And.intro (he 3) (he 4))))))
  · simpa using ex0

theorem portSquare (no4 : ¬ cycleGraph 4 ⊑ G)
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a) :
    a = c ∨ b = d := by
  by_contra! h
  apply no4
  apply portRing G [a,b,c,d] (by simp)
  · simp [ab.ne,bc.ne,cd.ne,da.ne.symm,h.1,h.2]
  · simp [ab,bc,cd]
  · simpa using da

def pentRim [DecidableEq V] (c : (cycleGraph 5).Copy G) : Finset V :=
  univ.image c

def pentPorts [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (c : (cycleGraph 5).Copy G) : Finset V :=
  (pentRim c).biUnion (fun v => G.neighborFinset v) \ pentRim c

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem port_rim_iff (c : (cycleGraph 5).Copy G) {y : V} :
    y ∈ pentRim c ↔ y ∈ Set.range c := by simp [pentRim,Set.mem_range]

private theorem portInfo (c : (cycleGraph 5).Copy G) {p : V} (hp : p ∈ pentPorts c) :
    p ∉ Set.range c ∧ ∃ i, G.Adj (c i) p := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hp
  obtain ⟨a,ha,had⟩ := mem_biUnion.mp hx
  obtain ⟨i,rfl⟩ := (port_rim_iff c).mp ha
  exact ⟨fun h => hn ((port_rim_iff c).mpr h), i, (G.mem_neighborFinset ..).mp had⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem two_ports_one_anchor (no4 : ¬ cycleGraph 4 ⊑ G) (c : (cycleGraph 5).Copy G)
    {y x z : V} (hy : y ∉ Set.range c) (yx : G.Adj y x) (yz : G.Adj y z)
    {i : Fin 5} (xi : G.Adj (c i) x) (zi : G.Adj (c i) z) : x = z :=
  (portSquare no4 yx.symm yz zi.symm xi).resolve_right (fun eq => hy ⟨i,eq.symm⟩)

theorem port_capacity (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    (c : (cycleGraph 5).Copy G) {y : V} (hy : y ∉ pentRim c) :
    (G.neighborFinset y ∩ pentPorts c).card ≤ 2 := by
  have out := mt (port_rim_iff c).mpr hy
  let S := G.neighborFinset y ∩ pentPorts c
  have info {p : V} (h : p ∈ S) : G.Adj y p ∧ p ∉ Set.range c ∧ ∃ i, G.Adj (c i) p :=
    ⟨(G.mem_neighborFinset ..).mp (mem_inter.mp h).1, portInfo c (mem_inter.mp h).2⟩
  have pair {p q : V} (pq : p ≠ q) (yp : G.Adj y p) (yq : G.Adj y q)
      (op : p ∉ Set.range c) (oq : q ∉ Set.range c) {a b : Fin 5}
      (ap : G.Adj (c a) p) (bq : G.Adj (c b) q) :
      a ≠ b ∧ a+1 ≠ b ∧ b+1 ≠ a := by
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      exact pq (two_ports_one_anchor no4 c out yp yq ap bq)
    · rintro rfl
      exact no8 (portOctagon c a op oq out pq ap yp.symm yq bq.symm)
    · rintro rfl
      exact no8 (portOctagon c b oq op out pq.symm bq yq.symm yp ap.symm)
  by_contra! h
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := two_lt_card_iff.mp h
  obtain ⟨yp,op,i,ip⟩ := info hp
  obtain ⟨yq,oq,j,jq⟩ := info hq
  obtain ⟨yr,or',k,kr⟩ := info hr
  have impossible : ∀ a b d : Fin 5, (a ≠ b ∧ a+1 ≠ b ∧ b+1 ≠ a) →
      (a ≠ d ∧ a+1 ≠ d ∧ d+1 ≠ a) → ¬(b ≠ d ∧ b+1 ≠ d ∧ d+1 ≠ b) := by decide
  exact impossible i j k (pair hpq yp yq op oq ip jq) (pair hpr yp yr op or' ip kr)
    (pair hqr yq yr oq or' jq kr)

theorem double_port_capacity (no4 : ¬ cycleGraph 4 ⊑ G)
    (c : (cycleGraph 5).Copy G) {y : V} (hy : y ∉ pentRim c)
    (hd : 2 ≤ (G.neighborFinset y ∩ pentRim c).card) :
    (G.neighborFinset y ∩ pentPorts c).card ≤ 1 := by
  have out : y ∉ Set.range c := mt (port_rim_iff c).mpr hy
  obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp hd
  obtain ⟨i,rfl⟩ := (port_rim_iff c).mp (mem_inter.mp ha).2
  obtain ⟨j,rfl⟩ := (port_rim_iff c).mp (mem_inter.mp hb).2
  have yi := (G.mem_neighborFinset ..).mp (mem_inter.mp ha).1
  have yj := (G.mem_neighborFinset ..).mp (mem_inter.mp hb).1
  have ij : (cycleGraph 5).Adj i j := by
    by_contra nh
    have dist : ∀ a b : Fin 5, a ≠ b → ¬(cycleGraph 5).Adj a b →
      ∃ t, (cycleGraph 5).Adj a t ∧ (cycleGraph 5).Adj t b := by decide
    obtain ⟨t, at', tb⟩ := dist i j (fun eq => hab (congrArg c eq)) nh
    exact (portSquare no4 yi.symm yj (c.toHom.map_adj tb).symm
      (c.toHom.map_adj at').symm).elim hab (fun eq => out ⟨_,eq.symm⟩)
  have forbidden {p : V} (yp : G.Adj y p) (op : p ∉ Set.range c)
      {t l : Fin 5} (yl : G.Adj y (c l)) (tp : G.Adj (c t) p) :
      ¬(cycleGraph 5).Adj l t := by
    intro lt
    exact (portSquare no4 yp tp.symm (c.toHom.map_adj lt).symm yl.symm).elim
      (fun eq => out ⟨t,eq.symm⟩) (fun eq => op ⟨l,eq.symm⟩)
  have only : ∀ i j a b : Fin 5, (cycleGraph 5).Adj i j →
      ¬(cycleGraph 5).Adj i a → ¬(cycleGraph 5).Adj j a →
      ¬(cycleGraph 5).Adj i b → ¬(cycleGraph 5).Adj j b → a = b := by decide
  apply card_le_one_iff.mpr
  intro p q hp hq
  obtain ⟨op,a,ap⟩ := portInfo c (mem_inter.mp hp).2
  obtain ⟨oq,b,bq⟩ := portInfo c (mem_inter.mp hq).2
  have yp := (G.mem_neighborFinset ..).mp (mem_inter.mp hp).1
  have yq := (G.mem_neighborFinset ..).mp (mem_inter.mp hq).1
  obtain rfl := only i j a b ij (forbidden yp op yi ap) (forbidden yp op yj ap)
    (forbidden yq oq yi bq) (forbidden yq oq yj bq)
  exact two_ports_one_anchor no4 c out yp yq ap bq

end Pentagon64Finite

namespace Pentagon64Finite

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (c : (cycleGraph 5).Copy G)

private theorem mem_pentRim_iff {w : V} : w ∈ pentRim c ↔ ∃ i, c i = w := by
  simp [pentRim]

theorem rim_neighbor_card
    (sq : ∀ a u b v, G.Adj a u → G.Adj u b → G.Adj b v → G.Adj v a → a = b ∨ u = v)
    (c : (cycleGraph 5).Copy G) [Fintype V] [DecidableRel G.Adj] (i : Fin 5) :
    (G.neighborFinset (c i) ∩ pentRim c).card = 2 := by
  have same : G.neighborFinset (c i) ∩ pentRim c =
      ((cycleGraph 5).neighborFinset i).image c := by
    ext v
    constructor
    · intro h
      obtain ⟨hv,hr⟩ := mem_inter.mp h
      obtain ⟨j,rfl⟩ := (mem_pentRim_iff c).mp hr
      exact mem_image.mpr ⟨j, ((cycleGraph 5).mem_neighborFinset ..).mpr
        (pentagon_induced sq c ((G.mem_neighborFinset ..).mp hv)),rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr
        (c.toHom.map_adj (((cycleGraph 5).mem_neighborFinset ..).mp hj)),
        (mem_pentRim_iff c).mpr ⟨j,rfl⟩⟩
  rw [same,card_image_of_injective (f := (c : Fin 5 → V)) _ (fun _ _ h => c.injective h)]
  exact (by decide : ∀ j : Fin 5, ((cycleGraph 5).neighborFinset j).card = 2) i

private theorem adj_indices_of_outer
    (sq : ∀ a u b v, G.Adj a u → G.Adj u b → G.Adj b v → G.Adj v a → a = b ∨ u = v)
    (c : (cycleGraph 5).Copy G) {y : V} (hy : y ∉ pentRim c) {i j : Fin 5}
    (hij : i ≠ j) (hi : G.Adj y (c i)) (hj : G.Adj y (c j)) : (cycleGraph 5).Adj i j := by
  by_contra miss
  have short : ∀ a b : Fin 5, a ≠ b → ¬ (cycleGraph 5).Adj a b →
      ∃ t, (cycleGraph 5).Adj a t ∧ (cycleGraph 5).Adj t b := by decide
  obtain ⟨t,ht,ht'⟩ := short _ _ hij miss
  exact (sq y (c i) (c t) (c j) hi (c.toHom.map_adj ht)
    (c.toHom.map_adj ht') hj.symm).elim
    (fun h => hy ((mem_pentRim_iff c).mpr ⟨t,h.symm⟩)) (fun h => hij (c.injective h))

theorem outer_rim_neighbor_card_le_two
    (sq : ∀ a u b v, G.Adj a u → G.Adj u b → G.Adj b v → G.Adj v a → a = b ∨ u = v)
    (c : (cycleGraph 5).Copy G) [Fintype V] [DecidableRel G.Adj] {y : V}
    (hy : y ∉ pentRim c) : (G.neighborFinset y ∩ pentRim c).card ≤ 2 := by
  by_contra! tooMany
  obtain ⟨a,b,d,ha,hb,hd,hab,had,hbd⟩ := two_lt_card_iff.mp tooMany
  obtain ⟨i,rfl⟩ := (mem_pentRim_iff c).mp (mem_inter.mp ha).2
  obtain ⟨j,rfl⟩ := (mem_pentRim_iff c).mp (mem_inter.mp hb).2
  obtain ⟨k,rfl⟩ := (mem_pentRim_iff c).mp (mem_inter.mp hd).2
  have hi := (G.mem_neighborFinset ..).mp (mem_inter.mp ha).1
  have hj := (G.mem_neighborFinset ..).mp (mem_inter.mp hb).1
  have hk := (G.mem_neighborFinset ..).mp (mem_inter.mp hd).1
  have triFree : ∀ i j k : Fin 5, (cycleGraph 5).Adj i j → (cycleGraph 5).Adj i k →
      ¬ (cycleGraph 5).Adj j k := by decide
  exact triFree _ _ _
    (adj_indices_of_outer sq c hy (fun h => hab (congrArg c h)) hi hj)
    (adj_indices_of_outer sq c hy (fun h => had (congrArg c h)) hi hk)
    (adj_indices_of_outer sq c hy (fun h => hbd (congrArg c h)) hj hk)

theorem exists_edge_of_two_rim_neighbors
    (sq : ∀ a u b v, G.Adj a u → G.Adj u b → G.Adj b v → G.Adj v a → a = b ∨ u = v)
    (c : (cycleGraph 5).Copy G) [Fintype V] [DecidableRel G.Adj] {y : V}
    (hy : y ∉ pentRim c) (two : (G.neighborFinset y ∩ pentRim c).card = 2) :
    ∃ i : Fin 5, G.Adj (c i) y ∧ G.Adj (c (i+1)) y := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < (G.neighborFinset y ∩ pentRim c).card)
  obtain ⟨i,rfl⟩ := (mem_pentRim_iff c).mp (mem_inter.mp ha).2
  obtain ⟨j,rfl⟩ := (mem_pentRim_iff c).mp (mem_inter.mp hb).2
  have hi := (G.mem_neighborFinset ..).mp (mem_inter.mp ha).1
  have hj := (G.mem_neighborFinset ..).mp (mem_inter.mp hb).1
  have orient : ∀ i j : Fin 5, (cycleGraph 5).Adj i j → j = i+1 ∨ i = j+1 := by decide
  rcases orient _ _ (adj_indices_of_outer sq c hy (fun h => hab (congrArg c h)) hi hj) with eq | eq
  · exact ⟨i,hi.symm,eq ▸ hj.symm⟩
  · exact ⟨j,hj.symm,eq ▸ hi.symm⟩

theorem unique_edge_of_two_rim_neighbors
    (sq : ∀ a u b v, G.Adj a u → G.Adj u b → G.Adj b v → G.Adj v a → a = b ∨ u = v)
    (c : (cycleGraph 5).Copy G) [Fintype V] [DecidableRel G.Adj] {y : V}
    (hy : y ∉ pentRim c) (two : (G.neighborFinset y ∩ pentRim c).card = 2) :
    ∃! i : Fin 5, G.Adj (c i) y ∧ G.Adj (c (i+1)) y := by
  obtain ⟨i,hi⟩ := exists_edge_of_two_rim_neighbors sq c hy two
  exact ⟨i,hi,fun j hj => triangle_unique_index sq c hj hi⟩

theorem edge_tip_unique {W : Type*} {H : SimpleGraph W}
    (sq : ∀ a u b v, H.Adj a u → H.Adj u b → H.Adj b v → H.Adj v a → a = b ∨ u = v)
    (c : (cycleGraph 5).Copy H) {x y : W} {l : Fin 5}
    (hx : H.Adj (c l) x ∧ H.Adj (c (l+1)) x) (hy : H.Adj (c l) y ∧ H.Adj (c (l+1)) y) : x = y := by
  have diff : ∀ t : Fin 5, t ≠ t+1 := by decide
  exact (sq _ _ _ _ hx.1 hx.2.symm hy.2 hy.1.symm).resolve_left (c.injective.ne (diff _))

theorem double_ports_le_two
    (sq : ∀ a u b v, G.Adj a u → G.Adj u b → G.Adj b v → G.Adj v a → a = b ∨ u = v)
    (c : (cycleGraph 5).Copy G) [Fintype V] [DecidableRel G.Adj] (no8 : ¬ cycleGraph 8 ⊑ G) :
    (univ.filter (fun y => y ∉ pentRim c ∧ (G.neighborFinset y ∩ pentRim c).card = 2)).card ≤ 2 := by
  by_contra! tooMany
  obtain ⟨a,b,d,ha,hb,hd,hab,had,hbd⟩ := two_lt_card_iff.mp tooMany
  obtain ⟨i,hi⟩ := exists_edge_of_two_rim_neighbors sq c (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2
  obtain ⟨j,hj⟩ := exists_edge_of_two_rim_neighbors sq c (mem_filter.mp hb).2.1 (mem_filter.mp hb).2.2
  obtain ⟨k,hk⟩ := exists_edge_of_two_rim_neighbors sq c (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2
  apply no8 (octagon_of_three_triangular_edges sq c ⟨i,j,k,
    fun eq => hab (edge_tip_unique sq c hi (eq ▸ hj)),fun eq => had (edge_tip_unique sq c hi (eq ▸ hk)),
    fun eq => hbd (edge_tip_unique sq c hj (eq ▸ hk)),?_⟩)
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨a,hi⟩
  · exact ⟨b,hj⟩
  · exact ⟨d,hk⟩

end Pentagon64Finite

namespace Pentagon64Finite
open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

structure PentagonLabels (c : (cycleGraph 5).Copy G) where
  port : Fin 5 → Bool → V
  outside : ∀ i s, port i s ∉ Set.range c
  spoke : ∀ i s, G.Adj (c i) (port i s)
  cover : ∀ i z, z ∉ Set.range c → G.Adj (c i) z → ∃ s, port i s = z
  coincidence : ∀ i s j t, port i s = port j t ↔
    (i=j ∧ s=t) ∨
    (j=i+1 ∧ s=true ∧ t=false ∧ ∃ z, G.Adj (c i) z ∧ G.Adj (c j) z) ∨
    (i=j+1 ∧ s=false ∧ t=true ∧ ∃ z, G.Adj (c j) z ∧ G.Adj (c i) z)

private theorem orient_two [DecidableEq V] {A : Finset V} (card : A.card = 2) (L R : V → Prop)
    (uniqueL : ∀ x ∈ A, ∀ y ∈ A, L x → L y → x=y)
    (uniqueR : ∀ x ∈ A, ∀ y ∈ A, R x → R y → x=y)
    (dis : ∀ x ∈ A, L x → ¬R x) :
    ∃ l r, l ≠ r ∧ A={l,r} ∧ (∀ x ∈ A, L x → x=l) ∧ (∀ x ∈ A, R x → x=r) := by
  classical
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp card
  have hu : u ∈ A := by simp [eq]
  have hv : v ∈ A := by simp [eq]
  have ulv : L u → ¬L v := fun h k => uv (uniqueL _ hu _ hv h k)
  have urv : R u → ¬R v := fun h k => uv (uniqueR _ hu _ hv h k)
  have dua := dis _ hu
  have dva := dis _ hv
  have pair {x} (hx : x ∈ A) : x=u ∨ x=v := by simpa [eq] using hx
  by_cases swap : R u ∨ L v
  · refine ⟨v,u,uv.symm,by simpa [Finset.pair_comm] using eq,?_,?_⟩
    · intro x hx h
      rcases pair hx with rfl | rfl
      · tauto
      · rfl
    · intro x hx h
      rcases pair hx with rfl | rfl
      · rfl
      · tauto
  · refine ⟨u,v,uv,eq,?_,?_⟩
    · intro x hx h
      rcases pair hx with rfl | rfl
      · rfl
      · tauto
    · intro x hx h
      rcases pair hx with rfl | rfl
      · tauto
      · rfl

/-- Labels every off-cycle neighbour. At each root, false is reserved for the
tip on the preceding edge and true for the tip on the following edge. -/
theorem labels_of_pentagon [Fintype V] [DecidableRel G.Adj]
    (sq : ∀ a u b v, G.Adj a u → G.Adj u b → G.Adj b v → G.Adj v a → a = b ∨ u = v)
    (c : (cycleGraph 5).Copy G) (deg : ∀ i, G.degree (c i) = 4) :
    Nonempty (PentagonLabels c) := by
  classical
  let rim := univ.image c
  let A (i : Fin 5) := G.neighborFinset (c i) \ rim
  have rimEq {x : V} : x ∈ rim ↔ x ∈ Set.range c := by simp [rim,Set.mem_range]
  have spokeEq {x : V} {i : Fin 5} : x ∈ A i ↔ G.Adj (c i) x ∧ x ∉ Set.range c := by
    simp only [A,mem_sdiff,mem_neighborFinset,rimEq]
  have step : ∀ i : Fin 5, (cycleGraph 5).Adj i (i+1) ∧ (cycleGraph 5).Adj i (i-1) := by decide
  have neq : ∀ i : Fin 5, i ≠ i+1 ∧ i ≠ i-1 ∧ i-1 ≠ i+1 := by decide
  have induced {i j : Fin 5} (h : G.Adj (c i) (c j)) : (cycleGraph 5).Adj i j := by
    by_contra no
    have chord : ∀ a b : Fin 5, a ≠ b → ¬ (cycleGraph 5).Adj a b →
        ∃ k l : Fin 5, (cycleGraph 5).Adj b k ∧ (cycleGraph 5).Adj k l ∧
        (cycleGraph 5).Adj l a ∧ a ≠ k ∧ b ≠ l := by decide
    obtain ⟨k,l,jk,kl,li,ik,jl⟩ := chord i j (fun eq => h.ne (congrArg c eq)) no
    exact (sq _ _ _ _ h (c.toHom.map_adj jk) (c.toHom.map_adj kl) (c.toHom.map_adj li)).elim
      (fun e => ik (c.injective e)) (fun e => jl (c.injective e))
  have tipOut {i : Fin 5} {z : V} (h : G.Adj (c i) z) (k : G.Adj (c (i+1)) z) : z ∉ Set.range c := by
    rintro ⟨t,rfl⟩
    have no : ∀ a b : Fin 5, (cycleGraph 5).Adj a b → ¬(cycleGraph 5).Adj (a+1) b := by decide
    exact no _ _ (induced h) (induced k)
  have cardA (i : Fin 5) : (A i).card = 2 := by
    have eq : G.neighborFinset (c i) ∩ rim = ((cycleGraph 5).neighborFinset i).image c := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,rfl⟩ := rimEq.mp (mem_inter.mp hx).2
        exact mem_image.mpr ⟨j,((cycleGraph 5).mem_neighborFinset _ _).mpr
          (induced ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1)),rfl⟩
      · intro h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (c.toHom.map_adj
          (((cycleGraph 5).mem_neighborFinset _ _).mp hj)),rimEq.mpr ⟨_,rfl⟩⟩
    have sum := card_inter_add_card_sdiff (G.neighborFinset (c i)) rim
    rw [eq,card_image_of_injective _ (show Function.Injective (⇑c) from c.injective),
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, deg] at sum
    have two : ∀ i : Fin 5, (cycleGraph 5).degree i = 2 := by decide
    rw [two] at sum
    change (G.neighborFinset (c i) \ rim).card = 2
    omega
  have common {i j : Fin 5} (ne : i ≠ j) {x y : V} (ix : G.Adj (c i) x)
      (jx : G.Adj (c j) x) (iy : G.Adj (c i) y) (jy : G.Adj (c j) y) : x=y :=
    (sq _ _ _ _ ix jx.symm jy iy.symm).resolve_left (c.injective.ne ne)
  have row (i : Fin 5) := orient_two (cardA i) (G.Adj (c (i-1))) (G.Adj (c (i+1)))
    (fun _ hx _ hy h k => common (neq i).2.1 (spokeEq.mp hx).1 h (spokeEq.mp hy).1 k)
    (fun _ hx _ hy h k => common (neq i).1 (spokeEq.mp hx).1 h (spokeEq.mp hy).1 k)
    (fun x hx h k => by
      have eq := common (neq i).2.2 h k (c.toHom.map_adj (step i).2).symm (c.toHom.map_adj (step i).1).symm
      exact (spokeEq.mp hx).2 ⟨_,eq.symm⟩)
  choose l r neqLR rowEq left right using row
  let p (i : Fin 5) (b : Bool) := if b then r i else l i
  have portMem (i s) : p i s ∈ A i := by cases s <;> simp [p,rowEq]
  have inject (i : Fin 5) : Function.Injective (p i) := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (neqLR i h).elim
    · exact (neqLR i h.symm).elim
    · rfl
  have meet {i j : Fin 5} {s t : Bool} (hij : j = i+1) (eq : p i s = p j t) :
      s=true ∧ t=false ∧ ∃ z, G.Adj (c i) z ∧ G.Adj (c j) z := by
    subst j
    have hi := (spokeEq.mp (portMem i s)).1
    have hj := (spokeEq.mp (portMem (i+1) t)).1
    have xR := right i _ (portMem i s) (eq ▸ hj)
    have back : G.Adj (c ((i+1)-1)) (p (i+1) t) := by simpa only [add_sub_cancel_right,← eq] using hi
    have xL := left (i+1) _ (portMem (i+1) t) back
    exact ⟨inject i (show p i s = p i true from xR),
      inject (i+1) (show p (i+1) t = p (i+1) false from xL),_,hi,eq ▸ hj⟩
  have matchEdge {i j : Fin 5} (hij : j=i+1) {z : V} (iz : G.Adj (c i) z)
      (jz : G.Adj (c j) z) : p i true = p j false := by
    subst j
    have hz := tipOut iz jz
    have h := right i _ (spokeEq.mpr ⟨iz,hz⟩) jz
    have j := left (i+1) z (spokeEq.mpr ⟨jz,hz⟩) (by simpa using iz)
    exact h.symm.trans j
  refine ⟨⟨p,fun i s => (spokeEq.mp (portMem i s)).2,fun i s => (spokeEq.mp (portMem i s)).1,?_,?_⟩⟩
  · intro i z hz adj
    have mem := spokeEq.mpr ⟨adj,hz⟩
    rw [rowEq] at mem
    rcases mem_insert.mp mem with h|h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,(mem_singleton.mp h).symm⟩
  · intro i s j t
    constructor
    · intro eq
      by_cases same : i=j
      · subst j
        exact Or.inl ⟨rfl,inject i eq⟩
      have pair : j=i+1 ∨ i=j+1 := by
        by_contra! fail
        have dist : ∀ i j : Fin 5, i ≠ j → j ≠ i+1 → i ≠ j+1 →
            ∃ k, (cycleGraph 5).Adj i k ∧ (cycleGraph 5).Adj j k := by decide
        obtain ⟨k,ik,jk⟩ := dist i j same fail.1 fail.2
        have e := common same (spokeEq.mp (portMem i s)).1 (eq ▸ (spokeEq.mp (portMem j t)).1)
          (c.toHom.map_adj ik) (c.toHom.map_adj jk)
        exact (spokeEq.mp (portMem i s)).2 ⟨_,e.symm⟩
      rcases pair with h|h
      · exact Or.inr (Or.inl ⟨h,meet h eq⟩)
      · obtain ⟨ht,hs,z,hz,jz⟩ := meet h eq.symm
        exact Or.inr (Or.inr ⟨h,hs,ht,z,hz,jz⟩)
    · rintro (⟨rfl,rfl⟩|⟨h,rfl,rfl,z,hz,jz⟩|⟨h,rfl,rfl,z,hz,jz⟩)
      · rfl
      · exact matchEdge h hz jz
      · exact (matchEdge h hz jz).symm

end Pentagon64Finite

namespace Pentagon64Finite
open SimpleGraph Finset

def pentLeft (i : Fin 5) : Fin 15 := ⟨5+2*i.val,by omega⟩
def pentRight (i : Fin 5) : Fin 15 := ⟨6+2*i.val,by omega⟩
def pentCorner (i : Fin 5) : Fin 15 := ⟨i.val,by omega⟩

def pentActive (mark : Fin 5 → Bool) (x : Fin 15) : Bool :=
  !(List.finRange 5).any fun i => mark i && (x == pentRight i)

def pentLivePorts (mark : Fin 5 → Bool) : Finset (Fin 15) :=
  univ.filter fun x => 5 ≤ x.val ∧ pentActive mark x = true

def pentPairs (mark : Fin 5 → Bool) : Finset (Fin 15 × Fin 15) :=
  (pentLivePorts mark ×ˢ pentLivePorts mark).filter (fun e => e.1 < e.2)

def pentMarkCount (mark : Fin 5 → Bool) : ℕ :=
  (univ.filter (fun i => mark i = true)).card

def pentAdjacentMarks (mark : Fin 5 → Bool) : Bool :=
  (List.finRange 5).any fun i => mark i && mark (i+1)

def pentLimit (mark : Fin 5 → Bool) : ℕ :=
  if pentMarkCount mark = 0 then 6 else if pentMarkCount mark = 1 then 4 else
    if pentAdjacentMarks mark then 3 else 2

def pentTarget (mark : Fin 5 → Bool) (i : Fin 5) : Fin 15 :=
  if mark i then pentLeft (i+1) else pentRight i

def pentBase (mark : Fin 5 → Bool) (x y : Fin 15) : Bool :=
  (List.finRange 5).any fun i =>
    let root := pentCorner i
    let ends := [pentCorner (i+1), pentLeft i, pentTarget mark i]
    (x == root && ends.contains y) || (y == root && ends.contains x)

end Pentagon64Finite



namespace Pentagon64Finite.CollarBound
open Finset

abbrev Clause := List Nat

/-- A forbidden clause contained in the proposed set of selected edge numbers. -/
def rejects (clauses : List Clause) (chosen : List Nat) : Bool :=
  clauses.any fun q => q.all (fun e => chosen.contains e)

inductive Tree where
  | cover (groups : List (List Nat))
  | split (edge : Nat) (absent present : Tree)

def leafOK (domain : List Nat) (clauses : List Clause) (pos neg : List Nat)
    (limit : Nat) (groups : List (List Nat)) : Bool :=
  decide (groups.length ≤ limit) &&
  (domain.all fun e => neg.contains e || (groups.any fun g => g.contains e) ||
      rejects clauses (e :: pos)) &&
  (groups.all fun g => g.all fun a => g.all fun b =>
      (a == b) || rejects clauses (a :: b :: pos))

def checkTree (domain : List Nat) (clauses : List Clause) (limit : Nat) :
    Tree → List Nat → List Nat → Bool
  | .cover groups, pos, neg => leafOK domain clauses pos neg limit groups
  | .split e l r, pos, neg =>
      checkTree domain clauses limit l pos (e::neg) &&
      checkTree domain clauses limit r (e::pos) neg

private theorem card_covered (S : Finset Nat) (groups : List (List Nat))
    (cover : ∀ x ∈ S, ∃ g ∈ groups, x ∈ g)
    (single : ∀ g ∈ groups, ∀ a ∈ g, ∀ b ∈ g, a ∈ S → b ∈ S → a = b) :
    S.card ≤ groups.length := by
  induction groups generalizing S with
  | nil =>
    have : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨g,hg,_⟩ := cover x hx
      exact List.not_mem_nil hg
    simp [this]
  | cons g gs ih =>
    let T := S \ g.toFinset
    have rest : T.card ≤ gs.length := by
      apply ih
      · intro x hx
        obtain ⟨h,hh⟩ := mem_sdiff.mp hx
        obtain ⟨q,hq,hxq⟩ := cover x h
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (hh (List.mem_toFinset.mpr hxq)).elim
        · exact ⟨_,hq,hxq⟩
      · intro q hq a ha b hb aa bb
        exact single q (List.mem_cons_of_mem _ hq) a ha b hb
          (mem_sdiff.mp aa).1 (mem_sdiff.mp bb).1
    have one : (S ∩ g.toFinset).card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro a b ha hb
      exact single g List.mem_cons_self a (List.mem_toFinset.mp (mem_inter.mp ha).2)
        b (List.mem_toFinset.mp (mem_inter.mp hb).2) (mem_inter.mp ha).1 (mem_inter.mp hb).1
    have eq := card_sdiff_add_card_inter S g.toFinset
    change (S \ g.toFinset).card ≤ _ at rest
    simp only [List.length_cons]
    omega

theorem checkTree_sound (domain : List Nat) (clauses : List Clause) (limit : Nat)
    (t : Tree) (S : Finset Nat) (sub : ∀ e ∈ S, e ∈ domain)
    (free : ∀ q ∈ clauses, ¬ ∀ e ∈ q, e ∈ S) (pos neg : List Nat)
    (hp : ∀ e ∈ pos, e ∈ S) (hn : ∀ e ∈ neg, e ∉ S)
    (ok : checkTree domain clauses limit t pos neg = true) : S.card ≤ limit := by
  have ban (l : List Nat) (h : rejects clauses l = true) (atS : ∀ e ∈ l, e ∈ S) : False := by
    obtain ⟨q,hq,h⟩ := List.any_eq_true.mp h
    exact free q hq (fun e he => atS e (List.contains_iff_mem.mp ((List.all_eq_true.mp h) e he)))
  induction t generalizing pos neg with
  | split e l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    by_cases he : e ∈ S
    · exact ir (e::pos) neg (by simpa [he] using hp) hn hr
    · exact il pos (e::neg) hp (by simpa [he] using hn) hl
  | cover groups =>
    change leafOK domain clauses pos neg limit groups = true at ok
    simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at ok
    apply le_trans (card_covered S groups ?_ ?_) ok.1.1
    · intro x hx
      rcases ok.1.2 x (sub x hx) with (hnx | hg) | impossible
      · exact (hn _ hnx hx).elim
      · exact hg
      · exact (ban _ impossible (by simpa [hx] using hp)).elim
    · intro g hg a ha b hb aa bb
      rcases ok.2 g hg a ha b hb with eq | impossible
      · exact eq
      · exact (ban _ impossible (by simpa [aa,bb] using hp)).elim

end Pentagon64Finite.CollarBound

namespace Pentagon64Finite.CollarBound
open Finset SimpleGraph

def edgeNumber (a b : Fin 15) : Nat := min a.val b.val * 16 + max a.val b.val

structure Rule where
  clause : Clause
  ring : List (Fin 15)

structure Deck where
  domain : List Nat
  rules : List Rule
  tree : Tree

def scan (m : Fin 5 → Bool) (r : Rule) (n : Nat) [NeZero n] : Bool :=
  (r.ring.length == n) && decide r.ring.Nodup && (r.ring.all (pentActive m)) &&
    (List.finRange n).all fun i =>
      let u := (r.ring[i.val]?).getD 0
      let v := (r.ring[(i+1 : Fin n).val]?).getD 0
      pentBase m u v || r.clause.contains (edgeNumber u v)

def ruleOK (m : Fin 5 → Bool) (r : Rule) := scan m r 4 || scan m r 8

def coversDomain (m : Fin 5 → Bool) (d : Deck) : Bool :=
  (List.finRange 15).all fun i => (List.finRange 15).all fun j =>
    decide (i ∈ pentLivePorts m → j ∈ pentLivePorts m → i < j → edgeNumber i j ∈ d.domain)

def verify (m : Fin 5 → Bool) (d : Deck) : Bool :=
  coversDomain m d && (d.rules.all (ruleOK m)) &&
    checkTree d.domain (d.rules.map Rule.clause) (pentLimit m) d.tree [] []

private theorem scan_sound {V : Type*} {G : SimpleGraph V}
    (m : Fin 5 → Bool) (f : Fin 15 → V)
    (inj : ∀ i j, pentActive m i = true → pentActive m j = true → f i = f j → i=j)
    (base : ∀ i j, pentBase m i j = true → G.Adj (f i) (f j))
    (n : Nat) [NeZero n] (next : ∀ i j : Fin n, (cycleGraph n).Adj i j → i+1=j ∨ j+1=i)
    (r : Rule) (ok : scan m r n = true)
    (present : ∀ u v, edgeNumber u v ∈ r.clause → G.Adj (f u) (f v)) : cycleGraph n ⊑ G := by
  simp only [scan, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies, Bool.or_eq_true, List.contains_iff_mem] at ok
  let ix (i : Fin n) : Fin r.ring.length := Fin.cast ok.1.1.1.symm i
  let idx (i : Fin n) := r.ring.get (ix i)
  have atIndex (i : Fin n) : (r.ring[i.val]?).getD 0 = idx i := by
    simp [idx,ix,List.getElem?_eq_getElem (l := r.ring) (i := i.val) (by have := i.isLt; omega)]
  have active (i : Fin n) := ok.1.2 (idx i) (r.ring.get_mem (ix i))
  have edge (i : Fin n) : G.Adj (f (idx i)) (f (idx (i+1))) := by
    have h := ok.2 i
    simp only [atIndex] at h
    exact h.elim (base _ _) (present _ _)
  refine ⟨⟨⟨f ∘ idx, ?_⟩,?_⟩⟩
  · intro i j h
    change G.Adj (f (idx i)) (f (idx j))
    rcases next i j h with h | h
    · simpa only [← h] using edge i
    · simpa only [← h] using (edge j).symm
  · intro i j h
    have eq := inj _ _ (active i) (active j) h
    exact Fin.ext (congrArg (fun t : Fin r.ring.length => t.val) (ok.1.1.2.injective_get eq))

private theorem sameNumber {a b c d : Fin 15} (ord : a < b) (eq : edgeNumber a b = edgeNumber c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hlt : a.val < b.val := ord
  simp only [edgeNumber, Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le] at eq
  by_cases cd : c.val ≤ d.val
  · rw [Nat.min_eq_left cd,Nat.max_eq_right cd] at eq
    left
    constructor <;> apply Fin.ext <;> omega
  · have dc : d.val ≤ c.val := by omega
    rw [Nat.min_eq_right dc,Nat.max_eq_left dc] at eq
    right
    constructor <;> apply Fin.ext <;> omega

theorem verify_sound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (m : Fin 5 → Bool) (f : Fin 15 → V)
    (inj : ∀ i j, pentActive m i = true → pentActive m j = true → f i = f j → i=j)
    (base : ∀ i j, pentBase m i j = true → G.Adj (f i) (f j))
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) (d : Deck) (ok : verify m d = true) :
    ((pentPairs m).filter (fun e => G.Adj (f e.1) (f e.2))).card ≤ pentLimit m := by
  let E := (pentPairs m).filter (fun e => G.Adj (f e.1) (f e.2))
  let key (e : Fin 15 × Fin 15) := edgeNumber e.1 e.2
  let S := E.image key
  have ord {e} (he : e ∈ E) : e.1 < e.2 := (mem_filter.mp (mem_filter.mp he).1).2
  have eq : S.card = E.card := by
    apply card_image_iff.mpr
    intro e he z hz hz'
    rcases sameNumber (ord he) hz' with q | q
    · exact Prod.ext q.1 q.2
    · have h₁ := ord he
      have h₂ := ord hz
      rw [q.1,q.2] at h₁
      exact (h₁.asymm h₂).elim
  simp only [verify, Bool.and_eq_true, List.all_eq_true] at ok
  have domain : ∀ n ∈ S, n ∈ d.domain := by
    intro n hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hn
    have pairs := (mem_product.mp (mem_filter.mp (mem_filter.mp he).1).1)
    have cov := ok.1.1
    simp only [coversDomain, List.all_eq_true, List.mem_finRange,true_implies,decide_eq_true_eq] at cov
    exact cov _ _ pairs.1 pairs.2 (ord he)
  have free : ∀ q ∈ d.rules.map Rule.clause, ¬ ∀ e ∈ q, e ∈ S := by
    intro q hq h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have allEdges (a b) (hab : edgeNumber a b ∈ r.clause) : G.Adj (f a) (f b) := by
      obtain ⟨e,he,heq⟩ := mem_image.mp (h _ hab)
      have adj := (mem_filter.mp he).2
      rcases sameNumber (ord he) heq with ⟨u,v⟩|⟨u,v⟩
      · simpa only [←u,←v] using adj
      · simpa only [←u,←v] using adj.symm
    rcases Bool.or_eq_true_iff.mp (ok.1.2 r hr) with a | a
    · exact no4 (scan_sound m f inj base 4 (by decide) r a allEdges)
    · exact no8 (scan_sound m f inj base 8 (by decide) r a allEdges)
  exact eq ▸ checkTree_sound d.domain _ _ d.tree S domain free [] [] (by simp) (by simp) ok.2

end Pentagon64Finite.CollarBound

namespace Pentagon64Finite.CollarBound
open SimpleGraph Finset
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern0 : Fin 5 → Bool := ![false,false,false,false,false]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck0 : Deck := ⟨[86,87,88,89,90,91,92,93,94,103,104,105,106,107,108,109,110,120,121,122,123,124,125,126,137,138,139,140,141,142,154,155,156,157,158,171,172,173,174,188,189,190,205,206,222], [
  ⟨[87],[0,1,7,5]⟩,
  ⟨[88],[0,1,8,5]⟩,
  ⟨[93],[0,4,13,5]⟩,
  ⟨[94],[0,4,14,5]⟩,
  ⟨[103],[0,1,7,6]⟩,
  ⟨[104],[0,1,8,6]⟩,
  ⟨[109],[0,4,13,6]⟩,
  ⟨[110],[0,4,14,6]⟩,
  ⟨[121],[1,2,9,7]⟩,
  ⟨[122],[1,2,10,7]⟩,
  ⟨[137],[1,2,9,8]⟩,
  ⟨[138],[1,2,10,8]⟩,
  ⟨[155],[2,3,11,9]⟩,
  ⟨[156],[2,3,12,9]⟩,
  ⟨[171],[2,10,11,3]⟩,
  ⟨[172],[2,10,12,3]⟩,
  ⟨[189],[3,4,13,11]⟩,
  ⟨[190],[3,4,14,11]⟩,
  ⟨[205],[3,4,13,12]⟩,
  ⟨[206],[3,4,14,12]⟩,
  ⟨[154,158,222],[0,1,2,10,9,14,13,4]⟩,
  ⟨[141,173],[0,1,8,13,10,2,3,4]⟩,
  ⟨[141,154,158],[1,2,10,9,14,4,13,8]⟩,
  ⟨[120,141,222],[1,2,3,4,14,13,8,7]⟩,
  ⟨[126,158],[0,1,7,14,9,2,3,4]⟩,
  ⟨[120,126,222],[1,2,3,4,13,14,7,8]⟩,
  ⟨[126,174],[0,1,7,14,10,2,3,4]⟩,
  ⟨[158,174],[2,10,14,9]⟩,
  ⟨[173,174],[4,13,10,14]⟩,
  ⟨[120,141,174],[1,2,10,14,4,13,8,7]⟩,
  ⟨[154,174,222],[0,1,2,9,10,14,13,4]⟩,
  ⟨[141,157],[0,1,8,13,9,2,3,4]⟩,
  ⟨[157,158],[4,13,9,14]⟩,
  ⟨[157,173],[2,10,13,9]⟩,
  ⟨[120,126,157],[1,2,9,13,4,14,7,8]⟩,
  ⟨[154,157,222],[0,1,2,10,9,13,14,4]⟩,
  ⟨[126,142],[1,8,14,7]⟩,
  ⟨[141,142],[4,13,8,14]⟩,
  ⟨[142,158],[0,1,8,14,9,2,3,4]⟩,
  ⟨[142,174],[0,1,8,14,10,2,3,4]⟩,
  ⟨[120,142,222],[1,2,3,4,13,14,8,7]⟩,
  ⟨[142,154,157],[1,2,10,9,13,4,14,8]⟩,
  ⟨[142,154,173],[1,2,9,10,13,4,14,8]⟩,
  ⟨[125,126],[4,13,7,14]⟩,
  ⟨[125,141],[1,8,13,7]⟩,
  ⟨[125,157],[0,1,7,13,9,2,3,4]⟩,
  ⟨[125,173],[0,1,7,13,10,2,3,4]⟩,
  ⟨[120,125,222],[1,2,3,4,14,13,7,8]⟩,
  ⟨[139,141],[0,1,2,3,11,8,13,4]⟩,
  ⟨[139,142],[0,1,2,3,11,8,14,4]⟩,
  ⟨[139,157],[1,2,9,13,4,3,11,8]⟩,
  ⟨[139,158],[1,2,9,14,4,3,11,8]⟩,
  ⟨[139,173],[1,2,10,13,4,3,11,8]⟩,
  ⟨[139,174],[1,2,10,14,4,3,11,8]⟩,
  ⟨[120,139,188],[0,1,7,8,11,12,3,4]⟩,
  ⟨[125,139,222],[1,8,11,3,4,14,13,7]⟩,
  ⟨[126,139,222],[1,8,11,3,4,13,14,7]⟩,
  ⟨[124,125],[0,1,2,3,12,7,13,4]⟩,
  ⟨[124,126],[0,1,2,3,12,7,14,4]⟩,
  ⟨[124,157],[1,2,9,13,4,3,12,7]⟩,
  ⟨[124,158],[1,2,9,14,4,3,12,7]⟩,
  ⟨[124,173],[1,2,10,13,4,3,12,7]⟩,
  ⟨[124,174],[1,2,10,14,4,3,12,7]⟩,
  ⟨[120,124,188],[0,1,8,7,12,11,3,4]⟩,
  ⟨[124,140],[1,8,12,7]⟩,
  ⟨[139,140],[3,12,8,11]⟩,
  ⟨[140,141],[0,1,2,3,12,8,13,4]⟩,
  ⟨[140,142],[0,1,2,3,12,8,14,4]⟩,
  ⟨[140,157],[1,2,9,13,4,3,12,8]⟩,
  ⟨[140,158],[1,2,9,14,4,3,12,8]⟩,
  ⟨[140,173],[1,2,10,13,4,3,12,8]⟩,
  ⟨[140,174],[1,2,10,14,4,3,12,8]⟩,
  ⟨[120,140,188],[0,1,7,8,12,11,3,4]⟩,
  ⟨[125,140,222],[1,8,12,3,4,14,13,7]⟩,
  ⟨[126,140,222],[1,8,12,3,4,13,14,7]⟩,
  ⟨[123,124],[3,12,7,11]⟩,
  ⟨[123,125],[0,1,2,3,11,7,13,4]⟩,
  ⟨[123,126],[0,1,2,3,11,7,14,4]⟩,
  ⟨[123,139],[1,8,11,7]⟩,
  ⟨[123,157],[1,2,9,13,4,3,11,7]⟩,
  ⟨[123,158],[1,2,9,14,4,3,11,7]⟩,
  ⟨[123,173],[1,2,10,13,4,3,11,7]⟩,
  ⟨[123,174],[1,2,10,14,4,3,11,7]⟩,
  ⟨[120,123,188],[0,1,8,7,11,12,3,4]⟩,
  ⟨[107,123],[0,4,3,2,1,7,11,6]⟩,
  ⟨[107,125],[0,1,7,13,4,3,11,6]⟩,
  ⟨[107,126],[0,1,7,14,4,3,11,6]⟩,
  ⟨[107,139],[0,4,3,2,1,8,11,6]⟩,
  ⟨[107,141],[0,1,8,13,4,3,11,6]⟩,
  ⟨[107,142],[0,1,8,14,4,3,11,6]⟩,
  ⟨[107,157],[0,4,13,9,2,3,11,6]⟩,
  ⟨[107,158],[0,4,14,9,2,3,11,6]⟩,
  ⟨[107,173],[0,4,13,10,2,3,11,6]⟩,
  ⟨[107,174],[0,4,14,10,2,3,11,6]⟩,
  ⟨[86,107,188],[0,1,2,3,12,11,6,5]⟩,
  ⟨[107,120,124],[0,1,8,7,12,3,11,6]⟩,
  ⟨[107,120,140],[0,1,7,8,12,3,11,6]⟩,
  ⟨[92,124],[0,4,3,2,1,7,12,5]⟩,
  ⟨[92,125],[0,1,7,13,4,3,12,5]⟩,
  ⟨[92,126],[0,1,7,14,4,3,12,5]⟩,
  ⟨[92,140],[0,4,3,2,1,8,12,5]⟩,
  ⟨[92,141],[0,1,8,13,4,3,12,5]⟩,
  ⟨[92,142],[0,1,8,14,4,3,12,5]⟩,
  ⟨[92,157],[0,4,13,9,2,3,12,5]⟩,
  ⟨[92,158],[0,4,14,9,2,3,12,5]⟩,
  ⟨[92,173],[0,4,13,10,2,3,12,5]⟩,
  ⟨[92,174],[0,4,14,10,2,3,12,5]⟩,
  ⟨[86,92,188],[0,1,2,3,11,12,5,6]⟩,
  ⟨[105,107],[0,1,2,9,6,11,3,4]⟩,
  ⟨[105,123],[0,1,7,11,3,2,9,6]⟩,
  ⟨[105,124],[0,1,7,12,3,2,9,6]⟩,
  ⟨[105,125],[0,4,13,7,1,2,9,6]⟩,
  ⟨[105,126],[0,4,14,7,1,2,9,6]⟩,
  ⟨[105,139],[0,1,8,11,3,2,9,6]⟩,
  ⟨[105,140],[0,1,8,12,3,2,9,6]⟩,
  ⟨[105,141],[0,4,13,8,1,2,9,6]⟩,
  ⟨[105,142],[0,4,14,8,1,2,9,6]⟩,
  ⟨[105,157],[0,1,2,3,4,13,9,6]⟩,
  ⟨[105,158],[0,1,2,3,4,14,9,6]⟩,
  ⟨[92,105,188],[0,6,9,2,3,11,12,5]⟩,
  ⟨[86,105,154],[0,4,3,2,10,9,6,5]⟩,
  ⟨[105,173,222],[0,4,14,13,10,2,9,6]⟩,
  ⟨[105,174,222],[0,4,13,14,10,2,9,6]⟩,
  ⟨[90,92],[0,1,2,10,5,12,3,4]⟩,
  ⟨[90,123],[0,1,7,11,3,2,10,5]⟩,
  ⟨[90,124],[0,1,7,12,3,2,10,5]⟩,
  ⟨[90,125],[0,4,13,7,1,2,10,5]⟩,
  ⟨[90,126],[0,4,14,7,1,2,10,5]⟩,
  ⟨[90,139],[0,1,8,11,3,2,10,5]⟩,
  ⟨[90,140],[0,1,8,12,3,2,10,5]⟩,
  ⟨[90,141],[0,4,13,8,1,2,10,5]⟩,
  ⟨[90,142],[0,4,14,8,1,2,10,5]⟩,
  ⟨[90,173],[0,1,2,3,4,13,10,5]⟩,
  ⟨[90,174],[0,1,2,3,4,14,10,5]⟩,
  ⟨[90,107,188],[0,6,11,12,3,2,10,5]⟩,
  ⟨[86,90,154],[0,4,3,2,9,10,5,6]⟩,
  ⟨[90,157,222],[0,4,14,13,9,2,10,5]⟩,
  ⟨[90,158,222],[0,4,13,14,9,2,10,5]⟩,
  ⟨[92,108],[0,6,12,5]⟩,
  ⟨[105,108],[0,1,2,9,6,12,3,4]⟩,
  ⟨[107,108],[3,12,6,11]⟩,
  ⟨[108,124],[0,4,3,2,1,7,12,6]⟩,
  ⟨[108,125],[0,1,7,13,4,3,12,6]⟩,
  ⟨[108,126],[0,1,7,14,4,3,12,6]⟩,
  ⟨[108,140],[0,4,3,2,1,8,12,6]⟩,
  ⟨[108,141],[0,1,8,13,4,3,12,6]⟩,
  ⟨[108,142],[0,1,8,14,4,3,12,6]⟩,
  ⟨[108,157],[0,4,13,9,2,3,12,6]⟩,
  ⟨[108,158],[0,4,14,9,2,3,12,6]⟩,
  ⟨[108,173],[0,4,13,10,2,3,12,6]⟩,
  ⟨[108,174],[0,4,14,10,2,3,12,6]⟩,
  ⟨[90,108,154],[0,6,12,3,2,9,10,5]⟩,
  ⟨[108,120,123],[0,1,8,7,11,3,12,6]⟩,
  ⟨[108,120,139],[0,1,7,8,11,3,12,6]⟩,
  ⟨[86,108,188],[0,1,2,3,11,12,6,5]⟩,
  ⟨[90,91],[0,1,2,10,5,11,3,4]⟩,
  ⟨[91,92],[3,12,5,11]⟩,
  ⟨[91,107],[0,6,11,5]⟩,
  ⟨[91,123],[0,4,3,2,1,7,11,5]⟩,
  ⟨[91,125],[0,1,7,13,4,3,11,5]⟩,
  ⟨[91,126],[0,1,7,14,4,3,11,5]⟩,
  ⟨[91,139],[0,4,3,2,1,8,11,5]⟩,
  ⟨[91,141],[0,1,8,13,4,3,11,5]⟩,
  ⟨[91,142],[0,1,8,14,4,3,11,5]⟩,
  ⟨[91,157],[0,4,13,9,2,3,11,5]⟩,
  ⟨[91,158],[0,4,14,9,2,3,11,5]⟩,
  ⟨[91,173],[0,4,13,10,2,3,11,5]⟩,
  ⟨[91,174],[0,4,14,10,2,3,11,5]⟩,
  ⟨[91,105,154],[0,6,9,10,2,3,11,5]⟩,
  ⟨[91,120,124],[0,1,8,7,12,3,11,5]⟩,
  ⟨[91,120,140],[0,1,7,8,12,3,11,5]⟩,
  ⟨[86,91,188],[0,1,2,3,12,11,5,6]⟩,
  ⟨[90,106],[0,6,10,5]⟩,
  ⟨[105,106],[2,10,6,9]⟩,
  ⟨[106,107],[0,1,2,10,6,11,3,4]⟩,
  ⟨[106,108],[0,1,2,10,6,12,3,4]⟩,
  ⟨[106,123],[0,1,7,11,3,2,10,6]⟩,
  ⟨[106,124],[0,1,7,12,3,2,10,6]⟩,
  ⟨[106,125],[0,4,13,7,1,2,10,6]⟩,
  ⟨[106,126],[0,4,14,7,1,2,10,6]⟩,
  ⟨[106,139],[0,1,8,11,3,2,10,6]⟩,
  ⟨[106,140],[0,1,8,12,3,2,10,6]⟩,
  ⟨[106,141],[0,4,13,8,1,2,10,6]⟩,
  ⟨[106,142],[0,4,14,8,1,2,10,6]⟩,
  ⟨[106,173],[0,1,2,3,4,13,10,6]⟩,
  ⟨[106,174],[0,1,2,3,4,14,10,6]⟩,
  ⟨[91,106,188],[0,6,10,2,3,12,11,5]⟩,
  ⟨[92,106,188],[0,6,10,2,3,11,12,5]⟩,
  ⟨[106,157,222],[0,4,14,13,9,2,10,6]⟩,
  ⟨[106,158,222],[0,4,13,14,9,2,10,6]⟩,
  ⟨[86,106,154],[0,4,3,2,9,10,6,5]⟩,
  ⟨[89,90],[2,10,5,9]⟩,
  ⟨[89,91],[0,1,2,9,5,11,3,4]⟩,
  ⟨[89,92],[0,1,2,9,5,12,3,4]⟩,
  ⟨[89,105],[0,6,9,5]⟩,
  ⟨[89,123],[0,1,7,11,3,2,9,5]⟩,
  ⟨[89,124],[0,1,7,12,3,2,9,5]⟩,
  ⟨[89,125],[0,4,13,7,1,2,9,5]⟩,
  ⟨[89,126],[0,4,14,7,1,2,9,5]⟩,
  ⟨[89,139],[0,1,8,11,3,2,9,5]⟩,
  ⟨[89,140],[0,1,8,12,3,2,9,5]⟩,
  ⟨[89,141],[0,4,13,8,1,2,9,5]⟩,
  ⟨[89,142],[0,4,14,8,1,2,9,5]⟩,
  ⟨[89,157],[0,1,2,3,4,13,9,5]⟩,
  ⟨[89,158],[0,1,2,3,4,14,9,5]⟩,
  ⟨[89,107,188],[0,6,11,12,3,2,9,5]⟩,
  ⟨[89,108,188],[0,6,12,11,3,2,9,5]⟩,
  ⟨[89,173,222],[0,4,14,13,10,2,9,5]⟩,
  ⟨[89,174,222],[0,4,13,14,10,2,9,5]⟩,
  ⟨[86,89,154],[0,4,3,2,10,9,5,6]⟩
  ],
(.split 89 (.split 106 (.split 91 (.split 108 (.split 90 (.split 105 (.split 92 (.split 107 (.split 123 (.split 140 (.split 124 (.split 139 (.split 125 (.split 142 (.split 157 (.split 174 (.split 126 (.split 141 (.split 86 (.cover [[120],[154],[158],[173],[188],[222]]) (.split 120 (.cover [[154],[158],[173],[188],[222],[86]]) (.split 154 (.cover [[158],[173],[188],[222],[86],[120]]) (.cover [[188],[158,222],[173],[86],[120],[154]])))) (.cover [[86],[188],[154,158],[222,120],[141]])) (.cover [[86],[188],[141,173],[154],[222,120],[126]])) (.cover [[86],[188],[120,141],[222,154],[174]])) (.cover [[86],[188],[120,126],[174],[222,154],[157]])) (.cover [[86],[188],[222,120],[154,157,173],[142]])) (.cover [[86],[188],[222,120],[142,158,174],[154],[125]])) (.cover [[86],[154],[120,188],[222,125,126],[139]])) (.cover [[86],[154],[120,188],[139,141,142],[222],[124]])) (.cover [[86],[154],[120,188],[222,125,126],[140]])) (.cover [[86],[154],[120,188],[140,141,142],[222],[123]])) (.cover [[154],[222],[188,86],[120,124,140],[107]])) (.cover [[154],[222],[188,86],[107,123,139],[120],[92]])) (.cover [[120],[188,92],[154,86],[222,173,174],[105]])) (.cover [[120],[188,107],[154,86],[222,157,158],[105],[90]])) (.cover [[222],[154,90],[120,123,139],[188,86],[108]])) (.cover [[222],[154,105],[120,124,140],[188,86],[108],[91]])) (.cover [[120],[188,91,92],[222,157,158],[86,154],[106]])) (.cover [[120],[188,107,108],[222,173,174],[86,154],[106],[89]]))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : verify pattern0 deck0 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern1 : Fin 5 → Bool := ![true,false,false,false,false]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck1 : Deck := ⟨[87,88,89,90,91,92,93,94,120,121,122,123,124,125,126,137,138,139,140,141,142,154,155,156,157,158,171,172,173,174,188,189,190,205,206,222], [
  ⟨[87],[0,1,7,5]⟩,
  ⟨[88],[0,1,8,5]⟩,
  ⟨[93],[0,7,1,2,3,4,13,5]⟩,
  ⟨[94],[0,7,1,2,3,4,14,5]⟩,
  ⟨[120],[0,1,8,7]⟩,
  ⟨[121],[1,2,9,7]⟩,
  ⟨[122],[1,2,10,7]⟩,
  ⟨[125],[0,7,13,4]⟩,
  ⟨[126],[0,7,14,4]⟩,
  ⟨[137],[0,7,1,8,9,2,3,4]⟩,
  ⟨[138],[0,7,1,8,10,2,3,4]⟩,
  ⟨[155],[0,7,1,2,9,11,3,4]⟩,
  ⟨[156],[0,7,1,2,9,12,3,4]⟩,
  ⟨[171],[0,7,1,2,10,11,3,4]⟩,
  ⟨[172],[0,7,1,2,10,12,3,4]⟩,
  ⟨[189],[0,7,1,2,3,11,13,4]⟩,
  ⟨[190],[0,7,1,2,3,11,14,4]⟩,
  ⟨[205],[0,7,1,2,3,12,13,4]⟩,
  ⟨[206],[0,7,1,2,3,12,14,4]⟩,
  ⟨[154,157],[0,7,1,2,10,9,13,4]⟩,
  ⟨[154,158],[0,7,1,2,10,9,14,4]⟩,
  ⟨[157,158],[4,13,9,14]⟩,
  ⟨[91,188],[0,7,1,2,3,12,11,5]⟩,
  ⟨[92,188],[0,7,1,2,3,11,12,5]⟩,
  ⟨[139,188],[0,7,1,8,11,12,3,4]⟩,
  ⟨[140,188],[0,7,1,8,12,11,3,4]⟩,
  ⟨[91,92],[3,12,5,11]⟩,
  ⟨[91,139],[0,4,3,2,1,8,11,5]⟩,
  ⟨[91,140],[0,7,1,8,12,3,11,5]⟩,
  ⟨[92,139],[0,7,1,8,11,3,12,5]⟩,
  ⟨[92,140],[0,4,3,2,1,8,12,5]⟩,
  ⟨[139,140],[3,12,8,11]⟩,
  ⟨[173,222],[0,7,1,2,10,13,14,4]⟩,
  ⟨[174,222],[0,7,1,2,10,14,13,4]⟩,
  ⟨[173,174],[4,13,10,14]⟩,
  ⟨[89,90],[2,10,5,9]⟩,
  ⟨[89,123],[0,1,7,11,3,2,9,5]⟩,
  ⟨[89,124],[0,1,7,12,3,2,9,5]⟩,
  ⟨[89,141],[0,4,13,8,1,2,9,5]⟩,
  ⟨[89,142],[0,4,14,8,1,2,9,5]⟩,
  ⟨[90,123],[0,1,7,11,3,2,10,5]⟩,
  ⟨[90,124],[0,1,7,12,3,2,10,5]⟩,
  ⟨[90,141],[0,4,13,8,1,2,10,5]⟩,
  ⟨[90,142],[0,4,14,8,1,2,10,5]⟩,
  ⟨[123,124],[3,12,7,11]⟩,
  ⟨[123,141],[0,1,8,13,4,3,11,7]⟩,
  ⟨[123,142],[0,1,8,14,4,3,11,7]⟩,
  ⟨[124,141],[0,1,8,13,4,3,12,7]⟩,
  ⟨[124,142],[0,1,8,14,4,3,12,7]⟩,
  ⟨[141,142],[4,13,8,14]⟩
  ],
(.cover [[154,157,158],[188,91,92,139,140],[222,173,174],[89,90,123,124,141,142]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : verify pattern1 deck1 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern2 : Fin 5 → Bool := ![false,true,false,false,false]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck2 : Deck := ⟨[86,87,89,90,91,92,93,94,103,105,106,107,108,109,110,121,122,123,124,125,126,154,155,156,157,158,171,172,173,174,188,189,190,205,206,222], [
  ⟨[87],[0,1,7,5]⟩,
  ⟨[89],[0,1,9,5]⟩,
  ⟨[93],[0,1,9,2,3,4,13,5]⟩,
  ⟨[94],[0,1,9,2,3,4,14,5]⟩,
  ⟨[103],[0,1,7,6]⟩,
  ⟨[105],[0,1,9,6]⟩,
  ⟨[109],[0,1,9,2,3,4,13,6]⟩,
  ⟨[110],[0,1,9,2,3,4,14,6]⟩,
  ⟨[121],[1,2,9,7]⟩,
  ⟨[122],[1,2,10,7]⟩,
  ⟨[154],[1,2,10,9]⟩,
  ⟨[155],[2,3,11,9]⟩,
  ⟨[156],[2,3,12,9]⟩,
  ⟨[171],[0,1,9,2,10,11,3,4]⟩,
  ⟨[172],[0,1,9,2,10,12,3,4]⟩,
  ⟨[189],[0,1,9,2,3,11,13,4]⟩,
  ⟨[190],[0,1,9,2,3,11,14,4]⟩,
  ⟨[205],[0,1,9,2,3,12,13,4]⟩,
  ⟨[206],[0,1,9,2,3,12,14,4]⟩,
  ⟨[86,91],[0,1,9,2,3,11,5,6]⟩,
  ⟨[86,92],[0,1,9,2,3,12,5,6]⟩,
  ⟨[91,92],[3,12,5,11]⟩,
  ⟨[107,188],[0,1,9,2,3,12,11,6]⟩,
  ⟨[108,188],[0,1,9,2,3,11,12,6]⟩,
  ⟨[107,108],[3,12,6,11]⟩,
  ⟨[125,222],[1,7,13,14,4,3,2,9]⟩,
  ⟨[126,222],[1,7,14,13,4,3,2,9]⟩,
  ⟨[173,222],[0,1,9,2,10,13,14,4]⟩,
  ⟨[174,222],[0,1,9,2,10,14,13,4]⟩,
  ⟨[125,126],[4,13,7,14]⟩,
  ⟨[125,173],[0,1,7,13,10,2,3,4]⟩,
  ⟨[125,174],[1,7,13,4,14,10,2,9]⟩,
  ⟨[126,173],[1,7,14,4,13,10,2,9]⟩,
  ⟨[126,174],[0,1,7,14,10,2,3,4]⟩,
  ⟨[173,174],[4,13,10,14]⟩,
  ⟨[90,106],[0,6,10,5]⟩,
  ⟨[90,123],[0,1,7,11,3,2,10,5]⟩,
  ⟨[90,124],[0,1,7,12,3,2,10,5]⟩,
  ⟨[90,157],[0,4,13,9,1,2,10,5]⟩,
  ⟨[90,158],[0,4,14,9,1,2,10,5]⟩,
  ⟨[106,123],[0,1,7,11,3,2,10,6]⟩,
  ⟨[106,124],[0,1,7,12,3,2,10,6]⟩,
  ⟨[106,157],[0,4,13,9,1,2,10,6]⟩,
  ⟨[106,158],[0,4,14,9,1,2,10,6]⟩,
  ⟨[123,124],[3,12,7,11]⟩,
  ⟨[123,157],[1,2,9,13,4,3,11,7]⟩,
  ⟨[123,158],[1,2,9,14,4,3,11,7]⟩,
  ⟨[124,157],[1,2,9,13,4,3,12,7]⟩,
  ⟨[124,158],[1,2,9,14,4,3,12,7]⟩,
  ⟨[157,158],[4,13,9,14]⟩
  ],
(.cover [[86,91,92],[188,107,108],[222,125,126,173,174],[90,106,123,124,157,158]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : verify pattern2 deck2 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern3 : Fin 5 → Bool := ![true,true,false,false,false]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck3 : Deck := ⟨[87,89,90,91,92,93,94,121,122,123,124,125,126,154,155,156,157,158,171,172,173,174,188,189,190,205,206,222], [
  ⟨[87],[0,1,7,5]⟩,
  ⟨[89],[0,1,9,5]⟩,
  ⟨[91],[0,7,1,9,2,3,11,5]⟩,
  ⟨[92],[0,7,1,9,2,3,12,5]⟩,
  ⟨[93],[0,1,9,2,3,4,13,5]⟩,
  ⟨[94],[0,1,9,2,3,4,14,5]⟩,
  ⟨[121],[0,1,9,7]⟩,
  ⟨[122],[1,2,10,7]⟩,
  ⟨[125],[0,1,9,2,3,4,13,7]⟩,
  ⟨[126],[0,1,9,2,3,4,14,7]⟩,
  ⟨[154],[0,7,1,9,10,2,3,4]⟩,
  ⟨[155],[0,7,1,2,9,11,3,4]⟩,
  ⟨[156],[0,7,1,2,9,12,3,4]⟩,
  ⟨[171],[0,1,9,2,10,11,3,4]⟩,
  ⟨[172],[0,1,9,2,10,12,3,4]⟩,
  ⟨[173],[0,7,1,9,2,10,13,4]⟩,
  ⟨[174],[0,7,1,9,2,10,14,4]⟩,
  ⟨[189],[0,1,9,2,3,11,13,4]⟩,
  ⟨[190],[0,1,9,2,3,11,14,4]⟩,
  ⟨[205],[0,1,9,2,3,12,13,4]⟩,
  ⟨[206],[0,1,9,2,3,12,14,4]⟩,
  ⟨[123,188],[0,1,9,2,3,12,11,7]⟩,
  ⟨[124,188],[0,1,9,2,3,11,12,7]⟩,
  ⟨[123,124],[3,12,7,11]⟩,
  ⟨[157,222],[0,7,1,2,9,13,14,4]⟩,
  ⟨[158,222],[0,7,1,2,9,14,13,4]⟩,
  ⟨[157,158],[4,13,9,14]⟩
  ],
(.cover [[188,123,124],[222,157,158],[90]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked3 : verify pattern3 deck3 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern4 : Fin 5 → Bool := ![false,false,true,false,false]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck4 : Deck := ⟨[86,87,88,89,91,92,93,94,103,104,105,107,108,109,110,120,121,123,124,125,126,137,139,140,141,142,155,156,157,158,188,189,190,205,206,222], [
  ⟨[87],[0,1,7,5]⟩,
  ⟨[88],[0,1,8,5]⟩,
  ⟨[93],[0,1,2,11,3,4,13,5]⟩,
  ⟨[94],[0,1,2,11,3,4,14,5]⟩,
  ⟨[103],[0,1,7,6]⟩,
  ⟨[104],[0,1,8,6]⟩,
  ⟨[109],[0,1,2,11,3,4,13,6]⟩,
  ⟨[110],[0,1,2,11,3,4,14,6]⟩,
  ⟨[121],[0,1,7,9,2,11,3,4]⟩,
  ⟨[123],[1,2,11,7]⟩,
  ⟨[137],[0,1,8,9,2,11,3,4]⟩,
  ⟨[139],[1,2,11,8]⟩,
  ⟨[155],[2,3,11,9]⟩,
  ⟨[156],[2,3,12,9]⟩,
  ⟨[188],[2,3,12,11]⟩,
  ⟨[189],[3,4,13,11]⟩,
  ⟨[190],[3,4,14,11]⟩,
  ⟨[205],[0,1,2,11,3,12,13,4]⟩,
  ⟨[206],[0,1,2,11,3,12,14,4]⟩,
  ⟨[86,89],[0,4,3,11,2,9,5,6]⟩,
  ⟨[86,92],[0,1,2,11,3,12,5,6]⟩,
  ⟨[86,105],[0,4,3,11,2,9,6,5]⟩,
  ⟨[86,108],[0,1,2,11,3,12,6,5]⟩,
  ⟨[89,92],[0,1,2,9,5,12,3,4]⟩,
  ⟨[89,105],[0,6,9,5]⟩,
  ⟨[89,108],[0,6,12,3,11,2,9,5]⟩,
  ⟨[92,105],[0,6,9,2,11,3,12,5]⟩,
  ⟨[92,108],[0,6,12,5]⟩,
  ⟨[105,108],[0,1,2,9,6,12,3,4]⟩,
  ⟨[120,125],[1,2,11,3,4,13,7,8]⟩,
  ⟨[120,126],[1,2,11,3,4,14,7,8]⟩,
  ⟨[125,126],[4,13,7,14]⟩,
  ⟨[141,222],[1,2,11,3,4,14,13,8]⟩,
  ⟨[142,222],[1,2,11,3,4,13,14,8]⟩,
  ⟨[141,142],[4,13,8,14]⟩,
  ⟨[91,107],[0,6,11,5]⟩,
  ⟨[91,124],[0,1,7,12,3,2,11,5]⟩,
  ⟨[91,140],[0,1,8,12,3,2,11,5]⟩,
  ⟨[91,157],[0,4,13,9,2,3,11,5]⟩,
  ⟨[91,158],[0,4,14,9,2,3,11,5]⟩,
  ⟨[107,124],[0,1,7,12,3,2,11,6]⟩,
  ⟨[107,140],[0,1,8,12,3,2,11,6]⟩,
  ⟨[107,157],[0,4,13,9,2,3,11,6]⟩,
  ⟨[107,158],[0,4,14,9,2,3,11,6]⟩,
  ⟨[124,140],[1,8,12,7]⟩,
  ⟨[124,157],[1,2,9,13,4,3,12,7]⟩,
  ⟨[124,158],[1,2,9,14,4,3,12,7]⟩,
  ⟨[140,157],[1,2,9,13,4,3,12,8]⟩,
  ⟨[140,158],[1,2,9,14,4,3,12,8]⟩,
  ⟨[157,158],[4,13,9,14]⟩
  ],
(.cover [[86,89,92,105,108],[120,125,126],[222,141,142],[91,107,124,140,157,158]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked4 : verify pattern4 deck4 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern5 : Fin 5 → Bool := ![true,false,true,false,false]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck5 : Deck := ⟨[87,88,89,91,92,93,94,120,121,123,124,125,126,137,139,140,141,142,155,156,157,158,188,189,190,205,206,222], [
  ⟨[87],[0,1,7,5]⟩,
  ⟨[88],[0,1,8,5]⟩,
  ⟨[92],[0,7,1,2,11,3,12,5]⟩,
  ⟨[93],[0,1,2,11,3,4,13,5]⟩,
  ⟨[94],[0,1,2,11,3,4,14,5]⟩,
  ⟨[120],[0,1,8,7]⟩,
  ⟨[121],[0,1,7,9,2,11,3,4]⟩,
  ⟨[123],[1,2,11,7]⟩,
  ⟨[125],[0,1,2,11,3,4,13,7]⟩,
  ⟨[126],[0,1,2,11,3,4,14,7]⟩,
  ⟨[137],[0,1,8,9,2,11,3,4]⟩,
  ⟨[139],[0,7,1,8,11,2,3,4]⟩,
  ⟨[155],[0,7,1,2,9,11,3,4]⟩,
  ⟨[156],[0,7,1,2,9,12,3,4]⟩,
  ⟨[188],[0,7,1,2,11,12,3,4]⟩,
  ⟨[189],[0,7,1,2,3,11,13,4]⟩,
  ⟨[190],[0,7,1,2,3,11,14,4]⟩,
  ⟨[205],[0,1,2,11,3,12,13,4]⟩,
  ⟨[206],[0,1,2,11,3,12,14,4]⟩,
  ⟨[141,222],[1,2,11,3,4,14,13,8]⟩,
  ⟨[142,222],[1,2,11,3,4,13,14,8]⟩,
  ⟨[141,142],[4,13,8,14]⟩,
  ⟨[89,91],[0,1,2,9,5,11,3,4]⟩,
  ⟨[89,124],[0,1,7,12,3,2,9,5]⟩,
  ⟨[89,140],[0,1,8,12,3,2,9,5]⟩,
  ⟨[89,157],[0,1,2,3,4,13,9,5]⟩,
  ⟨[89,158],[0,1,2,3,4,14,9,5]⟩,
  ⟨[91,124],[0,1,7,12,3,2,11,5]⟩,
  ⟨[91,140],[0,1,8,12,3,2,11,5]⟩,
  ⟨[91,157],[0,4,13,9,2,3,11,5]⟩,
  ⟨[91,158],[0,4,14,9,2,3,11,5]⟩,
  ⟨[124,140],[0,7,12,8,1,2,3,4]⟩,
  ⟨[124,157],[0,7,12,3,2,9,13,4]⟩,
  ⟨[124,158],[0,7,12,3,2,9,14,4]⟩,
  ⟨[140,157],[1,2,9,13,4,3,12,8]⟩,
  ⟨[140,158],[1,2,9,14,4,3,12,8]⟩,
  ⟨[157,158],[4,13,9,14]⟩
  ],
(.cover [[222,141,142],[89,91,124,140,157,158]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked5 : verify pattern5 deck5 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern6 : Fin 5 → Bool := ![false,true,true,false,false]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck6 : Deck := ⟨[86,87,89,91,92,93,94,103,105,107,108,109,110,121,123,124,125,126,155,156,157,158,188,189,190,205,206,222], [
  ⟨[87],[0,1,7,5]⟩,
  ⟨[89],[0,1,9,5]⟩,
  ⟨[92],[0,1,9,2,11,3,12,5]⟩,
  ⟨[93],[0,1,2,11,3,4,13,5]⟩,
  ⟨[94],[0,1,2,11,3,4,14,5]⟩,
  ⟨[103],[0,1,7,6]⟩,
  ⟨[105],[0,1,9,6]⟩,
  ⟨[108],[0,1,9,2,11,3,12,6]⟩,
  ⟨[109],[0,1,2,11,3,4,13,6]⟩,
  ⟨[110],[0,1,2,11,3,4,14,6]⟩,
  ⟨[121],[0,1,7,9,2,11,3,4]⟩,
  ⟨[123],[1,2,11,7]⟩,
  ⟨[125],[1,7,13,4,3,11,2,9]⟩,
  ⟨[126],[1,7,14,4,3,11,2,9]⟩,
  ⟨[155],[1,2,11,9]⟩,
  ⟨[156],[2,3,12,9]⟩,
  ⟨[188],[0,1,9,2,11,12,3,4]⟩,
  ⟨[189],[0,1,9,2,3,11,13,4]⟩,
  ⟨[190],[0,1,9,2,3,11,14,4]⟩,
  ⟨[205],[0,1,2,11,3,12,13,4]⟩,
  ⟨[206],[0,1,2,11,3,12,14,4]⟩,
  ⟨[86,91],[0,1,9,2,3,11,5,6]⟩,
  ⟨[86,107],[0,1,9,2,3,11,6,5]⟩,
  ⟨[91,107],[0,6,11,5]⟩,
  ⟨[157,222],[1,2,11,3,4,14,13,9]⟩,
  ⟨[158,222],[1,2,11,3,4,13,14,9]⟩,
  ⟨[157,158],[4,13,9,14]⟩
  ],
(.cover [[86,91,107],[222,157,158],[124]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked6 : verify pattern6 deck6 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern8 : Fin 5 → Bool := ![false,false,false,true,false]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck8 : Deck := ⟨[86,87,88,89,90,91,93,94,103,104,105,106,107,109,110,120,121,122,123,125,126,137,138,139,141,142,154,155,157,158,171,173,174,189,190,222], [
  ⟨[87],[0,1,7,5]⟩,
  ⟨[88],[0,1,8,5]⟩,
  ⟨[93],[0,4,13,5]⟩,
  ⟨[94],[0,1,2,3,13,4,14,5]⟩,
  ⟨[103],[0,1,7,6]⟩,
  ⟨[104],[0,1,8,6]⟩,
  ⟨[109],[0,4,13,6]⟩,
  ⟨[110],[0,1,2,3,13,4,14,6]⟩,
  ⟨[121],[0,1,7,9,2,3,13,4]⟩,
  ⟨[122],[0,1,7,10,2,3,13,4]⟩,
  ⟨[137],[0,1,8,9,2,3,13,4]⟩,
  ⟨[138],[0,1,8,10,2,3,13,4]⟩,
  ⟨[155],[0,1,2,9,11,3,13,4]⟩,
  ⟨[157],[2,3,13,9]⟩,
  ⟨[171],[0,1,2,10,11,3,13,4]⟩,
  ⟨[173],[2,10,13,3]⟩,
  ⟨[189],[3,4,13,11]⟩,
  ⟨[190],[3,4,14,11]⟩,
  ⟨[222],[3,4,14,13]⟩,
  ⟨[86,89],[0,4,13,3,2,9,5,6]⟩,
  ⟨[86,90],[0,4,13,3,2,10,5,6]⟩,
  ⟨[89,90],[2,10,5,9]⟩,
  ⟨[120,123],[0,1,8,7,11,3,13,4]⟩,
  ⟨[120,126],[1,2,3,13,4,14,7,8]⟩,
  ⟨[120,139],[0,1,7,8,11,3,13,4]⟩,
  ⟨[120,142],[1,2,3,13,4,14,8,7]⟩,
  ⟨[123,126],[0,1,2,3,11,7,14,4]⟩,
  ⟨[123,139],[1,8,11,7]⟩,
  ⟨[123,142],[1,8,14,4,13,3,11,7]⟩,
  ⟨[126,139],[1,8,11,3,13,4,14,7]⟩,
  ⟨[126,142],[1,8,14,7]⟩,
  ⟨[139,142],[0,1,2,3,11,8,14,4]⟩,
  ⟨[105,154],[0,4,13,3,2,10,9,6]⟩,
  ⟨[106,154],[0,4,13,3,2,9,10,6]⟩,
  ⟨[105,106],[2,10,6,9]⟩,
  ⟨[91,107],[0,6,11,5]⟩,
  ⟨[91,125],[0,1,7,13,4,3,11,5]⟩,
  ⟨[91,141],[0,1,8,13,4,3,11,5]⟩,
  ⟨[91,158],[0,4,14,9,2,3,11,5]⟩,
  ⟨[91,174],[0,4,14,10,2,3,11,5]⟩,
  ⟨[107,125],[0,1,7,13,4,3,11,6]⟩,
  ⟨[107,141],[0,1,8,13,4,3,11,6]⟩,
  ⟨[107,158],[0,4,14,9,2,3,11,6]⟩,
  ⟨[107,174],[0,4,14,10,2,3,11,6]⟩,
  ⟨[125,141],[1,8,13,7]⟩,
  ⟨[125,158],[1,2,9,14,4,3,13,7]⟩,
  ⟨[125,174],[1,2,10,14,4,3,13,7]⟩,
  ⟨[141,158],[1,2,9,14,4,3,13,8]⟩,
  ⟨[141,174],[1,2,10,14,4,3,13,8]⟩,
  ⟨[158,174],[2,10,14,9]⟩
  ],
(.cover [[86,89,90],[120,123,126,139,142],[154,105,106],[91,107,125,141,158,174]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked8 : verify pattern8 deck8 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern9 : Fin 5 → Bool := ![true,false,false,true,false]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck9 : Deck := ⟨[87,88,89,90,91,93,94,120,121,122,123,125,126,137,138,139,141,142,154,155,157,158,171,173,174,189,190,222], [
  ⟨[87],[0,1,7,5]⟩,
  ⟨[88],[0,1,8,5]⟩,
  ⟨[93],[0,7,1,2,3,4,13,5]⟩,
  ⟨[94],[0,1,2,3,13,4,14,5]⟩,
  ⟨[120],[0,1,8,7]⟩,
  ⟨[121],[0,1,7,9,2,3,13,4]⟩,
  ⟨[122],[0,1,7,10,2,3,13,4]⟩,
  ⟨[125],[0,7,13,4]⟩,
  ⟨[126],[0,1,2,3,13,4,14,7]⟩,
  ⟨[137],[0,1,8,9,2,3,13,4]⟩,
  ⟨[138],[0,1,8,10,2,3,13,4]⟩,
  ⟨[139],[0,7,1,8,11,3,13,4]⟩,
  ⟨[155],[0,1,2,9,11,3,13,4]⟩,
  ⟨[157],[0,7,1,2,9,13,3,4]⟩,
  ⟨[171],[0,1,2,10,11,3,13,4]⟩,
  ⟨[173],[0,7,1,2,10,13,3,4]⟩,
  ⟨[189],[0,7,1,2,3,11,13,4]⟩,
  ⟨[190],[0,7,1,2,3,11,14,4]⟩,
  ⟨[222],[0,7,1,2,3,13,14,4]⟩,
  ⟨[89,154],[0,4,13,3,2,10,9,5]⟩,
  ⟨[90,154],[0,4,13,3,2,9,10,5]⟩,
  ⟨[89,90],[2,10,5,9]⟩,
  ⟨[91,123],[0,7,11,5]⟩,
  ⟨[91,141],[0,1,8,13,4,3,11,5]⟩,
  ⟨[91,142],[0,1,8,14,4,3,11,5]⟩,
  ⟨[91,158],[0,4,14,9,2,3,11,5]⟩,
  ⟨[91,174],[0,4,14,10,2,3,11,5]⟩,
  ⟨[123,141],[0,1,8,13,4,3,11,7]⟩,
  ⟨[123,142],[0,1,8,14,4,3,11,7]⟩,
  ⟨[123,158],[0,7,11,3,2,9,14,4]⟩,
  ⟨[123,174],[0,7,11,3,2,10,14,4]⟩,
  ⟨[141,142],[0,1,2,3,13,8,14,4]⟩,
  ⟨[141,158],[1,2,9,14,4,3,13,8]⟩,
  ⟨[141,174],[1,2,10,14,4,3,13,8]⟩,
  ⟨[142,158],[0,1,8,14,9,2,3,4]⟩,
  ⟨[142,174],[0,1,8,14,10,2,3,4]⟩,
  ⟨[158,174],[2,10,14,9]⟩
  ],
(.cover [[154,89,90],[91,123,141,142,158,174]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked9 : verify pattern9 deck9 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern10 : Fin 5 → Bool := ![false,true,false,true,false]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck10 : Deck := ⟨[86,87,89,90,91,93,94,103,105,106,107,109,110,121,122,123,125,126,154,155,157,158,171,173,174,189,190,222], [
  ⟨[87],[0,1,7,5]⟩,
  ⟨[89],[0,1,9,5]⟩,
  ⟨[93],[0,1,9,2,3,4,13,5]⟩,
  ⟨[94],[0,1,2,3,13,4,14,5]⟩,
  ⟨[103],[0,1,7,6]⟩,
  ⟨[105],[0,1,9,6]⟩,
  ⟨[109],[0,1,9,2,3,4,13,6]⟩,
  ⟨[110],[0,1,2,3,13,4,14,6]⟩,
  ⟨[121],[0,1,7,9,2,3,13,4]⟩,
  ⟨[122],[0,1,7,10,2,3,13,4]⟩,
  ⟨[126],[1,7,14,4,13,3,2,9]⟩,
  ⟨[154],[0,1,9,10,2,3,13,4]⟩,
  ⟨[155],[0,1,2,9,11,3,13,4]⟩,
  ⟨[157],[2,3,13,9]⟩,
  ⟨[171],[0,1,2,10,11,3,13,4]⟩,
  ⟨[173],[0,1,9,2,10,13,3,4]⟩,
  ⟨[189],[0,1,9,2,3,11,13,4]⟩,
  ⟨[190],[0,1,9,2,3,11,14,4]⟩,
  ⟨[222],[0,1,9,2,3,13,14,4]⟩,
  ⟨[86,90],[0,4,13,3,2,10,5,6]⟩,
  ⟨[86,91],[0,1,9,2,3,11,5,6]⟩,
  ⟨[90,91],[0,1,2,10,5,11,3,4]⟩,
  ⟨[106,107],[0,1,2,10,6,11,3,4]⟩,
  ⟨[106,123],[0,1,7,11,3,2,10,6]⟩,
  ⟨[106,125],[0,1,7,13,3,2,10,6]⟩,
  ⟨[106,158],[0,4,14,9,1,2,10,6]⟩,
  ⟨[106,174],[0,1,2,3,4,14,10,6]⟩,
  ⟨[107,123],[0,4,3,2,1,7,11,6]⟩,
  ⟨[107,125],[0,1,7,13,4,3,11,6]⟩,
  ⟨[107,158],[0,1,9,14,4,3,11,6]⟩,
  ⟨[107,174],[0,4,14,10,2,3,11,6]⟩,
  ⟨[123,125],[0,1,2,3,11,7,13,4]⟩,
  ⟨[123,158],[1,2,9,14,4,3,11,7]⟩,
  ⟨[123,174],[1,2,10,14,4,3,11,7]⟩,
  ⟨[125,158],[1,2,9,14,4,3,13,7]⟩,
  ⟨[125,174],[1,2,10,14,4,3,13,7]⟩,
  ⟨[158,174],[0,1,9,14,10,2,3,4]⟩
  ],
(.cover [[86,90,91],[106,107,123,125,158,174]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked10 : verify pattern10 deck10 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern12 : Fin 5 → Bool := ![false,false,true,true,false]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck12 : Deck := ⟨[86,87,88,89,91,93,94,103,104,105,107,109,110,120,121,123,125,126,137,139,141,142,155,157,158,189,190,222], [
  ⟨[87],[0,1,7,5]⟩,
  ⟨[88],[0,1,8,5]⟩,
  ⟨[89],[0,4,13,3,11,2,9,5]⟩,
  ⟨[93],[0,1,2,11,3,4,13,5]⟩,
  ⟨[94],[0,1,2,3,13,4,14,5]⟩,
  ⟨[103],[0,1,7,6]⟩,
  ⟨[104],[0,1,8,6]⟩,
  ⟨[105],[0,4,13,3,11,2,9,6]⟩,
  ⟨[109],[0,1,2,11,3,4,13,6]⟩,
  ⟨[110],[0,1,2,3,13,4,14,6]⟩,
  ⟨[121],[0,1,7,9,2,3,13,4]⟩,
  ⟨[123],[0,1,7,11,2,3,13,4]⟩,
  ⟨[126],[1,2,11,3,13,4,14,7]⟩,
  ⟨[137],[0,1,8,9,2,3,13,4]⟩,
  ⟨[139],[0,1,8,11,2,3,13,4]⟩,
  ⟨[142],[1,2,11,3,13,4,14,8]⟩,
  ⟨[155],[0,1,2,9,11,3,13,4]⟩,
  ⟨[157],[2,3,13,9]⟩,
  ⟨[189],[2,3,13,11]⟩,
  ⟨[190],[3,4,14,11]⟩,
  ⟨[222],[0,1,2,11,3,13,14,4]⟩,
  ⟨[86,91],[0,4,13,3,2,11,5,6]⟩,
  ⟨[86,107],[0,4,13,3,2,11,6,5]⟩,
  ⟨[91,107],[0,6,11,5]⟩,
  ⟨[120,125],[1,2,11,3,4,13,7,8]⟩,
  ⟨[120,141],[1,2,11,3,4,13,8,7]⟩,
  ⟨[125,141],[1,8,13,7]⟩
  ],
(.cover [[86,91,107],[120,125,141],[158]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked12 : verify pattern12 deck12 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern16 : Fin 5 → Bool := ![false,false,false,false,true]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck16 : Deck := ⟨[86,87,88,89,90,91,92,93,103,104,105,106,107,108,109,120,121,122,123,124,125,137,138,139,140,141,154,155,156,157,171,172,173,188,189,205], [
  ⟨[86],[0,4,5,6]⟩,
  ⟨[87],[0,1,7,5]⟩,
  ⟨[88],[0,1,8,5]⟩,
  ⟨[91],[3,4,5,11]⟩,
  ⟨[92],[3,4,5,12]⟩,
  ⟨[93],[0,4,13,5]⟩,
  ⟨[103],[0,1,7,6]⟩,
  ⟨[104],[0,1,8,6]⟩,
  ⟨[109],[0,4,13,6]⟩,
  ⟨[121],[0,1,7,9,2,3,4,5]⟩,
  ⟨[122],[0,1,7,10,2,3,4,5]⟩,
  ⟨[137],[0,1,8,9,2,3,4,5]⟩,
  ⟨[138],[0,1,8,10,2,3,4,5]⟩,
  ⟨[155],[0,1,2,9,11,3,4,5]⟩,
  ⟨[156],[0,1,2,9,12,3,4,5]⟩,
  ⟨[171],[0,1,2,10,11,3,4,5]⟩,
  ⟨[172],[0,1,2,10,12,3,4,5]⟩,
  ⟨[189],[0,1,2,3,11,13,4,5]⟩,
  ⟨[205],[0,1,2,3,12,13,4,5]⟩,
  ⟨[120,123],[0,1,8,7,11,3,4,5]⟩,
  ⟨[120,124],[0,1,8,7,12,3,4,5]⟩,
  ⟨[123,124],[3,12,7,11]⟩,
  ⟨[105,154],[0,6,9,10,2,3,4,5]⟩,
  ⟨[106,154],[0,6,10,9,2,3,4,5]⟩,
  ⟨[154,157],[0,1,2,10,9,13,4,5]⟩,
  ⟨[154,173],[0,1,2,9,10,13,4,5]⟩,
  ⟨[105,106],[2,10,6,9]⟩,
  ⟨[105,157],[0,1,2,3,4,13,9,6]⟩,
  ⟨[105,173],[0,6,9,2,10,13,4,5]⟩,
  ⟨[106,157],[0,6,10,2,9,13,4,5]⟩,
  ⟨[106,173],[0,1,2,3,4,13,10,6]⟩,
  ⟨[157,173],[2,10,13,9]⟩,
  ⟨[139,188],[0,1,8,11,12,3,4,5]⟩,
  ⟨[140,188],[0,1,8,12,11,3,4,5]⟩,
  ⟨[139,140],[3,12,8,11]⟩,
  ⟨[89,90],[2,10,5,9]⟩,
  ⟨[89,107],[0,4,5,9,2,3,11,6]⟩,
  ⟨[89,108],[0,4,5,9,2,3,12,6]⟩,
  ⟨[89,125],[0,4,13,7,1,2,9,5]⟩,
  ⟨[89,141],[0,4,13,8,1,2,9,5]⟩,
  ⟨[90,107],[0,4,5,10,2,3,11,6]⟩,
  ⟨[90,108],[0,4,5,10,2,3,12,6]⟩,
  ⟨[90,125],[0,4,13,7,1,2,10,5]⟩,
  ⟨[90,141],[0,4,13,8,1,2,10,5]⟩,
  ⟨[107,108],[3,12,6,11]⟩,
  ⟨[107,125],[0,1,7,13,4,3,11,6]⟩,
  ⟨[107,141],[0,1,8,13,4,3,11,6]⟩,
  ⟨[108,125],[0,1,7,13,4,3,12,6]⟩,
  ⟨[108,141],[0,1,8,13,4,3,12,6]⟩,
  ⟨[125,141],[1,8,13,7]⟩
  ],
(.cover [[120,123,124],[154,105,106,157,173],[188,139,140],[89,90,107,108,125,141]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked16 : verify pattern16 deck16 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern17 : Fin 5 → Bool := ![true,false,false,false,true]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck17 : Deck := ⟨[87,88,89,90,91,92,93,120,121,122,123,124,125,137,138,139,140,141,154,155,156,157,171,172,173,188,189,205], [
  ⟨[87],[0,1,7,5]⟩,
  ⟨[88],[0,1,8,5]⟩,
  ⟨[91],[0,7,1,2,3,11,5,4]⟩,
  ⟨[92],[0,7,1,2,3,12,5,4]⟩,
  ⟨[93],[0,7,1,2,3,4,13,5]⟩,
  ⟨[120],[0,1,8,7]⟩,
  ⟨[121],[0,1,7,9,2,3,4,5]⟩,
  ⟨[122],[0,1,7,10,2,3,4,5]⟩,
  ⟨[125],[0,7,13,4]⟩,
  ⟨[137],[0,1,8,9,2,3,4,5]⟩,
  ⟨[138],[0,1,8,10,2,3,4,5]⟩,
  ⟨[139],[0,7,1,8,11,3,4,5]⟩,
  ⟨[140],[0,7,1,8,12,3,4,5]⟩,
  ⟨[155],[0,1,2,9,11,3,4,5]⟩,
  ⟨[156],[0,1,2,9,12,3,4,5]⟩,
  ⟨[157],[0,7,1,2,9,13,4,5]⟩,
  ⟨[171],[0,1,2,10,11,3,4,5]⟩,
  ⟨[172],[0,1,2,10,12,3,4,5]⟩,
  ⟨[173],[0,7,1,2,10,13,4,5]⟩,
  ⟨[189],[0,1,2,3,11,13,4,5]⟩,
  ⟨[205],[0,1,2,3,12,13,4,5]⟩,
  ⟨[89,154],[0,7,1,2,10,9,5,4]⟩,
  ⟨[90,154],[0,7,1,2,9,10,5,4]⟩,
  ⟨[89,90],[2,10,5,9]⟩,
  ⟨[123,188],[0,1,7,11,12,3,4,5]⟩,
  ⟨[124,188],[0,1,7,12,11,3,4,5]⟩,
  ⟨[123,124],[3,12,7,11]⟩
  ],
(.cover [[154,89,90],[188,123,124],[141]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked17 : verify pattern17 deck17 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern18 : Fin 5 → Bool := ![false,true,false,false,true]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck18 : Deck := ⟨[86,87,89,90,91,92,93,103,105,106,107,108,109,121,122,123,124,125,154,155,156,157,171,172,173,188,189,205], [
  ⟨[86],[0,1,9,2,3,4,5,6]⟩,
  ⟨[87],[0,1,7,5]⟩,
  ⟨[89],[0,1,9,5]⟩,
  ⟨[91],[0,1,9,2,3,11,5,4]⟩,
  ⟨[92],[0,1,9,2,3,12,5,4]⟩,
  ⟨[93],[0,1,9,2,3,4,13,5]⟩,
  ⟨[103],[0,1,7,6]⟩,
  ⟨[105],[0,1,9,6]⟩,
  ⟨[109],[0,1,9,2,3,4,13,6]⟩,
  ⟨[121],[0,1,7,9,2,3,4,5]⟩,
  ⟨[122],[0,1,7,10,2,3,4,5]⟩,
  ⟨[154],[0,1,9,10,2,3,4,5]⟩,
  ⟨[155],[0,1,2,9,11,3,4,5]⟩,
  ⟨[156],[0,1,2,9,12,3,4,5]⟩,
  ⟨[171],[0,1,2,10,11,3,4,5]⟩,
  ⟨[172],[0,1,2,10,12,3,4,5]⟩,
  ⟨[173],[0,1,9,2,10,13,4,5]⟩,
  ⟨[189],[0,1,2,3,11,13,4,5]⟩,
  ⟨[205],[0,1,2,3,12,13,4,5]⟩,
  ⟨[107,188],[0,1,9,2,3,12,11,6]⟩,
  ⟨[108,188],[0,1,9,2,3,11,12,6]⟩,
  ⟨[107,108],[3,12,6,11]⟩,
  ⟨[90,106],[0,1,2,3,4,5,10,6]⟩,
  ⟨[90,123],[0,1,7,11,3,2,10,5]⟩,
  ⟨[90,124],[0,1,7,12,3,2,10,5]⟩,
  ⟨[90,125],[0,4,13,7,1,2,10,5]⟩,
  ⟨[90,157],[0,4,13,9,1,2,10,5]⟩,
  ⟨[106,123],[0,1,7,11,3,2,10,6]⟩,
  ⟨[106,124],[0,1,7,12,3,2,10,6]⟩,
  ⟨[106,125],[0,4,13,7,1,2,10,6]⟩,
  ⟨[106,157],[0,4,13,9,1,2,10,6]⟩,
  ⟨[123,124],[3,12,7,11]⟩,
  ⟨[123,125],[0,1,2,3,11,7,13,4]⟩,
  ⟨[123,157],[1,2,9,13,4,3,11,7]⟩,
  ⟨[124,125],[0,1,2,3,12,7,13,4]⟩,
  ⟨[124,157],[1,2,9,13,4,3,12,7]⟩,
  ⟨[125,157],[0,1,7,13,9,2,3,4]⟩
  ],
(.cover [[188,107,108],[90,106,123,124,125,157]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked18 : verify pattern18 deck18 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern20 : Fin 5 → Bool := ![false,false,true,false,true]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck20 : Deck := ⟨[86,87,88,89,91,92,93,103,104,105,107,108,109,120,121,123,124,125,137,139,140,141,155,156,157,188,189,205], [
  ⟨[86],[0,1,2,11,3,4,5,6]⟩,
  ⟨[87],[0,1,7,5]⟩,
  ⟨[88],[0,1,8,5]⟩,
  ⟨[91],[3,4,5,11]⟩,
  ⟨[92],[0,1,2,11,3,12,5,4]⟩,
  ⟨[93],[0,1,2,11,3,4,13,5]⟩,
  ⟨[103],[0,1,7,6]⟩,
  ⟨[104],[0,1,8,6]⟩,
  ⟨[105],[0,6,9,2,11,3,4,5]⟩,
  ⟨[109],[0,1,2,11,3,4,13,6]⟩,
  ⟨[121],[0,1,7,9,2,3,4,5]⟩,
  ⟨[123],[0,1,7,11,2,3,4,5]⟩,
  ⟨[137],[0,1,8,9,2,3,4,5]⟩,
  ⟨[139],[0,1,8,11,2,3,4,5]⟩,
  ⟨[155],[0,1,2,9,11,3,4,5]⟩,
  ⟨[156],[0,1,2,9,12,3,4,5]⟩,
  ⟨[188],[0,1,2,11,12,3,4,5]⟩,
  ⟨[189],[0,1,2,3,11,13,4,5]⟩,
  ⟨[205],[0,1,2,3,12,13,4,5]⟩,
  ⟨[120,124],[0,1,8,7,12,3,4,5]⟩,
  ⟨[120,125],[1,2,11,3,4,13,7,8]⟩,
  ⟨[124,125],[0,1,2,3,12,7,13,4]⟩,
  ⟨[89,107],[0,4,5,9,2,3,11,6]⟩,
  ⟨[89,108],[0,4,5,9,2,3,12,6]⟩,
  ⟨[89,140],[0,1,8,12,3,2,9,5]⟩,
  ⟨[89,141],[0,4,13,8,1,2,9,5]⟩,
  ⟨[89,157],[0,1,2,3,4,13,9,5]⟩,
  ⟨[107,108],[0,1,2,11,6,12,3,4]⟩,
  ⟨[107,140],[0,1,8,12,3,2,11,6]⟩,
  ⟨[107,141],[0,1,8,13,4,3,11,6]⟩,
  ⟨[107,157],[0,4,13,9,2,3,11,6]⟩,
  ⟨[108,140],[0,4,3,2,1,8,12,6]⟩,
  ⟨[108,141],[0,1,8,13,4,3,12,6]⟩,
  ⟨[108,157],[0,4,13,9,2,3,12,6]⟩,
  ⟨[140,141],[0,1,2,3,12,8,13,4]⟩,
  ⟨[140,157],[1,2,9,13,4,3,12,8]⟩,
  ⟨[141,157],[0,1,8,13,9,2,3,4]⟩
  ],
(.cover [[120,124,125],[89,107,108,140,141,157]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked20 : verify pattern20 deck20 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def pattern24 : Fin 5 → Bool := ![false,false,false,true,true]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def deck24 : Deck := ⟨[86,87,88,89,90,91,93,103,104,105,106,107,109,120,121,122,123,125,137,138,139,141,154,155,157,171,173,189], [
  ⟨[86],[0,1,2,3,13,4,5,6]⟩,
  ⟨[87],[0,1,7,5]⟩,
  ⟨[88],[0,1,8,5]⟩,
  ⟨[91],[3,4,5,11]⟩,
  ⟨[93],[0,4,13,5]⟩,
  ⟨[103],[0,1,7,6]⟩,
  ⟨[104],[0,1,8,6]⟩,
  ⟨[105],[0,6,9,2,3,13,4,5]⟩,
  ⟨[106],[0,6,10,2,3,13,4,5]⟩,
  ⟨[109],[0,4,13,6]⟩,
  ⟨[121],[0,1,7,9,2,3,4,5]⟩,
  ⟨[122],[0,1,7,10,2,3,4,5]⟩,
  ⟨[123],[0,1,7,11,3,13,4,5]⟩,
  ⟨[137],[0,1,8,9,2,3,4,5]⟩,
  ⟨[138],[0,1,8,10,2,3,4,5]⟩,
  ⟨[139],[0,1,8,11,3,13,4,5]⟩,
  ⟨[155],[0,1,2,9,11,3,4,5]⟩,
  ⟨[157],[0,1,2,9,13,3,4,5]⟩,
  ⟨[171],[0,1,2,10,11,3,4,5]⟩,
  ⟨[173],[0,1,2,10,13,3,4,5]⟩,
  ⟨[189],[0,1,2,3,11,13,4,5]⟩,
  ⟨[120,125],[0,1,8,7,13,3,4,5]⟩,
  ⟨[120,141],[0,1,7,8,13,3,4,5]⟩,
  ⟨[125,141],[1,8,13,7]⟩,
  ⟨[89,154],[0,4,13,3,2,10,9,5]⟩,
  ⟨[90,154],[0,4,13,3,2,9,10,5]⟩,
  ⟨[89,90],[2,10,5,9]⟩
  ],
(.cover [[120,125,141],[154,89,90],[107]])⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked24 : verify pattern24 deck24 = true := by decide
end Pentagon64Finite.CollarBound
namespace Pentagon64Finite
open SimpleGraph Finset
open CollarBound
private theorem allCollars (m : Fin 5 → Bool) (hm : pentMarkCount m ≤ 2) :
    ∃ d : Deck, verify m d = true := by
  obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e : Bool, m = ![a,b,c,d,e] :=
    ⟨m 0,m 1,m 2,m 3,m 4,by funext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · exact ⟨CollarBound.deck0,CollarBound.checked0⟩
  · exact ⟨CollarBound.deck16,CollarBound.checked16⟩
  · exact ⟨CollarBound.deck8,CollarBound.checked8⟩
  · exact ⟨CollarBound.deck24,CollarBound.checked24⟩
  · exact ⟨CollarBound.deck4,CollarBound.checked4⟩
  · exact ⟨CollarBound.deck20,CollarBound.checked20⟩
  · exact ⟨CollarBound.deck12,CollarBound.checked12⟩
  · exact (absurd hm (by decide))
  · exact ⟨CollarBound.deck2,CollarBound.checked2⟩
  · exact ⟨CollarBound.deck18,CollarBound.checked18⟩
  · exact ⟨CollarBound.deck10,CollarBound.checked10⟩
  · exact (absurd hm (by decide))
  · exact ⟨CollarBound.deck6,CollarBound.checked6⟩
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact ⟨CollarBound.deck1,CollarBound.checked1⟩
  · exact ⟨CollarBound.deck17,CollarBound.checked17⟩
  · exact ⟨CollarBound.deck9,CollarBound.checked9⟩
  · exact (absurd hm (by decide))
  · exact ⟨CollarBound.deck5,CollarBound.checked5⟩
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact ⟨CollarBound.deck3,CollarBound.checked3⟩
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))

/-- Exact universal upper bounds on the number of edges induced by the exterior ports
of a quartic pentagon collar with at most two triangular rim edges. -/
theorem port_edges_bound {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (m : Fin 5 → Bool) (hm : pentMarkCount m ≤ 2) (f : Fin 15 → V)
    (inj : ∀ i j, pentActive m i = true → pentActive m j = true → f i = f j → i=j)
    (base : ∀ i j, pentBase m i j = true → G.Adj (f i) (f j))
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) :
    ((pentPairs m).filter (fun e => G.Adj (f e.1) (f e.2))).card ≤ pentLimit m := by
  obtain ⟨d,hd⟩ := allCollars m hm
  exact verify_sound m f inj base no4 no8 d hd

end Pentagon64Finite

namespace Pentagon64Finite
open Finset SimpleGraph

private def sideID (i : Fin 5) (s : Bool) : Fin 15 :=
  if s then pentRight i else pentLeft i

private def viewID (x : Fin 15) : Fin 5 ⊕ (Fin 5 × Bool) :=
  if h : x.val < 5 then .inl ⟨x.val,h⟩
  else .inr (⟨(x.val-5)/2,by omega⟩, decide (x.val % 2 = 0))

private theorem rimView : ∀ i, viewID (pentCorner i) = .inl i := by decide
private theorem offView : ∀ i s, viewID (sideID i s) = .inr (i,s) := by decide
private theorem classifyID : ∀ x : Fin 15, (∃ i, x = pentCorner i) ∨ ∃ i s, x = sideID i s := by decide

private theorem activeSide : ∀ (mark : Fin 5 → Bool) i s,
    pentActive mark (sideID i s) = true ↔ s = false ∨ mark i = false := by decide
private theorem liveSide : ∀ (mark : Fin 5 → Bool) (x : Fin 15),
    x ∈ pentLivePorts mark ↔ ∃ i s, x = sideID i s ∧ (s=false ∨ mark i=false) := by decide

variable {V : Type*} {G : SimpleGraph V}

def pentMarks [Fintype V] [DecidableRel G.Adj] (c : (cycleGraph 5).Copy G) : Fin 5 → Bool :=
  fun i => decide (∃ z, G.Adj (c i) z ∧ G.Adj (c (i+1)) z)

/-- The canonical 15 labels realize the pentagon and every port in G. On active
labels the map is injective, including the case of adjacent triangular edges. -/
theorem realize_pentagon_with_corners [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (c : (cycleGraph 5).Copy G) (L : PentagonLabels c) :
    ∃ f : Fin 15 → V, (∀ i, f (pentCorner i) = c i) ∧ Set.InjOn f {x | pentActive (pentMarks c) x = true} ∧
      (∀ x y, pentBase (pentMarks c) x y = true → G.Adj (f x) (f y)) ∧
      (pentLivePorts (pentMarks c)).image f = pentPorts c := by
  classical
  let mark := pentMarks c
  let f (x : Fin 15) : V := (viewID x).elim c (fun q => L.port q.1 q.2)
  have fc (i) : f (pentCorner i) = c i := by simp [f,rimView]
  have fp (i s) : f (sideID i s) = L.port i s := by simp [f,offView]
  have fl (i) : f (pentLeft i) = L.port i false := fp i false
  have fr (i) : f (pentRight i) = L.port i true := fp i true
  have hm (i) : mark i = true ↔ ∃ z, G.Adj (c i) z ∧ G.Adj (c (i+1)) z := by
    simp [mark,pentMarks]
  have tip (i) (hi : mark i = true) : L.port i true = L.port (i+1) false :=
    (L.coincidence ..).2 (Or.inr (Or.inl ⟨rfl,rfl,rfl,(hm i).1 hi⟩))
  have target i : f (pentTarget mark i) = L.port i true := by
    simp only [pentTarget]
    split_ifs with h
    · exact (fl _).trans (tip i h).symm
    · exact fr _
  refine ⟨f,fc,?_,?_,?_⟩
  · intro x hx y hy eq
    change pentActive mark x = true at hx
    change pentActive mark y = true at hy
    rcases classifyID x with ⟨i,rfl⟩ | ⟨i,s,rfl⟩ <;>
        rcases classifyID y with ⟨j,rfl⟩ | ⟨j,t,rfl⟩
    · rw [fc,fc] at eq
      exact congrArg pentCorner (c.injective eq)
    · rw [fc,fp] at eq
      exact (L.outside j t ⟨_,eq⟩).elim
    · rw [fp,fc] at eq
      exact (L.outside i s ⟨_,eq.symm⟩).elim
    · rw [fp,fp] at eq
      rcases (L.coincidence ..).1 eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl,h⟩ | ⟨rfl,rfl,rfl,h⟩
      · rfl
      · have one := (hm _).2 h
        simpa [one] using (activeSide ..).1 hx
      · have one := (hm _).2 h
        simpa [one] using (activeSide ..).1 hy
  · have along : ∀ i : Fin 5, (cycleGraph 5).Adj i (i+1) := by decide
    intro x y h
    change pentBase mark x y = true at h
    simp only [pentBase, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨i,_,h⟩ := h
    have forward {a b : Fin 15} (eq : a = pentCorner i)
        (endp : b = pentCorner (i+1) ∨ b = pentLeft i ∨ b = pentTarget mark i) : G.Adj (f a) (f b) := by
      rw [eq,fc]
      rcases endp with e|e|e
      · rw [e,fc]; exact c.toHom.map_adj (along i)
      · rw [e,fl]; exact L.spoke i false
      · rw [e,target]; exact L.spoke i true
    rcases h with ⟨h,k⟩ | ⟨h,k⟩
    · exact forward h k
    · exact (forward h k).symm
  · ext z
    have spec : z ∈ pentPorts c ↔ z ∉ Set.range c ∧ ∃ i, G.Adj (c i) z := by
      simp [pentPorts,pentRim,Set.mem_range,and_comm]
    rw [spec]
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨i,s,rfl,_⟩ := (liveSide ..).1 hx
      rw [fp]
      exact ⟨L.outside i s, i,L.spoke i s⟩
    · rintro ⟨out,i,adj⟩
      obtain ⟨s,rfl⟩ := L.cover i z out adj
      by_cases ok : s=false ∨ mark i=false
      · exact mem_image.mpr ⟨_,(liveSide ..).2 ⟨i,s,rfl,ok⟩,fp _ _⟩
      · have hs : s=true := by cases s <;> simp_all
        have hi : mark i=true := by cases hc : mark i <;> simp_all
        subst s
        exact mem_image.mpr ⟨_,(liveSide ..).2 ⟨i+1,false,rfl,Or.inl rfl⟩,
          (fp _ _).trans (tip i hi).symm⟩

theorem realize_pentagon [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (c : (cycleGraph 5).Copy G) (L : PentagonLabels c) :
    ∃ f : Fin 15 → V, Set.InjOn f {x | pentActive (pentMarks c) x = true} ∧
      (∀ x y, pentBase (pentMarks c) x y = true → G.Adj (f x) (f y)) ∧
      (pentLivePorts (pentMarks c)).image f = pentPorts c := by
  obtain ⟨f,_,h⟩ := realize_pentagon_with_corners c L
  exact ⟨f,h⟩

end Pentagon64Finite

namespace Pentagon64Finite
open Finset SimpleGraph

/-- Count both orientations of the edges on a labeled subset. -/
theorem count_labeled_edges {I V : Type*} [LinearOrder I] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset I) (f : I → V)
    (inj : Set.InjOn f S) :
    (∑ x ∈ S.image f, (G.neighborFinset x ∩ S.image f).card) =
      2 * (((S ×ˢ S).filter (fun e => e.1 < e.2)).filter (fun e => G.Adj (f e.1) (f e.2))).card := by
  classical
  have fiber (i : I) : G.neighborFinset (f i) ∩ S.image f =
      (S.filter (fun j => G.Adj (f i) (f j))).image f := by
    ext x
    simp only [mem_inter, G.mem_neighborFinset, mem_image, mem_filter]
    constructor
    · rintro ⟨ha,j,hj,rfl⟩
      exact ⟨j,⟨hj,ha⟩,rfl⟩
    · rintro ⟨j,⟨hj,ha⟩,rfl⟩
      exact ⟨ha,j,hj,rfl⟩
  have row (i : I) : (G.neighborFinset (f i) ∩ S.image f).card =
      ∑ j ∈ S, (if G.Adj (f i) (f j) then 1 else 0 : ℕ) := by
    rw [fiber, card_image_of_injOn (inj.mono (filter_subset _ _))]
    simp
  let A := (S ×ˢ S).filter (fun e => G.Adj (f e.1) (f e.2))
  let E := A.filter (fun e => e.1 < e.2)
  let F := A.filter (fun e => e.2 < e.1)
  have totals : (∑ x ∈ S.image f, (G.neighborFinset x ∩ S.image f).card) = A.card := by
    rw [sum_image inj, sum_congr rfl (fun i _ => row i)]
    unfold A
    rw [card_filter, sum_product]
  have partitions : A = E ∪ F := by
    ext e
    simp only [E,F,mem_union,mem_filter]
    constructor
    · intro h
      have neq : e.1 ≠ e.2 := fun h' => (mem_filter.mp h).2.ne (congrArg f h')
      rcases lt_or_gt_of_ne neq with h' | h'
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr ⟨h,h'⟩
    · tauto
  have dis : Disjoint E F := disjoint_left.mpr fun _ hx hy =>
    (mem_filter.mp hx).2.not_gt (mem_filter.mp hy).2
  have flip : E.image Prod.swap = F := by
    ext ⟨i,j⟩
    simp only [E,F,A,mem_image,mem_filter,mem_product,Prod.exists,Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨a,b,⟨⟨⟨ha,hb⟩,edge⟩,lt⟩,rfl,rfl⟩
      exact ⟨⟨⟨hb,ha⟩,edge.symm⟩,lt⟩
    · rintro ⟨⟨⟨hi,hj⟩,edge⟩,lt⟩
      exact ⟨j,i,⟨⟨⟨hj,hi⟩,edge.symm⟩,lt⟩,rfl,rfl⟩
  have equal : F.card = E.card := by rw [← flip, card_image_of_injective _ Prod.swap_injective]
  have agree : E = ((S ×ˢ S).filter (fun e => e.1 < e.2)).filter (fun e => G.Adj (f e.1) (f e.2)) := by
    ext e
    simp [E,A,and_assoc,and_comm]
  rw [totals, partitions, card_union_of_disjoint dis, equal, ← agree]
  omega

end Pentagon64Finite

namespace Pentagon64Finite
open SimpleGraph Finset

private lemma incidence_swap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) :
    (∑ x ∈ S, (G.neighborFinset x ∩ T).card) =
      ∑ y ∈ T, (G.neighborFinset y ∩ S).card := by
  have above (x : V) : T.bipartiteAbove G.Adj x = G.neighborFinset x ∩ T := by
    ext y
    simp [and_comm]
  have below (y : V) : S.bipartiteBelow G.Adj y = G.neighborFinset y ∩ S := by
    ext x
    simp [and_comm, G.adj_comm]
  simpa only [above, below] using sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := T) G.Adj

end Pentagon64Finite


namespace Pentagon64Finite
open SimpleGraph Finset

/-- If a quartic graph has a two-regular induced layer, and every vertex beyond
its first neighborhood has at most two neighbors in that neighborhood, its
order plus the number of first-neighborhood edges is at least three times the
size of that neighborhood. -/
theorem port_layer_balance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R P : Finset V)
    (quartic : ∀ x, G.degree x = 4)
    (inner : ∀ x ∈ R, (G.neighborFinset x ∩ R).card = 2)
    (ports : P = R.biUnion (fun v => G.neighborFinset v) \ R)
    (capacity : ∀ y ∉ R, (G.neighborFinset y ∩ P).card ≤ 2)
    (e : ℕ) (internal : (∑ x ∈ P, (G.neighborFinset x ∩ P).card) = 2 * e) :
    let Q := univ.filter (fun y => y ∉ R ∧ y ∉ P ∧ 2 ≤ (G.neighborFinset y ∩ P).card)
    let Z := univ.filter (fun y => y ∉ R ∧ y ∉ P ∧ ∀ t ∈ P, ¬ G.Adj y t)
    3 * P.card ≤ Fintype.card V + e ∧
      5 * P.card + Z.card = R.card + Fintype.card V + 2*e + Q.card := by
  classical
  let T := (univ : Finset V) \ (R ∪ P)
  have notrim {x : V} (hx : x ∈ P) : x ∉ R := (mem_sdiff.mp (ports ▸ hx)).2
  have dis : Disjoint R P := disjoint_left.mpr (fun _ hr hp => notrim hp hr)
  have extnbr (x : V) (hx : x ∈ R) : G.neighborFinset x ∩ P = G.neighborFinset x \ R := by
    ext y
    constructor
    · rintro hy
      obtain ⟨he,hp⟩ := mem_inter.mp hy
      exact mem_sdiff.mpr ⟨he,notrim hp⟩
    · rintro hy
      obtain ⟨he,hr⟩ := mem_sdiff.mp hy
      exact mem_inter.mpr ⟨he,ports ▸ mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx,he⟩,hr⟩⟩
  have two (x : V) (hx : x ∈ R) : (G.neighborFinset x ∩ P).card = 2 := by
    rw [extnbr x hx, card_sdiff, inter_comm R, inner x hx, G.card_neighborFinset_eq_degree, quartic]
  have rimTotal : (∑ x ∈ P, (G.neighborFinset x ∩ R).card) = 2*R.card := by
    rw [incidence_swap, sum_congr rfl two, sum_const, smul_eq_mul, mul_comm]
  have row (x : V) : (G.neighborFinset x ∩ R).card + (G.neighborFinset x ∩ P).card +
      (G.neighborFinset x ∩ T).card = 4 := by
    let N := G.neighborFinset x
    have h : Disjoint (N ∩ R) (N ∩ P) := dis.mono (inter_subset_right ..) (inter_subset_right ..)
    have outside : N ∩ T = N \ (R ∪ P) := by ext; simp [T]
    change (N ∩ R).card + (N ∩ P).card + (N ∩ T).card = 4
    rw [← card_union_of_disjoint h, ← inter_union_distrib_left, outside, add_comm,
      card_sdiff_add_card_inter, G.card_neighborFinset_eq_degree, quartic]
  have total := sum_congr (s₁ := P) rfl (fun x _ => row x)
  simp only [sum_add_distrib, rimTotal, internal, sum_const, smul_eq_mul] at total
  have cap := sum_le_sum (s := T) (f := fun y => (G.neighborFinset y ∩ P).card)
    (g := fun _ => 2) (fun y hy => capacity y (fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h)))
  rw [← incidence_swap, sum_const, smul_eq_mul] at cap
  have sizes := card_sdiff_add_card_eq_card (subset_univ (R ∪ P))
  rw [card_union_of_disjoint dis, card_univ] at sizes
  change T.card + _ = _ at sizes
  let Q := univ.filter (fun y => y ∉ R ∧ y ∉ P ∧ 2 ≤ (G.neighborFinset y ∩ P).card)
  have hQ : T.filter (fun y => 2 ≤ (G.neighborFinset y ∩ P).card) = Q := by
    ext; simp [T,Q,and_assoc]
  let Z := univ.filter (fun y => y ∉ R ∧ y ∉ P ∧ ∀ t ∈ P, ¬ G.Adj y t)
  have hZ : T.filter (fun y => (G.neighborFinset y ∩ P).card = 0) = Z := by
    ext y
    have iff : (G.neighborFinset y ∩ P).card = 0 ↔ ∀ t ∈ P, ¬ G.Adj y t := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      simp only [mem_inter, G.mem_neighborFinset]
      tauto
    simp only [T, Z, mem_filter, mem_sdiff, mem_univ, true_and, mem_union, not_or, iff, and_assoc]
  have profile (y : V) (hy : y ∈ T) :
      (G.neighborFinset y ∩ P).card + (if (G.neighborFinset y ∩ P).card = 0 then 1 else 0) =
        1 + (if 2 ≤ (G.neighborFinset y ∩ P).card then 1 else 0) := by
    have := capacity y (fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h))
    split_ifs <;> omega
  have second := sum_congr (s₁ := T) rfl profile
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole, hQ, hZ, Nat.cast_id] at second
  rw [← incidence_swap] at second
  change _ ∧ 5 * P.card + Z.card = R.card + Fintype.card V + 2*e + Q.card
  constructor <;> omega

end Pentagon64Finite
namespace Pentagon64Finite
open Finset SimpleGraph

/-- An exterior vertex with two port neighbors selects an unordered pair of live labels.
In a graph without squares, its two chosen endpoints determine the exterior vertex uniquely. -/
theorem realize_shared_pairs {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (c : (cycleGraph 5).Copy G) (m : Fin 5 → Bool) (f : Fin 15 → V)
    (fc : ∀ i, f (pentCorner i) = c i) (image : (pentLivePorts m).image f = pentPorts c)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    let Q := univ.filter (fun y => y ∉ pentRim c ∧ y ∉ pentPorts c ∧
      2 ≤ (G.neighborFinset y ∩ pentPorts c).card)
    ∃ (D : Finset (Fin 15 × Fin 15)) (tip : (Fin 15 × Fin 15) → V),
      D ⊆ pentPairs m ∧ D.card = Q.card ∧ Set.InjOn tip D ∧
      (∀ d ∈ D, ∀ i, pentActive m i = true → tip d ≠ f i) ∧
      (∀ d ∈ D, G.Adj (f d.1) (tip d) ∧ G.Adj (f d.2) (tip d)) := by
  classical
  let Q := univ.filter (fun y => y ∉ pentRim c ∧ y ∉ pentPorts c ∧
    2 ≤ (G.neighborFinset y ∩ pentPorts c).card)
  have active_image (i : Fin 15) (hi : pentActive m i = true) :
      f i ∈ pentRim c ∪ pentPorts c := by
    by_cases small : i.val < 5
    · let j : Fin 5 := ⟨i.val,small⟩
      have e : i = pentCorner j := Fin.ext rfl
      rw [e,fc]
      exact mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
    · apply mem_union_right
      rw [←image]
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _, by omega, hi⟩,rfl⟩
  have pick (y : Q) : ∃ d ∈ pentPairs m,
      f d.1 ≠ f d.2 ∧ G.Adj (f d.1) y.val ∧ G.Adj (f d.2) y.val := by
    have h := (mem_filter.mp y.property).2.2.2
    obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp h
    have ap := (mem_inter.mp ha).2
    have bp := (mem_inter.mp hb).2
    rw [←image] at ap bp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ap
    obtain ⟨j,hj,rfl⟩ := mem_image.mp bp
    have ia := ((G.mem_neighborFinset ..).mp (mem_inter.mp ha).1).symm
    have ja := ((G.mem_neighborFinset ..).mp (mem_inter.mp hb).1).symm
    have ij : i ≠ j := fun eq => ab (congrArg f eq)
    rcases lt_or_gt_of_ne ij with ord|ord
    · exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,ord⟩,ab,ia,ja⟩
    · exact ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,ord⟩,ab.symm,ja,ia⟩
  choose pair hp using pick
  have inject : Function.Injective pair := by
    intro y z eq
    have hy := (hp y).2
    have hz := (hp z).2
    rw [←eq] at hz
    apply Subtype.ext
    exact (portSquare no4 hy.2.1 hy.2.2.symm hz.2.2 hz.2.1.symm).resolve_left hy.1
  let D := Q.attach.image pair
  let tip (e : Fin 15 × Fin 15) : V :=
    if h : ∃ y, pair y = e then (Classical.choose h).val else c 0
  have tip_pair (y : Q) : tip (pair y) = y.val := by
    have ex : ∃ z, pair z = pair y := ⟨y,rfl⟩
    simp only [tip,dif_pos ex]
    exact congrArg Subtype.val (inject (Classical.choose_spec ex))
  refine ⟨D,tip,?_,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨y,_,rfl⟩ := mem_image.mp he
    exact (hp y).1
  · simpa [D] using card_image_of_injective Q.attach inject
  · intro e he d hd eq
    obtain ⟨y,_,rfl⟩ := mem_image.mp he
    obtain ⟨z,_,rfl⟩ := mem_image.mp hd
    rw [tip_pair,tip_pair] at eq
    exact congrArg pair (Subtype.ext eq)
  · intro e he i hi eq
    obtain ⟨y,_,rfl⟩ := mem_image.mp he
    rw [tip_pair] at eq
    have outside := (mem_filter.mp y.property).2
    rcases mem_union.mp (eq ▸ active_image i hi : y.val ∈ pentRim c ∪ pentPorts c) with r|p
    · exact outside.1 r
    · exact outside.2.1 p
  · intro e he
    obtain ⟨y,_,rfl⟩ := mem_image.mp he
    rw [tip_pair]
    exact (hp y).2.2

end Pentagon64Finite
namespace Pentagon64Finite
open Finset SimpleGraph
namespace ExitPath

structure Path where
  src : Fin 15
  dst : Fin 15
  mid : List (Fin 15)

def vertices (w : Path) := w.src :: (w.mid ++ [w.dst])

def pathOK (m : Fin 5 → Bool) (w : Path) : Bool :=
  ((w.mid.length == 1) || (w.mid.length == 5)) &&
    decide (vertices w).Nodup && (vertices w).all (pentActive m) &&
    decide ((vertices w).IsChain (fun x y => pentBase m x y = true))

structure Cover where
  allowed : List (Fin 15 × Fin 15)
  blocked : List Path

def cap (m : Fin 5 → Bool) : Nat := if pentMarkCount m = 1 then 6 else 0

def coverOK (m : Fin 5 → Bool) (d : Cover) : Bool :=
  decide (d.allowed.length ≤ cap m) && d.blocked.all (pathOK m) &&
    (List.finRange 15).all fun i => (List.finRange 15).all fun j =>
      (!decide ((i,j) ∈ pentPairs m)) || d.allowed.contains (i,j) ||
        d.blocked.any (fun w => w.src == i && w.dst == j)

private theorem path_blocks {V : Type*} {G : SimpleGraph V} (m : Fin 5 → Bool) (f : Fin 15 → V)
    (inj : Set.InjOn f {x | pentActive m x = true})
    (edge : ∀ x y, pentBase m x y = true → G.Adj (f x) (f y))
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (z : V) (outside : ∀ x, pentActive m x = true → f x ≠ z) (w : Path) (ok : pathOK m w = true)
    (h : G.Adj z (f w.src)) (k : G.Adj z (f w.dst)) : False := by
  simp only [pathOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true] at ok
  have nd : ((vertices w).map f).Nodup := List.Nodup.map_on
    (fun x hx y hy eq => inj (ok.1.2 x hx) (ok.1.2 y hy) eq) ok.1.1.2
  have chain := List.isChain_map_of_isChain f edge ok.2
  have nz : z ∉ (vertices w).map f := by
    rintro hm
    obtain ⟨x,hx,hz⟩ := List.mem_map.mp hm
    exact outside x (ok.1.2 x hx) hz
  let l := z :: (vertices w).map f
  have len : l.length = 4 ∨ l.length = 8 := by
    simpa [l,vertices,Nat.add_assoc] using ok.1.1.1
  have big : 3 ≤ l.length := by omega
  have cir := portRing G l big (List.nodup_cons.mpr ⟨nz,nd⟩) (by
    apply List.isChain_cons.mpr
    exact ⟨by simpa [vertices] using h,chain⟩) (by
    intro hx
    simpa [l,vertices] using k.symm)
  rcases len with four|eight
  · exact no4 (four ▸ cir)
  · exact no8 (eight ▸ cir)

end ExitPath
end Pentagon64Finite
namespace Pentagon64Finite.ExitPath
open Finset SimpleGraph
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks1 : Fin 5 → Bool := ![true,false,false,false,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits1 : Cover := ⟨[(5,9),(5,10),(7,11),(7,12),(8,13),(8,14)],[⟨5,7,[0]⟩,⟨5,8,[0,4,3,2,1]⟩,⟨5,11,[0,7,1,2,3]⟩,⟨5,12,[0,7,1,2,3]⟩,⟨5,13,[0,1,2,3,4]⟩,⟨5,14,[0,1,2,3,4]⟩,⟨7,8,[1]⟩,⟨7,9,[1,0,4,3,2]⟩,⟨7,10,[1,0,4,3,2]⟩,⟨7,13,[0,1,2,3,4]⟩,⟨7,14,[0,1,2,3,4]⟩,⟨8,9,[1,0,4,3,2]⟩,⟨8,10,[1,0,4,3,2]⟩,⟨8,11,[1,7,0,4,3]⟩,⟨8,12,[1,7,0,4,3]⟩,⟨9,10,[2]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,12,[2,1,0,4,3]⟩,⟨9,13,[2,1,7,0,4]⟩,⟨9,14,[2,1,7,0,4]⟩,⟨10,11,[2,1,0,4,3]⟩,⟨10,12,[2,1,0,4,3]⟩,⟨10,13,[2,1,7,0,4]⟩,⟨10,14,[2,1,7,0,4]⟩,⟨11,12,[3]⟩,⟨11,13,[3,2,1,0,4]⟩,⟨11,14,[3,2,1,0,4]⟩,⟨12,13,[3,2,1,0,4]⟩,⟨12,14,[3,2,1,0,4]⟩,⟨13,14,[4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : coverOK marks1 exits1 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks2 : Fin 5 → Bool := ![false,true,false,false,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits2 : Cover := ⟨[(5,10),(6,10),(7,11),(7,12),(9,13),(9,14)],[⟨5,6,[0]⟩,⟨5,7,[0,4,3,2,1]⟩,⟨5,9,[0,4,3,2,1]⟩,⟨5,11,[0,1,9,2,3]⟩,⟨5,12,[0,1,9,2,3]⟩,⟨5,13,[0,1,2,3,4]⟩,⟨5,14,[0,1,2,3,4]⟩,⟨6,7,[0,4,3,2,1]⟩,⟨6,9,[0,4,3,2,1]⟩,⟨6,11,[0,1,9,2,3]⟩,⟨6,12,[0,1,9,2,3]⟩,⟨6,13,[0,1,2,3,4]⟩,⟨6,14,[0,1,2,3,4]⟩,⟨7,9,[1]⟩,⟨7,10,[1,0,4,3,2]⟩,⟨7,13,[1,9,2,3,4]⟩,⟨7,14,[1,9,2,3,4]⟩,⟨9,10,[2]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,12,[2,1,0,4,3]⟩,⟨10,11,[2,1,0,4,3]⟩,⟨10,12,[2,1,0,4,3]⟩,⟨10,13,[2,9,1,0,4]⟩,⟨10,14,[2,9,1,0,4]⟩,⟨11,12,[3]⟩,⟨11,13,[3,2,1,0,4]⟩,⟨11,14,[3,2,1,0,4]⟩,⟨12,13,[3,2,1,0,4]⟩,⟨12,14,[3,2,1,0,4]⟩,⟨13,14,[4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : coverOK marks2 exits2 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks3 : Fin 5 → Bool := ![true,true,false,false,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits3 : Cover := ⟨[],[⟨5,7,[0]⟩,⟨5,9,[0,4,3,2,1]⟩,⟨5,10,[0,7,1,9,2]⟩,⟨5,11,[0,7,1,2,3]⟩,⟨5,12,[0,7,1,2,3]⟩,⟨5,13,[0,1,2,3,4]⟩,⟨5,14,[0,1,2,3,4]⟩,⟨7,9,[1]⟩,⟨7,10,[1,0,4,3,2]⟩,⟨7,11,[0,1,9,2,3]⟩,⟨7,12,[0,1,9,2,3]⟩,⟨7,13,[1,9,2,3,4]⟩,⟨7,14,[1,9,2,3,4]⟩,⟨9,10,[2]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,12,[2,1,0,4,3]⟩,⟨9,13,[2,1,7,0,4]⟩,⟨9,14,[2,1,7,0,4]⟩,⟨10,11,[2,1,0,4,3]⟩,⟨10,12,[2,1,0,4,3]⟩,⟨10,13,[2,9,1,0,4]⟩,⟨10,14,[2,9,1,0,4]⟩,⟨11,12,[3]⟩,⟨11,13,[3,2,1,0,4]⟩,⟨11,14,[3,2,1,0,4]⟩,⟨12,13,[3,2,1,0,4]⟩,⟨12,14,[3,2,1,0,4]⟩,⟨13,14,[4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked3 : coverOK marks3 exits3 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks4 : Fin 5 → Bool := ![false,false,true,false,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits4 : Cover := ⟨[(5,11),(6,11),(7,12),(8,12),(9,13),(9,14)],[⟨5,6,[0]⟩,⟨5,7,[0,4,3,2,1]⟩,⟨5,8,[0,4,3,2,1]⟩,⟨5,9,[0,4,3,11,2]⟩,⟨5,12,[0,1,2,11,3]⟩,⟨5,13,[0,1,2,3,4]⟩,⟨5,14,[0,1,2,3,4]⟩,⟨6,7,[0,4,3,2,1]⟩,⟨6,8,[0,4,3,2,1]⟩,⟨6,9,[0,4,3,11,2]⟩,⟨6,12,[0,1,2,11,3]⟩,⟨6,13,[0,1,2,3,4]⟩,⟨6,14,[0,1,2,3,4]⟩,⟨7,8,[1]⟩,⟨7,9,[1,0,4,3,2]⟩,⟨7,11,[1,0,4,3,2]⟩,⟨7,13,[1,2,11,3,4]⟩,⟨7,14,[1,2,11,3,4]⟩,⟨8,9,[1,0,4,3,2]⟩,⟨8,11,[1,0,4,3,2]⟩,⟨8,13,[1,2,11,3,4]⟩,⟨8,14,[1,2,11,3,4]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,12,[2,1,0,4,3]⟩,⟨11,12,[3]⟩,⟨11,13,[3,2,1,0,4]⟩,⟨11,14,[3,2,1,0,4]⟩,⟨12,13,[3,2,1,0,4]⟩,⟨12,14,[3,2,1,0,4]⟩,⟨13,14,[4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked4 : coverOK marks4 exits4 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks5 : Fin 5 → Bool := ![true,false,true,false,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits5 : Cover := ⟨[],[⟨5,7,[0]⟩,⟨5,8,[0,4,3,2,1]⟩,⟨5,9,[0,4,3,11,2]⟩,⟨5,11,[0,7,1,2,3]⟩,⟨5,12,[0,7,1,2,3]⟩,⟨5,13,[0,1,2,3,4]⟩,⟨5,14,[0,1,2,3,4]⟩,⟨7,8,[1]⟩,⟨7,9,[1,0,4,3,2]⟩,⟨7,11,[1,0,4,3,2]⟩,⟨7,12,[0,1,2,11,3]⟩,⟨7,13,[1,2,11,3,4]⟩,⟨7,14,[1,2,11,3,4]⟩,⟨8,9,[1,0,4,3,2]⟩,⟨8,11,[1,7,0,4,3]⟩,⟨8,12,[1,7,0,4,3]⟩,⟨8,13,[1,2,11,3,4]⟩,⟨8,14,[1,2,11,3,4]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,12,[2,1,0,4,3]⟩,⟨9,13,[2,1,7,0,4]⟩,⟨9,14,[2,1,7,0,4]⟩,⟨11,12,[3]⟩,⟨11,13,[3,2,1,0,4]⟩,⟨11,14,[3,2,1,0,4]⟩,⟨12,13,[3,2,1,0,4]⟩,⟨12,14,[3,2,1,0,4]⟩,⟨13,14,[4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked5 : coverOK marks5 exits5 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks6 : Fin 5 → Bool := ![false,true,true,false,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits6 : Cover := ⟨[],[⟨5,6,[0]⟩,⟨5,7,[0,4,3,2,1]⟩,⟨5,9,[0,4,3,11,2]⟩,⟨5,11,[0,1,9,2,3]⟩,⟨5,12,[0,1,2,11,3]⟩,⟨5,13,[0,1,2,3,4]⟩,⟨5,14,[0,1,2,3,4]⟩,⟨6,7,[0,4,3,2,1]⟩,⟨6,9,[0,4,3,11,2]⟩,⟨6,11,[0,1,9,2,3]⟩,⟨6,12,[0,1,2,11,3]⟩,⟨6,13,[0,1,2,3,4]⟩,⟨6,14,[0,1,2,3,4]⟩,⟨7,9,[1]⟩,⟨7,11,[1,0,4,3,2]⟩,⟨7,12,[1,9,2,11,3]⟩,⟨7,13,[1,2,11,3,4]⟩,⟨7,14,[1,2,11,3,4]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,12,[2,1,0,4,3]⟩,⟨9,13,[1,2,11,3,4]⟩,⟨9,14,[1,2,11,3,4]⟩,⟨11,12,[3]⟩,⟨11,13,[3,2,1,0,4]⟩,⟨11,14,[3,2,1,0,4]⟩,⟨12,13,[3,2,1,0,4]⟩,⟨12,14,[3,2,1,0,4]⟩,⟨13,14,[4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked6 : coverOK marks6 exits6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks8 : Fin 5 → Bool := ![false,false,false,true,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits8 : Cover := ⟨[(5,11),(6,11),(7,13),(8,13),(9,14),(10,14)],[⟨5,6,[0]⟩,⟨5,7,[0,4,3,2,1]⟩,⟨5,8,[0,4,3,2,1]⟩,⟨5,9,[0,4,13,3,2]⟩,⟨5,10,[0,4,13,3,2]⟩,⟨5,13,[0,1,2,3,4]⟩,⟨5,14,[0,1,2,3,4]⟩,⟨6,7,[0,4,3,2,1]⟩,⟨6,8,[0,4,3,2,1]⟩,⟨6,9,[0,4,13,3,2]⟩,⟨6,10,[0,4,13,3,2]⟩,⟨6,13,[0,1,2,3,4]⟩,⟨6,14,[0,1,2,3,4]⟩,⟨7,8,[1]⟩,⟨7,9,[1,0,4,3,2]⟩,⟨7,10,[1,0,4,3,2]⟩,⟨7,11,[1,0,4,13,3]⟩,⟨7,14,[1,2,3,13,4]⟩,⟨8,9,[1,0,4,3,2]⟩,⟨8,10,[1,0,4,3,2]⟩,⟨8,11,[1,0,4,13,3]⟩,⟨8,14,[1,2,3,13,4]⟩,⟨9,10,[2]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,13,[2,1,0,4,3]⟩,⟨10,11,[2,1,0,4,3]⟩,⟨10,13,[2,1,0,4,3]⟩,⟨11,13,[3]⟩,⟨11,14,[3,2,1,0,4]⟩,⟨13,14,[4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked8 : coverOK marks8 exits8 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks9 : Fin 5 → Bool := ![true,false,false,true,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits9 : Cover := ⟨[],[⟨5,7,[0]⟩,⟨5,8,[0,4,3,2,1]⟩,⟨5,9,[0,4,13,3,2]⟩,⟨5,10,[0,4,13,3,2]⟩,⟨5,11,[0,7,1,2,3]⟩,⟨5,13,[0,7,1,2,3]⟩,⟨5,14,[0,1,2,3,4]⟩,⟨7,8,[1]⟩,⟨7,9,[1,0,4,3,2]⟩,⟨7,10,[1,0,4,3,2]⟩,⟨7,11,[1,0,4,13,3]⟩,⟨7,13,[0,1,2,3,4]⟩,⟨7,14,[1,2,3,13,4]⟩,⟨8,9,[1,0,4,3,2]⟩,⟨8,10,[1,0,4,3,2]⟩,⟨8,11,[1,7,0,4,3]⟩,⟨8,13,[1,7,0,4,3]⟩,⟨8,14,[1,2,3,13,4]⟩,⟨9,10,[2]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,13,[2,1,7,0,4]⟩,⟨9,14,[2,1,7,0,4]⟩,⟨10,11,[2,1,0,4,3]⟩,⟨10,13,[2,1,7,0,4]⟩,⟨10,14,[2,1,7,0,4]⟩,⟨11,13,[3]⟩,⟨11,14,[3,2,1,0,4]⟩,⟨13,14,[4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked9 : coverOK marks9 exits9 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks10 : Fin 5 → Bool := ![false,true,false,true,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits10 : Cover := ⟨[],[⟨5,6,[0]⟩,⟨5,7,[0,4,3,2,1]⟩,⟨5,9,[0,4,13,3,2]⟩,⟨5,10,[0,4,13,3,2]⟩,⟨5,11,[0,1,9,2,3]⟩,⟨5,13,[0,1,2,3,4]⟩,⟨5,14,[0,1,2,3,4]⟩,⟨6,7,[0,4,3,2,1]⟩,⟨6,9,[0,4,13,3,2]⟩,⟨6,10,[0,4,13,3,2]⟩,⟨6,11,[0,1,9,2,3]⟩,⟨6,13,[0,1,2,3,4]⟩,⟨6,14,[0,1,2,3,4]⟩,⟨7,9,[1]⟩,⟨7,10,[1,0,4,3,2]⟩,⟨7,11,[1,0,4,13,3]⟩,⟨7,13,[1,9,2,3,4]⟩,⟨7,14,[1,2,3,13,4]⟩,⟨9,10,[2]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,13,[2,1,0,4,3]⟩,⟨9,14,[1,2,3,13,4]⟩,⟨10,11,[2,1,0,4,3]⟩,⟨10,13,[2,9,1,0,4]⟩,⟨10,14,[2,9,1,0,4]⟩,⟨11,13,[3]⟩,⟨11,14,[3,2,1,0,4]⟩,⟨13,14,[4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked10 : coverOK marks10 exits10 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks12 : Fin 5 → Bool := ![false,false,true,true,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits12 : Cover := ⟨[],[⟨5,6,[0]⟩,⟨5,7,[0,4,3,2,1]⟩,⟨5,8,[0,4,3,2,1]⟩,⟨5,9,[0,4,13,3,2]⟩,⟨5,11,[0,4,13,3,2]⟩,⟨5,13,[0,1,2,3,4]⟩,⟨5,14,[0,1,2,3,4]⟩,⟨6,7,[0,4,3,2,1]⟩,⟨6,8,[0,4,3,2,1]⟩,⟨6,9,[0,4,13,3,2]⟩,⟨6,11,[0,4,13,3,2]⟩,⟨6,13,[0,1,2,3,4]⟩,⟨6,14,[0,1,2,3,4]⟩,⟨7,8,[1]⟩,⟨7,9,[1,0,4,3,2]⟩,⟨7,11,[1,0,4,13,3]⟩,⟨7,13,[1,2,11,3,4]⟩,⟨7,14,[1,2,3,13,4]⟩,⟨8,9,[1,0,4,3,2]⟩,⟨8,11,[1,0,4,13,3]⟩,⟨8,13,[1,2,11,3,4]⟩,⟨8,14,[1,2,3,13,4]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,13,[2,1,0,4,3]⟩,⟨9,14,[2,11,3,13,4]⟩,⟨11,13,[3]⟩,⟨11,14,[3,2,1,0,4]⟩,⟨13,14,[4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked12 : coverOK marks12 exits12 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks16 : Fin 5 → Bool := ![false,false,false,false,true]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits16 : Cover := ⟨[(5,9),(5,10),(6,11),(6,12),(7,13),(8,13)],[⟨5,6,[4,3,2,1,0]⟩,⟨5,7,[0,4,3,2,1]⟩,⟨5,8,[0,4,3,2,1]⟩,⟨5,11,[4,0,1,2,3]⟩,⟨5,12,[4,0,1,2,3]⟩,⟨5,13,[4]⟩,⟨6,7,[0,4,3,2,1]⟩,⟨6,8,[0,4,3,2,1]⟩,⟨6,9,[0,5,4,3,2]⟩,⟨6,10,[0,5,4,3,2]⟩,⟨6,13,[0,1,2,3,4]⟩,⟨7,8,[1]⟩,⟨7,9,[1,0,4,3,2]⟩,⟨7,10,[1,0,4,3,2]⟩,⟨7,11,[1,0,5,4,3]⟩,⟨7,12,[1,0,5,4,3]⟩,⟨8,9,[1,0,4,3,2]⟩,⟨8,10,[1,0,4,3,2]⟩,⟨8,11,[1,0,5,4,3]⟩,⟨8,12,[1,0,5,4,3]⟩,⟨9,10,[2]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,12,[2,1,0,4,3]⟩,⟨9,13,[2,1,0,5,4]⟩,⟨10,11,[2,1,0,4,3]⟩,⟨10,12,[2,1,0,4,3]⟩,⟨10,13,[2,1,0,5,4]⟩,⟨11,12,[3]⟩,⟨11,13,[3,2,1,0,4]⟩,⟨12,13,[3,2,1,0,4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked16 : coverOK marks16 exits16 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks17 : Fin 5 → Bool := ![true,false,false,false,true]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits17 : Cover := ⟨[],[⟨5,7,[4,3,2,1,0]⟩,⟨5,8,[0,4,3,2,1]⟩,⟨5,9,[4,0,7,1,2]⟩,⟨5,10,[4,0,7,1,2]⟩,⟨5,11,[4,0,1,2,3]⟩,⟨5,12,[4,0,1,2,3]⟩,⟨5,13,[4]⟩,⟨7,8,[1]⟩,⟨7,9,[1,0,4,3,2]⟩,⟨7,10,[1,0,4,3,2]⟩,⟨7,11,[1,0,5,4,3]⟩,⟨7,12,[1,0,5,4,3]⟩,⟨7,13,[0,1,2,3,4]⟩,⟨8,9,[1,0,4,3,2]⟩,⟨8,10,[1,0,4,3,2]⟩,⟨8,11,[1,7,0,4,3]⟩,⟨8,12,[1,7,0,4,3]⟩,⟨8,13,[1,7,0,5,4]⟩,⟨9,10,[2]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,12,[2,1,0,4,3]⟩,⟨9,13,[2,1,7,0,4]⟩,⟨10,11,[2,1,0,4,3]⟩,⟨10,12,[2,1,0,4,3]⟩,⟨10,13,[2,1,7,0,4]⟩,⟨11,12,[3]⟩,⟨11,13,[3,2,1,0,4]⟩,⟨12,13,[3,2,1,0,4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked17 : coverOK marks17 exits17 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks18 : Fin 5 → Bool := ![false,true,false,false,true]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits18 : Cover := ⟨[],[⟨5,6,[4,3,2,1,0]⟩,⟨5,7,[4,3,2,9,1]⟩,⟨5,9,[0,4,3,2,1]⟩,⟨5,10,[4,0,1,9,2]⟩,⟨5,11,[4,0,1,2,3]⟩,⟨5,12,[4,0,1,2,3]⟩,⟨5,13,[4]⟩,⟨6,7,[0,4,3,2,1]⟩,⟨6,9,[0,5,4,3,2]⟩,⟨6,10,[0,5,4,3,2]⟩,⟨6,11,[0,1,9,2,3]⟩,⟨6,12,[0,1,9,2,3]⟩,⟨6,13,[0,1,2,3,4]⟩,⟨7,9,[1]⟩,⟨7,10,[1,0,4,3,2]⟩,⟨7,11,[1,0,5,4,3]⟩,⟨7,12,[1,0,5,4,3]⟩,⟨7,13,[1,9,2,3,4]⟩,⟨9,10,[2]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,12,[2,1,0,4,3]⟩,⟨9,13,[2,1,0,5,4]⟩,⟨10,11,[2,1,0,4,3]⟩,⟨10,12,[2,1,0,4,3]⟩,⟨10,13,[2,9,1,0,4]⟩,⟨11,12,[3]⟩,⟨11,13,[3,2,1,0,4]⟩,⟨12,13,[3,2,1,0,4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked18 : coverOK marks18 exits18 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks20 : Fin 5 → Bool := ![false,false,true,false,true]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits20 : Cover := ⟨[],[⟨5,6,[4,3,2,1,0]⟩,⟨5,7,[4,3,11,2,1]⟩,⟨5,8,[4,3,11,2,1]⟩,⟨5,9,[0,4,3,11,2]⟩,⟨5,11,[4,0,1,2,3]⟩,⟨5,12,[4,0,1,2,3]⟩,⟨5,13,[4]⟩,⟨6,7,[0,4,3,2,1]⟩,⟨6,8,[0,4,3,2,1]⟩,⟨6,9,[0,5,4,3,2]⟩,⟨6,11,[0,5,4,3,2]⟩,⟨6,12,[0,1,2,11,3]⟩,⟨6,13,[0,1,2,3,4]⟩,⟨7,8,[1]⟩,⟨7,9,[1,0,4,3,2]⟩,⟨7,11,[1,0,5,4,3]⟩,⟨7,12,[1,0,5,4,3]⟩,⟨7,13,[1,2,11,3,4]⟩,⟨8,9,[1,0,4,3,2]⟩,⟨8,11,[1,0,5,4,3]⟩,⟨8,12,[1,0,5,4,3]⟩,⟨8,13,[1,2,11,3,4]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,12,[2,1,0,4,3]⟩,⟨9,13,[2,1,0,5,4]⟩,⟨11,12,[3]⟩,⟨11,13,[3,2,1,0,4]⟩,⟨12,13,[3,2,1,0,4]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked20 : coverOK marks20 exits20 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks24 : Fin 5 → Bool := ![false,false,false,true,true]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def exits24 : Cover := ⟨[],[⟨5,6,[4,3,2,1,0]⟩,⟨5,7,[4,13,3,2,1]⟩,⟨5,8,[4,13,3,2,1]⟩,⟨5,9,[0,4,13,3,2]⟩,⟨5,10,[0,4,13,3,2]⟩,⟨5,11,[4,0,1,2,3]⟩,⟨5,13,[4]⟩,⟨6,7,[0,4,3,2,1]⟩,⟨6,8,[0,4,3,2,1]⟩,⟨6,9,[0,5,4,3,2]⟩,⟨6,10,[0,5,4,3,2]⟩,⟨6,11,[0,5,4,13,3]⟩,⟨6,13,[0,1,2,3,4]⟩,⟨7,8,[1]⟩,⟨7,9,[1,0,4,3,2]⟩,⟨7,10,[1,0,4,3,2]⟩,⟨7,11,[1,0,5,4,3]⟩,⟨7,13,[1,0,5,4,3]⟩,⟨8,9,[1,0,4,3,2]⟩,⟨8,10,[1,0,4,3,2]⟩,⟨8,11,[1,0,5,4,3]⟩,⟨8,13,[1,0,5,4,3]⟩,⟨9,10,[2]⟩,⟨9,11,[2,1,0,4,3]⟩,⟨9,13,[2,1,0,5,4]⟩,⟨10,11,[2,1,0,4,3]⟩,⟨10,13,[2,1,0,5,4]⟩,⟨11,13,[3]⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked24 : coverOK marks24 exits24 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_cover (m : Fin 5 → Bool) (h : pentMarkCount m = 1 ∨ pentMarkCount m = 2) :
    ∃ d : Cover, coverOK m d = true := by
  obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e : Bool, m = ![a,b,c,d,e] :=
    ⟨m 0,m 1,m 2,m 3,m 4,by funext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · exact (absurd h (by decide))
  · exact ⟨exits16,checked16⟩
  · exact ⟨exits8,checked8⟩
  · exact ⟨exits24,checked24⟩
  · exact ⟨exits4,checked4⟩
  · exact ⟨exits20,checked20⟩
  · exact ⟨exits12,checked12⟩
  · exact (absurd h (by decide))
  · exact ⟨exits2,checked2⟩
  · exact ⟨exits18,checked18⟩
  · exact ⟨exits10,checked10⟩
  · exact (absurd h (by decide))
  · exact ⟨exits6,checked6⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨exits1,checked1⟩
  · exact ⟨exits17,checked17⟩
  · exact ⟨exits9,checked9⟩
  · exact (absurd h (by decide))
  · exact ⟨exits5,checked5⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨exits3,checked3⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
end Pentagon64Finite.ExitPath
namespace Pentagon64Finite
open Finset SimpleGraph
open ExitPath

theorem double_exterior_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (sq : ∀ a u b v, G.Adj a u → G.Adj u b → G.Adj b v → G.Adj v a → a = b ∨ u = v)
    (c : (cycleGraph 5).Copy G) (deg : ∀ i, G.degree (c i) = 4)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (hm : pentMarkCount (pentMarks c) = 1 ∨ pentMarkCount (pentMarks c) = 2) :
    (univ.filter (fun z => z ∉ pentRim c ∧ z ∉ pentPorts c ∧ 2 ≤ (G.neighborFinset z ∩ pentPorts c).card)).card
      ≤ (if pentMarkCount (pentMarks c) = 1 then 6 else 0) := by
  classical
  let m := pentMarks c
  obtain ⟨L⟩ := labels_of_pentagon sq c deg
  obtain ⟨f,corner,inj,edge,image⟩ := realize_pentagon_with_corners c L
  obtain ⟨deck,valid⟩ := small_cover m hm
  simp only [coverOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,true_implies,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,List.contains_iff_mem,List.any_eq_true,beq_iff_eq] at valid
  let Q := univ.filter (fun z => z ∉ pentRim c ∧ z ∉ pentPorts c ∧ 2 ≤ (G.neighborFinset z ∩ pentPorts c).card)
  have ext {z} (hz : z ∈ Q) (x : Fin 15) (ax : pentActive m x = true) : f x ≠ z := by
    obtain ⟨hr,hp,_⟩ := (mem_filter.mp hz).2
    rcases classifyID x with ⟨i,rfl⟩ | ⟨i,s,rfl⟩
    · intro e
      exact hr (by rw [←e,corner]; exact mem_image_of_mem c (mem_univ i))
    · intro e
      apply hp
      rw [← image,←e]
      exact mem_image_of_mem f ((liveSide ..).2 ⟨i,s,rfl,(activeSide ..).1 ax⟩)
  have select (z : V) (hz : z ∈ Q) : ∃ e ∈ deck.allowed, e ∈ pentPairs m ∧
      G.Adj z (f e.1) ∧ G.Adj z (f e.2) := by
    have hb := (mem_filter.mp hz).2.2.2
    obtain ⟨u,v,hu,hv,ne⟩ := one_lt_card_iff.mp (show 1 < _ from hb)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (image ▸ (mem_inter.mp hu).2)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (image ▸ (mem_inter.mp hv).2)
    have iAdj := (G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1
    have jAdj := (G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1
    have pair {s t : Fin 15} (hs : s ∈ pentLivePorts m) (ht : t ∈ pentLivePorts m) (lt : s<t)
        (sa : G.Adj z (f s)) (ta : G.Adj z (f t)) : (s,t) ∈ deck.allowed := by
      have member : (s,t) ∈ pentPairs m := mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,lt⟩
      rcases valid.2 s t with (absent|ok) | ⟨w,hw,ws,wt⟩
      · exact (absent member).elim
      · exact ok
      · exact (ExitPath.path_blocks m f inj edge no4 no8 z (ext hz) w (valid.1.2 _ hw)
          (ws ▸ sa) (wt ▸ ta)).elim
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg f e)) with h|h
    · exact ⟨_,pair hi hj h iAdj jAdj,mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,h⟩,iAdj,jAdj⟩
    · exact ⟨_,pair hj hi h jAdj iAdj,mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,h⟩,jAdj,iAdj⟩
  let chosen (z : V) : Fin 15 × Fin 15 := if hz : z ∈ Q then (select z hz).choose else (0,0)
  have good {z : V} (hz : z ∈ Q) : chosen z ∈ deck.allowed ∧ chosen z ∈ pentPairs m ∧
      G.Adj z (f (chosen z).1) ∧ G.Adj z (f (chosen z).2) := by
    simpa only [chosen,dif_pos hz] using (select z hz).choose_spec
  have bound : Q.card ≤ deck.allowed.toFinset.card := by
    apply card_le_card_of_injOn chosen
    · intro z hz
      exact List.mem_toFinset.mpr (good hz).1
    · intro y hy z hz eq
      obtain ⟨_,chain,ya,yb⟩ := good hy
      obtain ⟨_,_,za,zb⟩ := good hz
      rw [←eq] at za zb
      have idx := mem_filter.mp chain
      have ends := mem_product.mp idx.1
      have a1 := (mem_filter.mp ends.1).2.2
      have a2 := (mem_filter.mp ends.2).2.2
      exact (sq _ _ _ _ ya za.symm zb yb.symm).resolve_right (fun h => idx.2.ne (inj a1 a2 h))
  exact bound.trans ((List.toFinset_card_le _).trans valid.1.1)
end Pentagon64Finite
namespace Pentagon64Finite
open Finset SimpleGraph

/-- Two fresh vertices are forced if every length-three path from a special port
through two external vertices ends either at the same port or at its one
possible partner. A port edge at the special port rules out the partner. -/
theorem two_near_far_vertices {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R P : Finset V) (d u : V)
    (quartic : ∀ x, G.degree x = 4)
    (sq : ∀ a c b y, G.Adj a c → G.Adj c b → G.Adj b y → G.Adj y a → a = b ∨ c = y)
    (dp : d ∈ P) (up : u ∈ P)
    (outside : ∀ x ∉ R, x ∉ P → ∀ r ∈ R, ¬G.Adj x r)
    (twoR : (G.neighborFinset d ∩ R).card ≤ 2)
    (oneP : (G.neighborFinset d ∩ P).card ≤ 1)
    (cap : ∀ x ∉ R, x ∉ P → (G.neighborFinset x ∩ P).card ≤ 1)
    (restrict : ∀ x ∉ R, x ∉ P → G.Adj d x → ∀ y ∉ R, y ∉ P → G.Adj x y →
      ∀ q ∈ P, G.Adj y q → q=d ∨ (q=u ∧ ∀ t ∈ P, ¬ G.Adj d t)) :
    2 ≤ (univ.filter (fun x => x ∉ R ∧ x ∉ P ∧ (∀ t ∈ P, ¬G.Adj x t) ∧ ∃ a, a ∉ R ∧ a ∉ P ∧ G.Adj d a ∧ G.Adj a x)).card := by
  classical
  let F := univ.filter (fun x => x ∉ R ∧ x ∉ P ∧ (∀ t ∈ P, ¬G.Adj x t) ∧ ∃ a, a ∉ R ∧ a ∉ P ∧ G.Adj d a ∧ G.Adj a x)
  let N := G.neighborFinset
  have common {a b : V} (ne : a ≠ b) : (N a ∩ N b).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    exact (sq a x b y ((G.mem_neighborFinset ..).mp (mem_inter.mp hx).1)
      ((G.mem_neighborFinset ..).mp (mem_inter.mp hx).2).symm
      ((G.mem_neighborFinset ..).mp (mem_inter.mp hy).2)
      ((G.mem_neighborFinset ..).mp (mem_inter.mp hy).1).symm).resolve_left ne
  have cn (a) : (N a).card = 4 := (G.card_neighborFinset_eq_degree _).trans (quartic a)
  let S := N d \ (R ∪ P)
  have cut (x) (hx : x ∈ S) : G.Adj d x ∧ x ∉ R ∧ x ∉ P := by
    obtain ⟨ex,no⟩ := mem_sdiff.mp hx
    exact ⟨(G.mem_neighborFinset ..).mp ex,fun h => no (mem_union_left _ h),
      fun h => no (mem_union_right _ h)⟩
  have rem := card_inter_add_card_sdiff (N d) (R ∪ P)
  have unionbound := card_union_le (N d ∩ R) (N d ∩ P)
  rw [←inter_union_distrib_left] at unionbound
  change _ + S.card = _ at rem
  have degree := cn d
  have ndp : (N d ∩ P).card ≤ 1 := oneP
  have ndr : (N d ∩ R).card ≤ 2 := twoR
  have cover (x) (hx : x ∈ S) :
      N x ⊆ ({d} ∪ (N x ∩ N d)) ∪
          ((if ∃ t ∈ P, G.Adj d t then ∅ else (N x ∩ N u)) ∪ (N x ∩ F)) := by
    obtain ⟨dx,xr,xp⟩ := cut x hx
    intro y hy
    have xy := (G.mem_neighborFinset ..).mp hy
    by_cases inP : y ∈ P
    · have only := card_le_one_iff.mp (cap x xr xp) (mem_inter.mpr
          ⟨(G.mem_neighborFinset ..).mpr dx.symm,dp⟩) (mem_inter.mpr ⟨hy,inP⟩)
      exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr only.symm))
    have yr : y ∉ R := fun yr => outside x xr xp y yr xy
    by_cases link : ∃ q ∈ P, G.Adj y q
    · obtain ⟨q,qp,qy⟩ := link
      rcases restrict x xr xp dx y yr inP xy q qp qy with rfl | ⟨rfl,isol⟩
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr
          ⟨hy,(G.mem_neighborFinset ..).mpr qy.symm⟩))
      · have no : ¬ ∃ t ∈ P, G.Adj d t := fun ⟨t,ht,et⟩ => isol t ht et
        rw [if_neg no]
        exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hy,(G.mem_neighborFinset ..).mpr qy.symm⟩))
    · have far : y ∈ F := mem_filter.mpr ⟨mem_univ _,yr,inP,(fun t ht h => link ⟨t,ht,h⟩),x,xr,xp,dx,xy⟩
      exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hy,far⟩))
  have intake (x) (hx : x ∈ S) :
      2 ≤ (if ∃ t ∈ P, G.Adj d t then 0 else 1) + (N x ∩ F).card := by
    have h := card_le_card (cover x hx)
    let U := if ∃ t ∈ P, G.Adj d t then ∅ else (N x ∩ N u)
    have h1 := card_union_le ({d} ∪ (N x ∩ N d)) (U ∪ (N x ∩ F))
    have h2 := card_union_le ({d} : Finset V) (N x ∩ N d)
    have h3 := card_union_le U (N x ∩ F)
    have xd : x ≠ d := (cut x hx).1.ne.symm
    have xu : x ≠ u := fun e => (cut x hx).2.2 (e ▸ up)
    have h4 := common xd
    have h5 := common xu
    have h6 := cn x
    change _ ≤ #(({d} ∪ (N x ∩ N d)) ∪ (U ∪ (N x ∩ F))) at h
    rw [card_singleton] at h2
    by_cases ex : ∃ t ∈ P, G.Adj d t
    · have uu : U = ∅ := if_pos ex
      rw [if_pos ex]
      have us : U.card = 0 := by rw [uu,card_empty]
      omega
    · have uu : U = N x ∩ N u := if_neg ex
      rw [if_neg ex]
      have us : U.card ≤ 1 := uu ▸ h5
      omega
  by_cases ex : ∃ t ∈ P, G.Adj d t
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have h := intake x hx
    rw [if_pos ex] at h
    exact (show 2 ≤ (N x ∩ F).card by omega).trans (card_le_card (inter_subset_right ..))
  · have none : N d ∩ P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ex ⟨_,(mem_inter.mp hx).2,(G.mem_neighborFinset ..).mp (mem_inter.mp hx).1⟩
    have zero : (N d ∩ P).card = 0 := by rw [none,card_empty]
    obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp (show 1 < S.card by omega)
    have get (a) (ha : a ∈ S) : ∃ b ∈ F, G.Adj a b := by
      have h := intake a ha
      rw [if_neg ex] at h
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (N a ∩ F).card by omega)
      exact ⟨_,(mem_inter.mp hb).2,(G.mem_neighborFinset ..).mp (mem_inter.mp hb).1⟩
    obtain ⟨b,hb,ab⟩ := get x hx
    obtain ⟨e,he,ae⟩ := get y hy
    apply one_lt_card_iff.mpr
    refine ⟨b,e,hb,he,?_⟩
    rintro rfl
    have eq := (sq x d y b (cut x hx).1.symm (cut y hy).1 ae ab.symm).resolve_left xy
    exact (mem_filter.mp hb).2.2.1 (eq ▸ dp)

end Pentagon64Finite
namespace Pentagon64Finite
open Finset SimpleGraph
namespace Far

def extra (m : Fin 5 → Bool) (d v : Fin 15) (i j : Fin 15) : Bool :=
  pentBase m i j || (i == d && j == v) || (i == v && j == d)

def row (d q : Fin 15) (mid : List (Fin 15)) := d :: (mid ++ [q])

def routeOK (m : Fin 5 → Bool) (rel : Fin 15 → Fin 15 → Bool) (n : Nat)
    (d q : Fin 15) (mid : List (Fin 15)) : Bool :=
  ((mid.length == n) || (mid.length == n+4)) &&
    decide (row d q mid).Nodup && (row d q mid).all (pentActive m) &&
    decide ((row d q mid).IsChain (fun a b => rel a b = true))

structure Deck where
  d : Fin 15
  u : Fin 15
  anchor : Fin 5
  paths : List (List (Fin 15))
  extension : List (Bool × List (Fin 15))

def isOK (m : Fin 5 → Bool) (C : Deck) : Bool :=
  decide (C.d ∈ pentLivePorts m ∧ C.u ∈ pentLivePorts m) &&
  pentBase m (pentCorner C.anchor) C.d && pentBase m (pentCorner (C.anchor+1)) C.d &&
  (List.finRange 15).all fun v =>
    (!decide (v ∈ pentLivePorts m ∧ v ≠ C.d)) ||
    (((v == C.u) || routeOK m (pentBase m) 0 C.d v ((C.paths[v.val]?).getD [])) &&
     (let w := (C.extension[v.val]?).getD (false,[])
      if w.1 then routeOK m (pentBase m) 2 C.d v w.2
      else routeOK m (extra m C.d v) 0 C.d C.u w.2))

private theorem extend3 {V : Type*} {G : SimpleGraph V} {m : Fin 5 → Bool} {f : Fin 15 → V}
    (inj : Set.InjOn f {a | pentActive m a = true}) {rel : Fin 15 → Fin 15 → Bool}
    (edge : ∀ i j, rel i j = true → G.Adj (f i) (f j)) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    {d q : Fin 15} {mid : List (Fin 15)} (ok : routeOK m rel 0 d q mid = true)
    {x y : V} (outx : ∀ i, pentActive m i = true → f i ≠ x)
    (outy : ∀ i, pentActive m i = true → f i ≠ y)
    (dx : G.Adj (f d) x) (xy : G.Adj x y) (yq : G.Adj y (f q)) : False := by
  simp only [routeOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ok
  let w := row d q mid
  have nd : (w.map f).Nodup := List.Nodup.map_on
    (fun i hi j hj h => inj (ok.1.2 i hi) (ok.1.2 j hj) h) ok.1.1.2
  have nn {z : V} (out : ∀ i, pentActive m i = true → f i ≠ z) : z ∉ w.map f := by
    rintro h; obtain ⟨i,hi,e⟩ := List.mem_map.mp h
    exact out i (ok.1.2 i hi) e
  let l := y :: x :: w.map f
  have len : l.length=4 ∨ l.length=8 := by
    have h := ok.1.1.1
    simp only [l,w,row,List.length_cons,List.length_map,List.length_append,List.length_nil]
    omega
  have c := portRing G l (by omega) (List.nodup_cons.mpr ⟨by simp [nn outy,xy.ne.symm],
    List.nodup_cons.mpr ⟨nn outx,nd⟩⟩) (by
      apply List.isChain_cons_cons.mpr
      refine ⟨xy.symm, List.isChain_cons.mpr ⟨?_, List.isChain_map_of_isChain f edge ok.2⟩⟩
      simpa [w,row] using dx.symm) (by
    intro _
    simpa [l,w,row] using yq.symm)
  rcases len with h|h
  · exact no4 (h ▸ c)
  · exact no8 (h ▸ c)

private theorem close1 {V : Type*} {G : SimpleGraph V} {m : Fin 5 → Bool} {f : Fin 15 → V}
    (inj : Set.InjOn f {a | pentActive m a = true})
    (edge : ∀ i j, pentBase m i j = true → G.Adj (f i) (f j)) (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    {d v : Fin 15} {mid : List (Fin 15)} (ok : routeOK m (pentBase m) 2 d v mid = true)
    (adj : G.Adj (f d) (f v)) : False := by
  simp only [routeOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ok
  let l := (row d v mid).map f
  have len : l.length=4 ∨ l.length=8 := by
    have h := ok.1.1.1
    simp only [l,row,List.length_cons,List.length_map,List.length_append,List.length_nil]
    omega
  have c := portRing G l (by omega)
    (List.Nodup.map_on (fun i hi j hj h => inj (ok.1.2 i hi) (ok.1.2 j hj) h) ok.1.1.2)
    (List.isChain_map_of_isChain f edge ok.2) (by intro _; simpa [l,row] using adj.symm)
  rcases len with h|h
  · exact no4 (h ▸ c)
  · exact no8 (h ▸ c)

end Far
end Pentagon64Finite
namespace Pentagon64Finite.Far
open Finset SimpleGraph
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks3 : Fin 5 → Bool := ![true,true,false,false,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def data3 : Deck := ⟨7,5,0,[[],[],[],[],[],[],[],[],[],[0,4,3,2],[0,4,3,2],[1,9,2,3],[1,9,2,3],[1,2,3,4],[1,2,3,4]],[(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[9,2,1,0]),(false,[10,2,1,0]),(false,[11,3,4,0]),(false,[12,3,4,0]),(true,[0,4]),(true,[0,4])]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem verified3 : isOK marks3 data3 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks6 : Fin 5 → Bool := ![false,true,true,false,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def data6 : Deck := ⟨9,7,1,[[],[],[],[],[],[2,3,4,0],[2,3,4,0],[],[],[],[],[1,0,4,3],[1,2,11,3],[2,11,3,4],[2,11,3,4]],[(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(true,[1,2,11,3,4,0]),(true,[1,2,11,3,4,0]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[11,3,2,1]),(false,[12,3,2,1]),(false,[13,4,0,1]),(false,[14,4,0,1])]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem verified6 : isOK marks6 data6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks12 : Fin 5 → Bool := ![false,false,true,true,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def data12 : Deck := ⟨11,9,2,[[],[],[],[],[],[3,13,4,0],[3,13,4,0],[3,4,0,1],[3,4,0,1],[],[],[],[],[2,1,0,4],[2,3,13,4]],[(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[5,0,1,2]),(false,[6,0,1,2]),(true,[2,3,13,4,0,1]),(true,[2,3,13,4,0,1]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[13,4,3,2]),(false,[14,4,3,2])]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem verified12 : isOK marks12 data12 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks24 : Fin 5 → Bool := ![false,false,false,true,true]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def data24 : Deck := ⟨13,11,3,[[],[],[],[],[],[3,2,1,0],[3,4,5,0],[4,5,0,1],[4,5,0,1],[4,0,1,2],[4,0,1,2],[],[],[],[]],[(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[5,0,4,3]),(false,[6,0,4,3]),(false,[7,1,2,3]),(false,[8,1,2,3]),(true,[3,4,5,0,1,2]),(true,[3,4,5,0,1,2]),(false,[]),(false,[]),(false,[]),(false,[])]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem verified24 : isOK marks24 data24 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def marks17 : Fin 5 → Bool := ![true,false,false,false,true]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def data17 : Deck := ⟨5,13,4,[[],[],[],[],[],[],[],[4,3,2,1],[4,3,2,1],[4,0,1,2],[4,0,1,2],[0,1,2,3],[0,1,2,3],[],[]],[(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[7,1,0,4]),(false,[8,1,0,4]),(false,[9,2,3,4]),(false,[10,2,3,4]),(true,[4,3]),(true,[4,3]),(false,[]),(false,[])]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem verified17 : isOK marks17 data17 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem getDeck (m : Fin 5 → Bool) (h : pentMarkCount m = 2 ∧ pentAdjacentMarks m = true) :
    ∃ d : Deck, isOK m d = true := by
  obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e : Bool, m = ![a,b,c,d,e] :=
    ⟨m 0,m 1,m 2,m 3,m 4,by funext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨data24,verified24⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨data12,verified12⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨data6,verified6⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨data17,verified17⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨data3,verified3⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
end Pentagon64Finite.Far
namespace Pentagon64Finite.Far
open Finset SimpleGraph
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def other3 : Deck := ⟨9,10,1,[[],[],[],[],[],[2,3,4,0],[],[2,3,4,0],[],[],[],[1,0,4,3],[1,0,4,3],[2,1,0,4],[2,1,0,4]],[(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[5,0,1,2]),(false,[]),(false,[7,0,1,2]),(false,[]),(false,[]),(false,[]),(true,[2,3]),(true,[2,3]),(false,[13,4,3,2]),(false,[14,4,3,2])]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tested3 : isOK marks3 other3 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def other6 : Deck := ⟨11,12,2,[[],[],[],[],[],[3,2,1,0],[3,2,1,0],[3,4,0,1],[],[3,4,0,1],[],[],[],[2,1,0,4],[2,1,0,4]],[(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[5,0,4,3]),(false,[6,0,4,3]),(false,[7,1,2,3]),(false,[]),(false,[9,1,2,3]),(false,[]),(false,[]),(false,[]),(true,[3,4]),(true,[3,4])]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tested6 : isOK marks6 other6 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def other12 : Deck := ⟨13,14,3,[[],[],[],[],[],[3,2,1,0],[3,2,1,0],[4,3,2,1],[4,3,2,1],[4,3,11,2],[],[4,0,1,2],[],[],[]],[(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(true,[4,3,11,2,1,0]),(true,[4,3,11,2,1,0]),(false,[7,1,0,4]),(false,[8,1,0,4]),(false,[9,2,3,4]),(false,[]),(false,[11,2,3,4]),(false,[]),(false,[]),(false,[])]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tested12 : isOK marks12 other12 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def other24 : Deck := ⟨5,6,4,[[],[],[],[],[],[],[],[4,3,2,1],[4,3,2,1],[4,13,3,2],[4,13,3,2],[0,4,13,3],[],[0,1,2,3],[]],[(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(true,[0,4,13,3,2,1]),(true,[0,4,13,3,2,1]),(false,[9,2,1,0]),(false,[10,2,1,0]),(false,[11,3,4,0]),(false,[]),(false,[13,3,4,0]),(false,[])]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tested24 : isOK marks24 other24 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def other17 : Deck := ⟨7,8,0,[[],[],[],[],[],[1,2,3,4],[],[],[],[0,4,3,2],[0,4,3,2],[1,0,4,3],[1,0,4,3],[1,2,3,4],[]],[(false,[]),(false,[]),(false,[]),(false,[]),(false,[]),(false,[5,4,0,1]),(false,[]),(false,[]),(false,[]),(true,[1,2]),(true,[1,2]),(false,[11,3,2,1]),(false,[12,3,2,1]),(false,[13,4,0,1]),(false,[])]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tested17 : isOK marks17 other17 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem twin_decks (m : Fin 5 → Bool) (h : pentMarkCount m = 2 ∧ pentAdjacentMarks m = true) :
    ∃ A B : Deck, isOK m A = true ∧ isOK m B = true ∧ A.d ≠ B.d ∧ B.anchor = A.anchor+1 := by
  obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e : Bool, m = ![a,b,c,d,e] :=
    ⟨m 0,m 1,m 2,m 3,m 4,by funext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨data24,other24,verified24,tested24,by decide,by decide⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨data12,other12,verified12,tested12,by decide,by decide⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨data6,other6,verified6,tested6,by decide,by decide⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨data17,other17,verified17,tested17,by decide,by decide⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨data3,other3,verified3,tested3,by decide,by decide⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
end Pentagon64Finite.Far
namespace Pentagon64Finite
open Finset SimpleGraph
theorem adjacent_four_far_vertices {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (sq : ∀ a u b v, G.Adj a u → G.Adj u b → G.Adj b v → G.Adj v a → a = b ∨ u = v)
    (c : (cycleGraph 5).Copy G) (deg : ∀ x, G.degree x = 4)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (hm : pentMarkCount (pentMarks c) = 2 ∧ pentAdjacentMarks (pentMarks c) = true)
    (cap : ∀ x ∉ pentRim c, x ∉ pentPorts c → (G.neighborFinset x ∩ pentPorts c).card ≤ 1) :
    4 ≤ (univ.filter (fun x => x ∉ pentRim c ∧ x ∉ pentPorts c ∧ ∀ t ∈ pentPorts c, ¬G.Adj x t)).card := by
  classical
  let m := pentMarks c
  obtain ⟨L⟩ := labels_of_pentagon sq c (fun i => deg _)
  obtain ⟨f,corner,inj,base,img⟩ := realize_pentagon_with_corners c L
  have ports {v} (hv : v ∈ pentLivePorts m) : f v ∈ pentPorts c := img ▸ mem_image_of_mem f hv
  have idx {z} (hr : z ∉ pentRim c) (hp : z ∉ pentPorts c) (v : Fin 15) (act : pentActive m v = true) : f v ≠ z := by
    rcases classifyID v with ⟨i,rfl⟩|⟨i,s,rfl⟩
    · intro e; exact hr (by rw [←e,corner]; exact mem_image_of_mem c (mem_univ i))
    · intro e; exact hp (e ▸ ports ((liveSide ..).2 ⟨i,s,rfl,(activeSide ..).1 act⟩))
  let F := univ.filter (fun x => x ∉ pentRim c ∧ x ∉ pentPorts c ∧ ∀ t ∈ pentPorts c, ¬G.Adj x t)
  let S (d : V) := univ.filter (fun x => x ∉ pentRim c ∧ x ∉ pentPorts c ∧
    (∀ t ∈ pentPorts c, ¬G.Adj x t) ∧ ∃ a, a ∉ pentRim c ∧ a ∉ pentPorts c ∧ G.Adj d a ∧ G.Adj a x)
  have localReach (C : Far.Deck) (w : Far.isOK m C = true) : 2 ≤ (S (f C.d)).card := by
    simp only [Far.isOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
      true_implies,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq] at w
    have ports {v} (hv : v ∈ pentLivePorts m) : f v ∈ pentPorts c := img ▸ mem_image_of_mem f hv
    have dp := ports w.1.1.1.1
    have dr : f C.d ∉ pentRim c := (mem_sdiff.mp dp).2
    have dual : 2 ≤ (G.neighborFinset (f C.d) ∩ pentRim c).card := by
      have first := (base _ _ w.1.1.2).symm
      have second := (base _ _ w.1.2).symm
      rw [corner] at first second
      have nd : ∀ i : Fin 5, i ≠ i+1 := by decide
      exact one_lt_card_iff.mpr ⟨_,_,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr first,
        mem_image_of_mem c (mem_univ _)⟩,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr second,
        mem_image_of_mem c (mem_univ _)⟩,c.injective.ne (nd _)⟩
    refine two_near_far_vertices G (pentRim c) (pentPorts c) (f C.d) (f C.u) deg sq dp (ports w.1.1.1.2) ?_
      (outer_rim_neighbor_card_le_two sq c dr) (double_port_capacity no4 c dr dual) cap ?_
    · intro x hx hp r hr adj
      exact hp (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨r,hr,(G.mem_neighborFinset ..).mpr adj.symm⟩,hx⟩)
    · intro x xr xp dx y yr yp xy q qp yq
      obtain ⟨v,hv,rfl⟩ := mem_image.mp (img ▸ qp)
      by_cases vd : v=C.d
      · exact Or.inl (congrArg f vd)
      right
      have rules {j} (hj : j ∈ pentLivePorts m) (ne : j ≠ C.d) := (w.2 j).resolve_left (not_not.mpr ⟨hj,ne⟩)
      have sub := rules hv vd
      have eq : v = C.u := sub.1.resolve_right (fun ok => Far.extend3 inj base no4 no8 ok
        (idx xr xp) (idx yr yp) dx xy yq)
      refine ⟨congrArg f eq,?_⟩
      intro t ht dt
      obtain ⟨k,hk,rfl⟩ := mem_image.mp (img ▸ ht)
      have kd : k ≠ C.d := fun h => dt.ne (congrArg f h).symm
      let a := (C.extension[k.val]?).getD (false,[])
      have use := (rules hk kd).2
      change (if a.1 then Far.routeOK m (pentBase m) 2 C.d k a.2 else
        Far.routeOK m (Far.extra m C.d k) 0 C.d C.u a.2) = true at use
      split_ifs at use with switch
      · exact Far.close1 inj base no4 no8 use dt
      · have edge i j (e : Far.extra m C.d k i j = true) : G.Adj (f i) (f j) := by
          simp only [Far.extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e
          rcases e with (e|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
          · exact base _ _ e
          · exact dt
          · exact dt.symm
        exact Far.extend3 inj edge no4 no8 use (idx xr xp) (idx yr yp) dx xy (eq ▸ yq)
  
  obtain ⟨A,B,ha,hb,dd,anchor⟩ := Far.twin_decks m hm
  have nA := localReach A ha
  have nB := localReach B hb
  simp only [Far.isOK,Bool.and_eq_true,decide_eq_true_eq] at ha hb
  have ports {v} (hv : v ∈ pentLivePorts m) : f v ∈ pentPorts c := img ▸ mem_image_of_mem f hv
  have pA := ports ha.1.1.1.1
  have pB := ports hb.1.1.1.1
  have dAB : f A.d ≠ f B.d := fun h => dd (inj (mem_filter.mp ha.1.1.1.1).2.2
    (mem_filter.mp hb.1.1.1.1).2.2 h)
  have edgeA := base _ _ ha.1.1.2
  have edgeB := base _ _ hb.1.2
  rw [corner] at edgeA edgeB
  rw [anchor] at edgeB
  have along : ∀ i : Fin 5, (cycleGraph 5).Adj i (i+1) := by decide
  have internal := c.toHom.map_adj (along A.anchor)
  have internal' := c.toHom.map_adj (along (A.anchor+1))
  have dis : Disjoint (S (f A.d)) (S (f B.d)) := by
    apply Finset.disjoint_left.mpr
    intro z h1 h2
    obtain ⟨zr,zp,_,a,ar,ap,da,az⟩ := (mem_filter.mp h1).2
    obtain ⟨_,_,_,b,br,bp,db,bz⟩ := (mem_filter.mp h2).2
    have ab : a ≠ b := by
      rintro rfl
      exact dAB (card_le_one_iff.mp (cap a ar ap)
        (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr da.symm,pA⟩)
        (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr db.symm,pB⟩))
    let i := A.anchor
    have arim {v} (h : v ∉ pentRim c) (j : Fin 5) : v ≠ c j := fun e => h (e ▸ mem_image_of_mem c (mem_univ j))
    have aport {v w} (h : v ∉ pentPorts c) (k : w ∈ pentPorts c) : v ≠ w := fun e => h (e ▸ k)
    have noi {v} (h : v ∈ pentPorts c) (j : Fin 5) : v ≠ c j := arim (mem_sdiff.mp h).2 j
    have different : ∀ j : Fin 5, j≠j+1 ∧ j≠j+1+1 ∧ j+1 ≠ j+1+1 := by decide
    have di := different i
    have cinj : Function.Injective (⇑c) := c.injective
    have e0 : G.Adj (f A.d) (c i) := edgeA.symm
    have e1 : G.Adj (c i) (c (i+1)) := internal
    have e2 : G.Adj (c (i+1)) (c (i+1+1)) := internal'
    have e3 : G.Adj (c (i+1+1)) (f B.d) := edgeB
    apply no8
    apply portRing G [z,a,f A.d,c i,c (i+1),c (i+1+1),f B.d,b] (by simp)
    · simp [az.ne.symm,bz.ne.symm,ab,arim ar,arim zr,aport zp pA,aport zp pB,
        aport ap pA,aport ap pB,noi pA,cinj.eq_iff,
        di.1,di.2.1,di.2.2,dAB,Ne.symm (aport bp pA),Ne.symm (aport bp pB),
        fun j => Ne.symm (arim br j),fun j => Ne.symm (noi pB j)]
    · simp [az.symm,da.symm,e0,e1,e2,e3,db]
    · simpa using bz
  have sub : S (f A.d) ∪ S (f B.d) ⊆ F := by
    intro x hx
    rcases mem_union.mp hx with h|h <;> obtain ⟨a,b,d,_⟩ := (mem_filter.mp h).2 <;>
      exact mem_filter.mpr ⟨mem_univ _,a,b,d⟩
  have cc := card_le_card sub
  rw [card_union_of_disjoint dis] at cc
  change 4 ≤ F.card
  omega

end Pentagon64Finite
namespace Pentagon64Finite.Separated
open SimpleGraph Finset

abbrev Pair := Fin 15 × Fin 15
def pairEdge (p : Pair) (i j : Fin 15) := (i==p.1 && j==p.2) || (i==p.2 && j==p.1)
def net (m : Fin 5 → Bool) (p q : Pair) (i j : Fin 15) :=
  pentBase m i j || pairEdge p i j || pairEdge q i j

def circuitOK (m : Fin 5 → Bool) (p q : Pair) (l : List (Fin 15)) : Bool :=
  ((l.length == 4) || (l.length == 8)) && decide l.Nodup && l.all (pentActive m) &&
    decide (l.IsChain (fun x y => net m p q x y = true)) &&
    net m p q (l.getLast?.getD 0) (l.head?.getD 0)

structure Spot where
  d : Fin 15
  u : Fin 15
  anchor : Fin 5
  paths : List (List (Fin 15))

def avoids (d : Fin 15) (p q : Pair) := !(d == p.1 || d == p.2 || d == q.1 || d == q.2)

def spotOK (m : Fin 5 → Bool) (p q : Pair) (s : Spot) : Bool :=
  decide (s.d ∈ pentLivePorts m ∧ s.u ∈ pentLivePorts m) &&
  pentBase m (pentCorner s.anchor) s.d && pentBase m (pentCorner (s.anchor+1)) s.d &&
  (List.finRange 15).all fun j =>
    !decide (j ∈ pentLivePorts m ∧ j ≠ s.d) || (j == s.u && avoids s.d p q) ||
      Far.routeOK m (net m p q) 0 s.d j ((s.paths[j.val]?).getD [])

inductive Verdict where
  | blocked (ring : List (Fin 15))
  | good (s : Spot)

structure Cell where
  a : Pair
  b : Pair
  v : Verdict

structure Catalog where
  singles : List (Pair × List (Fin 15))
  candidates : List Pair
  cells : List Cell

def eval (m : Fin 5 → Bool) (k : Catalog) : Bool :=
  (k.singles.all fun s => circuitOK m s.1 s.1 s.2) &&
  (k.cells.all fun c => match c.v with
    | .blocked r => circuitOK m c.a c.b r
    | .good s => spotOK m c.a c.b s) &&
  (List.finRange 15).all (fun i => (List.finRange 15).all fun j =>
     !decide ((i,j) ∈ pentPairs m) || k.candidates.contains (i,j) || k.singles.any (fun s => s.1 == (i,j))) &&
  (k.candidates.all fun a => k.candidates.all fun b =>
    (a == b) || k.cells.any (fun c => (c.a == a && c.b == b) || (c.a == b && c.b == a)))

private theorem net_sound {V : Type*} {G : SimpleGraph V} {f : Fin 15 → V} {m : Fin 5 → Bool}
    (base : ∀ i j, pentBase m i j = true → G.Adj (f i) (f j)) {a b : Pair}
    (ea : G.Adj (f a.1) (f a.2)) (eb : G.Adj (f b.1) (f b.2)) :
    ∀ i j, net m a b i j = true → G.Adj (f i) (f j) := by
  intro i j h
  simp only [net,pairEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ((h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact base _ _ h
  · exact ea
  · exact ea.symm
  · exact eb
  · exact eb.symm

private theorem circuit_false {V : Type*} {G : SimpleGraph V} {f : Fin 15 → V} {m : Fin 5 → Bool}
    (inj : Set.InjOn f {i | pentActive m i = true}) (base : ∀ i j, pentBase m i j = true → G.Adj (f i) (f j))
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) {a b : Pair} (ea : G.Adj (f a.1) (f a.2))
    (eb : G.Adj (f b.1) (f b.2)) {r : List (Fin 15)} (w : circuitOK m a b r = true) : False := by
  simp only [circuitOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at w
  have edges := net_sound base ea eb
  have len : (r.map f).length=4 ∨ (r.map f).length=8 := by simpa using w.1.1.1.1
  have last : ∀ h : r.map f ≠ [], G.Adj ((r.map f).getLast h) ((r.map f).head h) := by
    intro h
    have nr : r ≠ [] := by rintro rfl; simp at h
    have conn := edges _ _ w.2
    simpa only [List.getLast?_eq_some_getLast nr,List.head?_eq_some_head nr,Option.getD_some,
      List.getLast_map,List.head_map] using conn
  have ring := portRing G (r.map f) (by omega)
    (List.Nodup.map_on (fun x hx y hy he => inj (w.1.1.2 _ hx) (w.1.1.2 _ hy) he) w.1.1.1.2)
    (List.isChain_map_of_isChain f edges w.1.2) last
  rcases len with h|h
  · exact no4 (h ▸ ring)
  · exact no8 (h ▸ ring)

end Pentagon64Finite.Separated
namespace Pentagon64Finite.Separated
open Finset SimpleGraph
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def mark5 : Fin 5 → Bool := ![true,false,true,false,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def data5 : Catalog := ⟨[((5,7),[0,1,7,5]),((5,8),[0,1,8,5]),((5,12),[0,7,1,2,11,3,12,5]),((5,13),[0,1,2,11,3,4,13,5]),((5,14),[0,1,2,11,3,4,14,5]),((7,8),[0,1,8,7]),((7,9),[0,1,7,9,2,11,3,4]),((7,11),[1,2,11,7]),((7,13),[0,1,2,11,3,4,13,7]),((7,14),[0,1,2,11,3,4,14,7]),((8,9),[0,1,8,9,2,11,3,4]),((8,11),[0,7,1,8,11,2,3,4]),((9,11),[0,7,1,2,9,11,3,4]),((9,12),[0,7,1,2,9,12,3,4]),((11,12),[0,7,1,2,11,12,3,4]),((11,13),[0,7,1,2,3,11,13,4]),((11,14),[0,7,1,2,3,11,14,4]),((12,13),[0,1,2,11,3,12,13,4]),((12,14),[0,1,2,11,3,12,14,4])],[(5,9),(5,11),(7,12),(8,12),(8,13),(8,14),(9,13),(9,14),(13,14)],[⟨(5,9),(5,11),(.blocked [0,1,2,9,5,11,3,4])⟩,⟨(5,9),(7,12),(.blocked [0,1,7,12,3,2,9,5])⟩,⟨(5,9),(8,12),(.blocked [0,1,8,12,3,2,9,5])⟩,⟨(5,9),(8,13),(.blocked [0,4,13,8,1,2,9,5])⟩,⟨(5,9),(8,14),(.blocked [0,4,14,8,1,2,9,5])⟩,⟨(5,9),(9,13),(.blocked [0,1,2,3,4,13,9,5])⟩,⟨(5,9),(9,14),(.blocked [0,1,2,3,4,14,9,5])⟩,⟨(5,9),(13,14),(.good ⟨7,8,0,[[],[],[],[],[],[0,1,2,9],[],[],[],[0,4,3,2],[],[0,1,2,3],[0,1,2,3],[1,0,4,14],[1,0,4,13]]⟩)⟩,⟨(5,11),(7,12),(.blocked [0,1,7,12,3,2,11,5])⟩,⟨(5,11),(8,12),(.blocked [0,1,8,12,3,2,11,5])⟩,⟨(5,11),(8,13),(.blocked [0,1,8,13,4,3,11,5])⟩,⟨(5,11),(8,14),(.blocked [0,1,8,14,4,3,11,5])⟩,⟨(5,11),(9,13),(.blocked [0,4,13,9,2,3,11,5])⟩,⟨(5,11),(9,14),(.blocked [0,4,14,9,2,3,11,5])⟩,⟨(5,11),(13,14),(.good ⟨7,8,0,[[],[],[],[],[],[0,1,2,11],[],[],[],[0,4,3,2],[],[0,1,2,3],[0,1,2,3],[1,0,4,14],[1,0,4,13]]⟩)⟩,⟨(7,12),(8,12),(.blocked [0,7,12,8,1,2,3,4])⟩,⟨(7,12),(8,13),(.blocked [0,1,8,13,4,3,12,7])⟩,⟨(7,12),(8,14),(.blocked [0,1,8,14,4,3,12,7])⟩,⟨(7,12),(9,13),(.blocked [0,7,12,3,2,9,13,4])⟩,⟨(7,12),(9,14),(.blocked [0,7,12,3,2,9,14,4])⟩,⟨(7,12),(13,14),(.good ⟨7,7,0,[[],[],[],[],[],[12,3,4,0],[],[],[12,3,2,1],[0,4,3,2],[],[0,1,2,3],[0,1,2,3],[1,0,4,14],[1,0,4,13]]⟩)⟩,⟨(8,12),(8,13),(.blocked [0,1,2,3,12,8,13,4])⟩,⟨(8,12),(8,14),(.blocked [0,1,2,3,12,8,14,4])⟩,⟨(8,12),(9,13),(.blocked [1,2,9,13,4,3,12,8])⟩,⟨(8,12),(9,14),(.blocked [1,2,9,14,4,3,12,8])⟩,⟨(8,12),(13,14),(.good ⟨7,5,0,[[],[],[],[],[],[],[],[],[0,4,3,12],[0,4,3,2],[],[0,1,2,3],[0,1,2,3],[1,0,4,14],[1,0,4,13]]⟩)⟩,⟨(8,13),(8,14),(.blocked [4,13,8,14])⟩,⟨(8,13),(9,13),(.blocked [0,1,8,13,9,2,3,4])⟩,⟨(8,13),(9,14),(.good ⟨7,5,0,[[],[],[],[],[],[],[],[],[1,0,4,13],[0,4,3,2],[],[0,1,2,3],[0,1,2,3],[1,2,3,4],[0,1,2,9]]⟩)⟩,⟨(8,13),(13,14),(.blocked [1,2,11,3,4,14,13,8])⟩,⟨(8,14),(9,13),(.good ⟨7,5,0,[[],[],[],[],[],[],[],[],[1,0,4,14],[0,4,3,2],[],[0,1,2,3],[0,1,2,3],[0,1,2,9],[1,2,3,4]]⟩)⟩,⟨(8,14),(9,14),(.blocked [0,1,8,14,9,2,3,4])⟩,⟨(8,14),(13,14),(.blocked [1,2,11,3,4,13,14,8])⟩,⟨(9,13),(9,14),(.blocked [4,13,9,14])⟩,⟨(9,13),(13,14),(.blocked [0,7,1,2,9,13,14,4])⟩,⟨(9,14),(13,14),(.blocked [0,7,1,2,9,14,13,4])⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked5 : eval mark5 data5 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def mark10 : Fin 5 → Bool := ![false,true,false,true,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def data10 : Catalog := ⟨[((5,7),[0,1,7,5]),((5,9),[0,1,9,5]),((5,13),[0,1,9,2,3,4,13,5]),((5,14),[0,1,2,3,13,4,14,5]),((6,7),[0,1,7,6]),((6,9),[0,1,9,6]),((6,13),[0,1,9,2,3,4,13,6]),((6,14),[0,1,2,3,13,4,14,6]),((7,9),[0,1,7,9,2,3,13,4]),((7,10),[0,1,7,10,2,3,13,4]),((7,14),[1,7,14,4,13,3,2,9]),((9,10),[0,1,9,10,2,3,13,4]),((9,11),[0,1,2,9,11,3,13,4]),((9,13),[2,3,13,9]),((10,11),[0,1,2,10,11,3,13,4]),((10,13),[0,1,9,2,10,13,3,4]),((11,13),[0,1,9,2,3,11,13,4]),((11,14),[0,1,9,2,3,11,14,4]),((13,14),[0,1,9,2,3,13,14,4])],[(5,6),(5,10),(5,11),(6,10),(6,11),(7,11),(7,13),(9,14),(10,14)],[⟨(5,6),(5,10),(.blocked [0,4,13,3,2,10,5,6])⟩,⟨(5,6),(5,11),(.blocked [0,1,9,2,3,11,5,6])⟩,⟨(5,6),(6,10),(.blocked [0,4,13,3,2,10,6,5])⟩,⟨(5,6),(6,11),(.blocked [0,1,9,2,3,11,6,5])⟩,⟨(5,6),(7,11),(.good ⟨9,10,1,[[],[],[],[],[],[2,1,0,6],[2,1,0,5],[1,2,3,11],[],[],[],[1,0,4,3],[],[1,0,4,3],[1,2,3,4]]⟩)⟩,⟨(5,6),(7,13),(.good ⟨9,10,1,[[],[],[],[],[],[2,1,0,6],[2,1,0,5],[1,0,4,13],[],[],[],[1,0,4,3],[],[1,0,4,3],[1,2,3,4]]⟩)⟩,⟨(5,6),(9,14),(.good ⟨9,9,1,[[],[],[],[],[],[2,1,0,6],[2,1,0,5],[14,4,0,1],[],[],[14,4,3,2],[1,0,4,3],[],[1,0,4,3],[1,2,3,4]]⟩)⟩,⟨(5,6),(10,14),(.good ⟨9,7,1,[[],[],[],[],[],[2,1,0,6],[2,1,0,5],[],[],[],[1,0,4,14],[1,0,4,3],[],[1,0,4,3],[1,2,3,4]]⟩)⟩,⟨(5,10),(5,11),(.blocked [0,1,2,10,5,11,3,4])⟩,⟨(5,10),(6,10),(.blocked [0,6,10,5])⟩,⟨(5,10),(6,11),(.good ⟨9,7,1,[[],[],[],[],[],[2,3,4,0],[1,2,3,11],[],[],[],[2,1,0,5],[1,0,4,3],[],[1,0,4,3],[1,2,3,4]]⟩)⟩,⟨(5,10),(7,11),(.blocked [0,1,7,11,3,2,10,5])⟩,⟨(5,10),(7,13),(.blocked [0,1,7,13,3,2,10,5])⟩,⟨(5,10),(9,14),(.blocked [0,4,14,9,1,2,10,5])⟩,⟨(5,10),(10,14),(.blocked [0,1,2,3,4,14,10,5])⟩,⟨(5,11),(6,10),(.good ⟨9,7,1,[[],[],[],[],[],[1,2,3,11],[2,3,4,0],[],[],[],[2,1,0,6],[1,0,4,3],[],[1,0,4,3],[1,2,3,4]]⟩)⟩,⟨(5,11),(6,11),(.blocked [0,6,11,5])⟩,⟨(5,11),(7,11),(.blocked [0,4,3,2,1,7,11,5])⟩,⟨(5,11),(7,13),(.blocked [0,1,7,13,4,3,11,5])⟩,⟨(5,11),(9,14),(.blocked [0,1,9,14,4,3,11,5])⟩,⟨(5,11),(10,14),(.blocked [0,4,14,10,2,3,11,5])⟩,⟨(6,10),(6,11),(.blocked [0,1,2,10,6,11,3,4])⟩,⟨(6,10),(7,11),(.blocked [0,1,7,11,3,2,10,6])⟩,⟨(6,10),(7,13),(.blocked [0,1,7,13,3,2,10,6])⟩,⟨(6,10),(9,14),(.blocked [0,4,14,9,1,2,10,6])⟩,⟨(6,10),(10,14),(.blocked [0,1,2,3,4,14,10,6])⟩,⟨(6,11),(7,11),(.blocked [0,4,3,2,1,7,11,6])⟩,⟨(6,11),(7,13),(.blocked [0,1,7,13,4,3,11,6])⟩,⟨(6,11),(9,14),(.blocked [0,1,9,14,4,3,11,6])⟩,⟨(6,11),(10,14),(.blocked [0,4,14,10,2,3,11,6])⟩,⟨(7,11),(7,13),(.blocked [0,1,2,3,11,7,13,4])⟩,⟨(7,11),(9,14),(.blocked [1,2,9,14,4,3,11,7])⟩,⟨(7,11),(10,14),(.blocked [1,2,10,14,4,3,11,7])⟩,⟨(7,13),(9,14),(.blocked [1,2,9,14,4,3,13,7])⟩,⟨(7,13),(10,14),(.blocked [1,2,10,14,4,3,13,7])⟩,⟨(9,14),(10,14),(.blocked [0,1,9,14,10,2,3,4])⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked10 : eval mark10 data10 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def mark20 : Fin 5 → Bool := ![false,false,true,false,true]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def data20 : Catalog := ⟨[((5,6),[0,1,2,11,3,4,5,6]),((5,7),[0,1,7,5]),((5,8),[0,1,8,5]),((5,11),[3,4,5,11]),((5,12),[0,1,2,11,3,12,5,4]),((5,13),[0,1,2,11,3,4,13,5]),((6,7),[0,1,7,6]),((6,8),[0,1,8,6]),((6,9),[0,6,9,2,11,3,4,5]),((6,13),[0,1,2,11,3,4,13,6]),((7,9),[0,1,7,9,2,3,4,5]),((7,11),[0,1,7,11,2,3,4,5]),((8,9),[0,1,8,9,2,3,4,5]),((8,11),[0,1,8,11,2,3,4,5]),((9,11),[0,1,2,9,11,3,4,5]),((9,12),[0,1,2,9,12,3,4,5]),((11,12),[0,1,2,11,12,3,4,5]),((11,13),[0,1,2,3,11,13,4,5]),((12,13),[0,1,2,3,12,13,4,5])],[(5,9),(6,11),(6,12),(7,8),(7,12),(7,13),(8,12),(8,13),(9,13)],[⟨(5,9),(6,11),(.blocked [0,4,5,9,2,3,11,6])⟩,⟨(5,9),(6,12),(.blocked [0,4,5,9,2,3,12,6])⟩,⟨(5,9),(7,8),(.good ⟨11,12,2,[[],[],[],[],[],[2,1,0,4],[2,3,4,0],[3,2,1,8],[3,2,1,7],[2,1,0,5],[],[],[],[2,1,0,4],[]]⟩)⟩,⟨(5,9),(7,12),(.blocked [0,1,7,12,3,2,9,5])⟩,⟨(5,9),(7,13),(.blocked [0,4,13,7,1,2,9,5])⟩,⟨(5,9),(8,12),(.blocked [0,1,8,12,3,2,9,5])⟩,⟨(5,9),(8,13),(.blocked [0,4,13,8,1,2,9,5])⟩,⟨(5,9),(9,13),(.blocked [0,1,2,3,4,13,9,5])⟩,⟨(6,11),(6,12),(.blocked [0,1,2,11,6,12,3,4])⟩,⟨(6,11),(7,8),(.good ⟨11,11,2,[[],[],[],[],[],[2,1,0,4],[2,3,4,0],[3,2,1,8],[3,2,1,7],[6,0,1,2],[],[],[6,0,4,3],[2,1,0,4],[]]⟩)⟩,⟨(6,11),(7,12),(.blocked [0,1,7,12,3,2,11,6])⟩,⟨(6,11),(7,13),(.blocked [0,1,7,13,4,3,11,6])⟩,⟨(6,11),(8,12),(.blocked [0,1,8,12,3,2,11,6])⟩,⟨(6,11),(8,13),(.blocked [0,1,8,13,4,3,11,6])⟩,⟨(6,11),(9,13),(.blocked [0,4,13,9,2,3,11,6])⟩,⟨(6,12),(7,8),(.good ⟨11,9,2,[[],[],[],[],[],[2,1,0,4],[2,3,4,0],[3,2,1,8],[3,2,1,7],[],[],[],[2,1,0,6],[2,1,0,4],[]]⟩)⟩,⟨(6,12),(7,12),(.blocked [0,4,3,2,1,7,12,6])⟩,⟨(6,12),(7,13),(.blocked [0,1,7,13,4,3,12,6])⟩,⟨(6,12),(8,12),(.blocked [0,4,3,2,1,8,12,6])⟩,⟨(6,12),(8,13),(.blocked [0,1,8,13,4,3,12,6])⟩,⟨(6,12),(9,13),(.blocked [0,4,13,9,2,3,12,6])⟩,⟨(7,8),(7,12),(.blocked [0,1,8,7,12,3,4,5])⟩,⟨(7,8),(7,13),(.blocked [1,2,11,3,4,13,7,8])⟩,⟨(7,8),(8,12),(.blocked [0,1,7,8,12,3,4,5])⟩,⟨(7,8),(8,13),(.blocked [1,2,11,3,4,13,8,7])⟩,⟨(7,8),(9,13),(.good ⟨11,12,2,[[],[],[],[],[],[2,1,0,4],[2,3,4,0],[3,2,1,8],[3,2,1,7],[2,3,4,13],[],[],[],[2,1,0,4],[]]⟩)⟩,⟨(7,12),(7,13),(.blocked [0,1,2,3,12,7,13,4])⟩,⟨(7,12),(8,12),(.blocked [1,8,12,7])⟩,⟨(7,12),(8,13),(.good ⟨11,9,2,[[],[],[],[],[],[2,1,0,4],[2,3,4,0],[3,4,0,1],[2,3,4,13],[],[],[],[3,2,1,7],[2,1,0,4],[]]⟩)⟩,⟨(7,12),(9,13),(.blocked [1,2,9,13,4,3,12,7])⟩,⟨(7,13),(8,12),(.good ⟨11,9,2,[[],[],[],[],[],[2,1,0,4],[2,3,4,0],[2,3,4,13],[3,4,0,1],[],[],[],[3,2,1,8],[2,1,0,4],[]]⟩)⟩,⟨(7,13),(8,13),(.blocked [1,8,13,7])⟩,⟨(7,13),(9,13),(.blocked [0,1,7,13,9,2,3,4])⟩,⟨(8,12),(8,13),(.blocked [0,1,2,3,12,8,13,4])⟩,⟨(8,12),(9,13),(.blocked [1,2,9,13,4,3,12,8])⟩,⟨(8,13),(9,13),(.blocked [0,1,8,13,9,2,3,4])⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked20 : eval mark20 data20 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def mark9 : Fin 5 → Bool := ![true,false,false,true,false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def data9 : Catalog := ⟨[((5,7),[0,1,7,5]),((5,8),[0,1,8,5]),((5,13),[0,7,1,2,3,4,13,5]),((5,14),[0,1,2,3,13,4,14,5]),((7,8),[0,1,8,7]),((7,9),[0,1,7,9,2,3,13,4]),((7,10),[0,1,7,10,2,3,13,4]),((7,13),[0,7,13,4]),((7,14),[0,1,2,3,13,4,14,7]),((8,9),[0,1,8,9,2,3,13,4]),((8,10),[0,1,8,10,2,3,13,4]),((8,11),[0,7,1,8,11,3,13,4]),((9,11),[0,1,2,9,11,3,13,4]),((9,13),[0,7,1,2,9,13,3,4]),((10,11),[0,1,2,10,11,3,13,4]),((10,13),[0,7,1,2,10,13,3,4]),((11,13),[0,7,1,2,3,11,13,4]),((11,14),[0,7,1,2,3,11,14,4]),((13,14),[0,7,1,2,3,13,14,4])],[(5,9),(5,10),(5,11),(7,11),(8,13),(8,14),(9,10),(9,14),(10,14)],[⟨(5,9),(5,10),(.blocked [2,10,5,9])⟩,⟨(5,9),(5,11),(.blocked [0,1,2,9,5,11,3,4])⟩,⟨(5,9),(7,11),(.blocked [0,1,7,11,3,2,9,5])⟩,⟨(5,9),(8,13),(.blocked [0,1,8,13,3,2,9,5])⟩,⟨(5,9),(8,14),(.blocked [0,4,14,8,1,2,9,5])⟩,⟨(5,9),(9,10),(.blocked [0,4,13,3,2,10,9,5])⟩,⟨(5,9),(9,14),(.blocked [0,1,2,3,4,14,9,5])⟩,⟨(5,9),(10,14),(.good ⟨7,8,0,[[],[],[],[],[],[0,1,2,9],[],[],[],[0,4,3,2],[0,4,3,2],[0,1,2,3],[],[0,1,2,3],[0,1,2,10]]⟩)⟩,⟨(5,10),(5,11),(.blocked [0,1,2,10,5,11,3,4])⟩,⟨(5,10),(7,11),(.blocked [0,1,7,11,3,2,10,5])⟩,⟨(5,10),(8,13),(.blocked [0,1,8,13,3,2,10,5])⟩,⟨(5,10),(8,14),(.blocked [0,4,14,8,1,2,10,5])⟩,⟨(5,10),(9,10),(.blocked [0,4,13,3,2,9,10,5])⟩,⟨(5,10),(9,14),(.good ⟨7,8,0,[[],[],[],[],[],[0,1,2,10],[],[],[],[0,4,3,2],[0,4,3,2],[0,1,2,3],[],[0,1,2,3],[0,1,2,9]]⟩)⟩,⟨(5,10),(10,14),(.blocked [0,1,2,3,4,14,10,5])⟩,⟨(5,11),(7,11),(.blocked [0,7,11,5])⟩,⟨(5,11),(8,13),(.blocked [0,1,8,13,4,3,11,5])⟩,⟨(5,11),(8,14),(.blocked [0,1,8,14,4,3,11,5])⟩,⟨(5,11),(9,10),(.good ⟨7,8,0,[[],[],[],[],[],[0,4,3,11],[],[],[],[0,1,2,10],[0,1,2,9],[0,1,2,3],[],[0,1,2,3],[1,2,3,4]]⟩)⟩,⟨(5,11),(9,14),(.blocked [0,4,14,9,2,3,11,5])⟩,⟨(5,11),(10,14),(.blocked [0,4,14,10,2,3,11,5])⟩,⟨(7,11),(8,13),(.blocked [0,1,8,13,4,3,11,7])⟩,⟨(7,11),(8,14),(.blocked [0,1,8,14,4,3,11,7])⟩,⟨(7,11),(9,10),(.good ⟨7,7,0,[[],[],[],[],[],[11,3,4,0],[],[],[11,3,2,1],[0,1,2,10],[0,1,2,9],[0,1,2,3],[],[0,1,2,3],[1,2,3,4]]⟩)⟩,⟨(7,11),(9,14),(.blocked [0,7,11,3,2,9,14,4])⟩,⟨(7,11),(10,14),(.blocked [0,7,11,3,2,10,14,4])⟩,⟨(8,13),(8,14),(.blocked [0,1,2,3,13,8,14,4])⟩,⟨(8,13),(9,10),(.good ⟨7,5,0,[[],[],[],[],[],[],[],[],[0,4,3,13],[0,1,2,10],[0,1,2,9],[0,1,2,3],[],[0,1,2,3],[1,2,3,4]]⟩)⟩,⟨(8,13),(9,14),(.blocked [1,2,9,14,4,3,13,8])⟩,⟨(8,13),(10,14),(.blocked [1,2,10,14,4,3,13,8])⟩,⟨(8,14),(9,10),(.good ⟨7,5,0,[[],[],[],[],[],[],[],[],[1,0,4,14],[0,1,2,10],[0,1,2,9],[0,1,2,3],[],[0,1,2,3],[1,2,3,4]]⟩)⟩,⟨(8,14),(9,14),(.blocked [0,1,8,14,9,2,3,4])⟩,⟨(8,14),(10,14),(.blocked [0,1,8,14,10,2,3,4])⟩,⟨(9,10),(9,14),(.blocked [0,7,1,2,10,9,14,4])⟩,⟨(9,10),(10,14),(.blocked [0,7,1,2,9,10,14,4])⟩,⟨(9,14),(10,14),(.blocked [2,10,14,9])⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked9 : eval mark9 data9 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def mark18 : Fin 5 → Bool := ![false,true,false,false,true]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def data18 : Catalog := ⟨[((5,6),[0,1,9,2,3,4,5,6]),((5,7),[0,1,7,5]),((5,9),[0,1,9,5]),((5,11),[0,1,9,2,3,11,5,4]),((5,12),[0,1,9,2,3,12,5,4]),((5,13),[0,1,9,2,3,4,13,5]),((6,7),[0,1,7,6]),((6,9),[0,1,9,6]),((6,13),[0,1,9,2,3,4,13,6]),((7,9),[0,1,7,9,2,3,4,5]),((7,10),[0,1,7,10,2,3,4,5]),((9,10),[0,1,9,10,2,3,4,5]),((9,11),[0,1,2,9,11,3,4,5]),((9,12),[0,1,2,9,12,3,4,5]),((10,11),[0,1,2,10,11,3,4,5]),((10,12),[0,1,2,10,12,3,4,5]),((10,13),[0,1,9,2,10,13,4,5]),((11,13),[0,1,2,3,11,13,4,5]),((12,13),[0,1,2,3,12,13,4,5])],[(5,10),(6,10),(6,11),(6,12),(7,11),(7,12),(7,13),(9,13),(11,12)],[⟨(5,10),(6,10),(.blocked [0,1,2,3,4,5,10,6])⟩,⟨(5,10),(6,11),(.blocked [0,4,5,10,2,3,11,6])⟩,⟨(5,10),(6,12),(.blocked [0,4,5,10,2,3,12,6])⟩,⟨(5,10),(7,11),(.blocked [0,1,7,11,3,2,10,5])⟩,⟨(5,10),(7,12),(.blocked [0,1,7,12,3,2,10,5])⟩,⟨(5,10),(7,13),(.blocked [0,4,13,7,1,2,10,5])⟩,⟨(5,10),(9,13),(.blocked [0,4,13,9,1,2,10,5])⟩,⟨(5,10),(11,12),(.good ⟨9,7,1,[[],[],[],[],[],[1,2,3,4],[2,3,4,0],[],[],[],[1,0,4,5],[1,0,4,3],[1,0,4,3],[1,0,5,4],[]]⟩)⟩,⟨(6,10),(6,11),(.blocked [0,1,2,10,6,11,3,4])⟩,⟨(6,10),(6,12),(.blocked [0,1,2,10,6,12,3,4])⟩,⟨(6,10),(7,11),(.blocked [0,1,7,11,3,2,10,6])⟩,⟨(6,10),(7,12),(.blocked [0,1,7,12,3,2,10,6])⟩,⟨(6,10),(7,13),(.blocked [0,4,13,7,1,2,10,6])⟩,⟨(6,10),(9,13),(.blocked [0,4,13,9,1,2,10,6])⟩,⟨(6,10),(11,12),(.good ⟨9,7,1,[[],[],[],[],[],[1,2,3,4],[2,3,4,0],[],[],[],[2,1,0,6],[1,0,4,3],[1,0,4,3],[1,0,5,4],[]]⟩)⟩,⟨(6,11),(6,12),(.blocked [3,12,6,11])⟩,⟨(6,11),(7,11),(.blocked [0,4,3,2,1,7,11,6])⟩,⟨(6,11),(7,12),(.good ⟨9,10,1,[[],[],[],[],[],[1,2,3,4],[1,2,3,11],[1,2,3,12],[],[],[],[1,0,4,3],[1,0,4,3],[1,0,5,4],[]]⟩)⟩,⟨(6,11),(7,13),(.blocked [0,1,7,13,4,3,11,6])⟩,⟨(6,11),(9,13),(.blocked [0,1,9,13,4,3,11,6])⟩,⟨(6,11),(11,12),(.blocked [0,1,9,2,3,12,11,6])⟩,⟨(6,12),(7,11),(.good ⟨9,10,1,[[],[],[],[],[],[1,2,3,4],[1,2,3,12],[1,2,3,11],[],[],[],[1,0,4,3],[1,0,4,3],[1,0,5,4],[]]⟩)⟩,⟨(6,12),(7,12),(.blocked [0,4,3,2,1,7,12,6])⟩,⟨(6,12),(7,13),(.blocked [0,1,7,13,4,3,12,6])⟩,⟨(6,12),(9,13),(.blocked [0,1,9,13,4,3,12,6])⟩,⟨(6,12),(11,12),(.blocked [0,1,9,2,3,11,12,6])⟩,⟨(7,11),(7,12),(.blocked [3,12,7,11])⟩,⟨(7,11),(7,13),(.blocked [0,1,2,3,11,7,13,4])⟩,⟨(7,11),(9,13),(.blocked [1,2,9,13,4,3,11,7])⟩,⟨(7,11),(11,12),(.blocked [0,1,7,11,12,3,4,5])⟩,⟨(7,12),(7,13),(.blocked [0,1,2,3,12,7,13,4])⟩,⟨(7,12),(9,13),(.blocked [1,2,9,13,4,3,12,7])⟩,⟨(7,12),(11,12),(.blocked [0,1,7,12,11,3,4,5])⟩,⟨(7,13),(9,13),(.blocked [0,1,7,13,9,2,3,4])⟩,⟨(7,13),(11,12),(.good ⟨9,10,1,[[],[],[],[],[],[1,2,3,4],[2,3,4,0],[1,0,4,13],[],[],[],[1,0,4,3],[1,0,4,3],[1,0,5,4],[]]⟩)⟩,⟨(9,13),(11,12),(.good ⟨9,9,1,[[],[],[],[],[],[1,2,3,4],[2,3,4,0],[13,4,0,1],[],[],[13,4,3,2],[1,0,4,3],[1,0,4,3],[1,0,5,4],[]]⟩)⟩]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked18 : eval mark18 data18 = true := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem getCatalog (m : Fin 5 → Bool) (h : pentMarkCount m = 2 ∧ pentAdjacentMarks m = false) :
    ∃ k : Catalog, eval m k = true := by
  obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e : Bool, m = ![a,b,c,d,e] :=
    ⟨m 0,m 1,m 2,m 3,m 4,by funext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨data20,checked20⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨data18,checked18⟩
  · exact ⟨data10,checked10⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact ⟨data9,checked9⟩
  · exact (absurd h (by decide))
  · exact ⟨data5,checked5⟩
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
  · exact (absurd h (by decide))
end Pentagon64Finite.Separated
namespace Pentagon64Finite
open Finset SimpleGraph
open Separated

private theorem get_spot {V : Type*} {G : SimpleGraph V} {f : Fin 15 → V} {m : Fin 5 → Bool}
    (inj : Set.InjOn f {i | pentActive m i = true}) (base : ∀ i j, pentBase m i j = true → G.Adj (f i) (f j))
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (k : Catalog) (w : Separated.eval m k = true)
    {a b : Pair} (ha : a ∈ pentPairs m) (hb : b ∈ pentPairs m) (ab : a ≠ b)
    (ea : G.Adj (f a.1) (f a.2)) (eb : G.Adj (f b.1) (f b.2)) :
    ∃ p q s, ((p=a ∧ q=b) ∨ (p=b ∧ q=a)) ∧ spotOK m p q s = true := by
  simp only [Separated.eval,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,List.contains_iff_mem,
    List.any_eq_true,beq_iff_eq] at w
  have cand {z : Pair} (mem : z ∈ pentPairs m) (edge : G.Adj (f z.1) (f z.2)) : z ∈ k.candidates := by
    rcases w.1.2 z.1 z.2 with (absent|poss) | ⟨c,hc,eq⟩
    · exact (absent mem).elim
    · exact poss
    · exact (Separated.circuit_false inj base no4 no8 (eq ▸ edge) (eq ▸ edge) (w.1.1.1 c hc)).elim
  obtain ⟨c,hc,h⟩ := (w.2 a (cand ha ea) b (cand hb eb)).resolve_left ab
  have sides : G.Adj (f c.a.1) (f c.a.2) ∧ G.Adj (f c.b.1) (f c.b.2) := by
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨h1 ▸ ea,h2 ▸ eb⟩
    · exact ⟨h1 ▸ eb,h2 ▸ ea⟩
  have ans := w.1.1.2 _ hc
  cases eq : c.v with
  | blocked l =>
    rw [eq] at ans
    exact (Separated.circuit_false inj base no4 no8 sides.1 sides.2 ans).elim
  | good s =>
    rw [eq] at ans
    exact ⟨c.a,c.b,s,h,ans⟩

/-- Two separated marked edges and exactly two edges inside the ports force at
least two vertices without any port neighbours beyond the first two layers. -/
theorem separated_far_vertices {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (sq : ∀ a u b v, G.Adj a u → G.Adj u b → G.Adj b v → G.Adj v a → a = b ∨ u = v)
    (c : (cycleGraph 5).Copy G) (deg : ∀ x, G.degree x = 4)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G)
    (hm : pentMarkCount (pentMarks c) = 2 ∧ pentAdjacentMarks (pentMarks c) = false)
    (inside : (∑ x ∈ pentPorts c, (G.neighborFinset x ∩ pentPorts c).card) = 4)
    (cap : ∀ x ∉ pentRim c, x ∉ pentPorts c → (G.neighborFinset x ∩ pentPorts c).card ≤ 1) :
    2 ≤ (univ.filter (fun x => x ∉ pentRim c ∧ x ∉ pentPorts c ∧ ∀ t ∈ pentPorts c, ¬G.Adj x t)).card := by
  classical
  let m := pentMarks c
  obtain ⟨L⟩ := labels_of_pentagon sq c (fun i => deg _)
  obtain ⟨f,corner,inj,base,img⟩ := realize_pentagon_with_corners c L
  obtain ⟨C,w⟩ := getCatalog m hm
  have ports {v} (hv : v ∈ pentLivePorts m) : f v ∈ pentPorts c := img ▸ mem_image_of_mem f hv
  have idx {z} (hr : z ∉ pentRim c) (hp : z ∉ pentPorts c) (v : Fin 15) (act : pentActive m v = true) : f v ≠ z := by
    rcases classifyID v with ⟨i,rfl⟩|⟨i,s,rfl⟩
    · intro e; exact hr (by rw [←e,corner]; exact mem_image_of_mem c (mem_univ i))
    · intro e; exact hp (e ▸ ports ((liveSide ..).2 ⟨i,s,rfl,(activeSide ..).1 act⟩))
  let E := (pentPairs m).filter (fun e => G.Adj (f e.1) (f e.2))
  have mass := count_labeled_edges G (pentLivePorts m) f
    (inj.mono (fun _ h => (mem_filter.mp h).2.2))
  rw [img,inside] at mass
  change 4 = 2*E.card at mass
  obtain ⟨a,b,ab,setE⟩ := card_eq_two.mp (show E.card=2 by omega)
  have ha : a∈E := by simp [setE]
  have hb : b∈E := by simp [setE]
  obtain ⟨p,q,s,ord,ok⟩ := get_spot inj base no4 no8 C w (mem_filter.mp ha).1 (mem_filter.mp hb).1
    ab (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have setPQ : E={p,q} := by
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact setE
    · rw [Finset.pair_comm]; exact setE
  have ep : p ∈ E := by simp [setPQ]
  have eq : q ∈ E := by simp [setPQ]
  have network := Separated.net_sound base (mem_filter.mp ep).2 (mem_filter.mp eq).2
  simp only [spotOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    true_implies,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq] at ok
  have dp := ports ok.1.1.1.1
  have dr : f s.d ∉ pentRim c := (mem_sdiff.mp dp).2
  have dual : 2 ≤ (G.neighborFinset (f s.d) ∩ pentRim c).card := by
    have first := (base _ _ ok.1.1.2).symm
    have second := (base _ _ ok.1.2).symm
    rw [corner] at first second
    have nd : ∀ i : Fin 5, i ≠ i+1 := by decide
    exact one_lt_card_iff.mpr ⟨_,_,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr first,
      mem_image_of_mem c (mem_univ _)⟩,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr second,
      mem_image_of_mem c (mem_univ _)⟩,c.injective.ne (nd _)⟩
  have lower := two_near_far_vertices G (pentRim c) (pentPorts c) (f s.d) (f s.u) deg sq dp
    (ports ok.1.1.1.2) (by
      intro x xr xp r hr ar
      exact xp (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨r,hr,(G.mem_neighborFinset ..).mpr ar.symm⟩,xr⟩))
    (outer_rim_neighbor_card_le_two sq c dr) (double_port_capacity no4 c dr dual) cap (by
      intro x xr xp dx y yr yp xy v vp yv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (img ▸ vp)
      by_cases jd : j=s.d
      · exact Or.inl (congrArg f jd)
      right
      rcases ok.2 j with (absent|⟨je,avoids⟩)|path
      · exact (absent ⟨hj,jd⟩).elim
      · refine ⟨congrArg f je,?_⟩
        intro t ht dt
        obtain ⟨k,hk,rfl⟩ := mem_image.mp (img ▸ ht)
        have kd : k≠s.d := fun h => dt.ne (congrArg f h).symm
        have witness : ∃ e ∈ E, s.d=e.1 ∨ s.d=e.2 := by
          rcases lt_or_gt_of_ne kd with small|large
          · exact ⟨(k,s.d),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hk,ok.1.1.1.1⟩,small⟩,dt.symm⟩,Or.inr rfl⟩
          · exact ⟨(s.d,k),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ok.1.1.1.1,hk⟩,large⟩,dt⟩,Or.inl rfl⟩
        obtain ⟨e,he,h⟩ := witness
        simp only [setPQ,mem_insert,mem_singleton] at he
        simp only [Separated.avoids,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne] at avoids
        rcases he with he|he
        · rw [he] at h
          exact h.elim avoids.1.1.1 avoids.1.1.2
        · rw [he] at h
          exact h.elim avoids.1.2 avoids.2
      · exact (Far.extend3 inj network no4 no8 path (idx xr xp) (idx yr yp) dx xy yv).elim)
  apply lower.trans (card_le_card ?_)
  intro t ht
  obtain ⟨r,p,h,_⟩ := (mem_filter.mp ht).2
  exact mem_filter.mpr ⟨mem_univ _,r,p,h⟩

end Pentagon64Finite
namespace Pentagon64Finite.Weighted

open Finset

abbrev Clause := List Nat

def rejectsAt (rules : Nat → Option Clause) (i : Nat) (p : List Nat) : Bool :=
  (rules i).any fun q => q.all fun e => p.contains e

private theorem rejectsAt_sound {rules : Nat → Option Clause} {i : Nat} {p : List Nat}
    {S : Finset Nat} (free : ∀ i q, rules i = some q → ¬ ∀ e ∈ q, e ∈ S)
    (ok : rejectsAt rules i p = true) (present : ∀ e ∈ p, e ∈ S) : False := by
  cases eq : rules i with
  | none => simp [rejectsAt,eq] at ok
  | some q =>
    simp only [rejectsAt,eq,Option.any_some,List.all_eq_true,List.contains_iff_mem] at ok
    exact free i q eq fun e he => present e (ok e he)

structure Group where
  items : List Nat
  proofs : List Nat

def groupScore (g : Group) : Nat := if g.items.any (· < 256) then 2 else 1

def groupOK (rules : Nat → Option Clause) (p : List Nat) (g : Group) : Bool :=
  g.items.all fun a => g.items.all fun b =>
    a==b || let i := g.items.idxOf a
            let j := g.items.idxOf b
            let k := max i j
            (g.proofs[k*(k-1)/2+min i j]?).any fun r => rejectsAt rules r (a::b::p)

private theorem some_of_any {α : Type*} {o : Option α} {f : α → Bool} (h : o.any f = true) :
    ∃ a, f a = true := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a,h⟩

private theorem groupOK_sound {rules : Nat → Option Clause} {p : List Nat} {g : Group}
    {S : Finset Nat} (free : ∀ i q, rules i = some q → ¬ ∀ e ∈ q, e ∈ S)
    (hp : ∀ e ∈ p, e ∈ S) (ok : groupOK rules p g = true) :
    ∀ a ∈ g.items, ∀ b ∈ g.items, a ∈ S → b ∈ S → a = b := by
  intro a ha b hb as bs
  simp only [groupOK,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  rcases ok a ha b hb with e | reject
  · exact e
  · obtain ⟨i,r⟩ := some_of_any reject
    exact (rejectsAt_sound free r (by simpa [as,bs] using hp)).elim

def blocked (rules : Nat → Option Clause) (p : List Nat) (bs : List (Nat × Nat)) (e : Nat) : Bool :=
  bs.any fun w => w.1 == e && rejectsAt rules w.2 (e::p)

private theorem blocked_sound {rules : Nat → Option Clause} {p : List Nat} {bs : List (Nat × Nat)}
    {e : Nat} {S : Finset Nat} (free : ∀ i q, rules i = some q → ¬ ∀ e ∈ q, e ∈ S)
    (hp : ∀ e ∈ p, e ∈ S) (ok : blocked rules p bs e = true) : e ∉ S := by
  intro he
  obtain ⟨w,_,h⟩ := List.any_eq_true.mp ok
  exact rejectsAt_sound free (Bool.and_eq_true_iff.mp h).2 (by simpa [he] using hp)

inductive Plan where
  | leaf (groups : List Group) (bans : List (Nat × Nat))
  | split (e : Nat) (absent present : Plan)

def planOK (dom : List Nat) (rules : Nat → Option Clause) (lim : Nat) :
    Plan → List Nat → List Nat → Bool
  | .split e t u, p, n => planOK dom rules lim t p (e::n) && planOK dom rules lim u (e::p) n
  | .leaf groups bans, p, n =>
    decide ((groups.map groupScore).sum ≤ lim) &&
    (dom.all fun e => n.contains e || groups.any (fun g => g.items.contains e) ||
       blocked rules p bans e) && groups.all (groupOK rules p)

private theorem score_covered (S : Finset Nat) (groups : List Group)
    (cover : ∀ e ∈ S, ∃ g ∈ groups, e ∈ g.items)
    (single : ∀ g ∈ groups, ∀ a ∈ g.items, ∀ b ∈ g.items, a ∈ S → b ∈ S → a = b) :
    S.card + (S.filter (· < 256)).card ≤ (groups.map groupScore).sum := by
  induction groups generalizing S with
  | nil =>
    have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨g,hg,_⟩ := cover x hx
      exact List.not_mem_nil hg
    simp [empty]
  | cons g gs ih =>
    let T := S \ g.items.toFinset
    let U := S ∩ g.items.toFinset
    have rem := ih T (by
      intro x hx
      obtain ⟨hxS,hout⟩ := mem_sdiff.mp hx
      obtain ⟨q,hq,hxq⟩ := cover x hxS
      rcases List.mem_cons.mp hq with rfl | h
      · exact (hout (List.mem_toFinset.mpr hxq)).elim
      · exact ⟨q,h,hxq⟩) (by
      intro q hq a ha b hb hA hB
      exact single q (List.mem_cons_of_mem _ hq) a ha b hb (mem_sdiff.mp hA).1 (mem_sdiff.mp hB).1)
    have small : U.card ≤ 1 := card_le_one_iff.mpr (by
      intro x y hx hy
      exact single g List.mem_cons_self x (List.mem_toFinset.mp (mem_inter.mp hx).2)
        y (List.mem_toFinset.mp (mem_inter.mp hy).2) (mem_inter.mp hx).1 (mem_inter.mp hy).1)
    have eq : T ∪ U = S := by ext x; simp [T,U]; tauto
    have dj : Disjoint T U := disjoint_left.mpr (fun _ ht hu => (mem_sdiff.mp ht).2 (mem_inter.mp hu).2)
    have decomp : S.card = T.card + U.card := eq ▸ card_union_of_disjoint dj
    have filt : (S.filter (· < 256)).card =
        (T.filter (· < 256)).card + (U.filter (· < 256)).card := by
      rw [← eq,filter_union,card_union_of_disjoint (dj.mono (filter_subset ..) (filter_subset ..))]
    have paid : U.card + (U.filter (· < 256)).card ≤ groupScore g := by
      by_cases high : g.items.any (· < 256) = true
      · have := card_le_card (filter_subset (· < 256) U)
        simp [groupScore,high]
        omega
      · have empty : U.filter (· < 256) = ∅ := eq_empty_iff_forall_notMem.mpr (by
          intro e he
          exact high (List.any_eq_true.mpr ⟨e,List.mem_toFinset.mp (mem_inter.mp (mem_filter.mp he).1).2,
            decide_eq_true (mem_filter.mp he).2⟩))
        simpa [groupScore,high,empty] using small
    simp only [List.map_cons,List.sum_cons]
    omega

theorem planOK_sound (dom : List Nat) (rules : Nat → Option Clause) (lim : Nat) (t : Plan)
    (S : Finset Nat) (subset : ∀ e ∈ S, e ∈ dom)
    (free : ∀ i q, rules i = some q → ¬ ∀ e ∈ q, e ∈ S) (p n : List Nat)
    (hp : ∀ e ∈ p, e ∈ S) (hn : ∀ e ∈ n, e ∉ S)
    (ok : planOK dom rules lim t p n = true) :
    S.card + (S.filter (· < 256)).card ≤ lim := by
  induction t generalizing p n with
  | split e l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    by_cases he : e ∈ S
    · exact ir (e::p) n (by simpa [he] using hp) hn hr
    · exact il p (e::n) hp (by simpa [he] using hn) hl
  | leaf groups bans =>
    simp only [planOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true] at ok
    apply le_trans (score_covered S groups ?_ (fun g hg => groupOK_sound free hp (ok.2 g hg))) ok.1.1
    intro e he
    rcases ok.1.2 e (subset e he) with (bad | covered) | ban
    · exact (hn _ bad he).elim
    · exact covered
    · exact (blocked_sound free hp ban he).elim

end Pentagon64Finite.Weighted
namespace Pentagon64Finite.Weighted

open SimpleGraph Finset

abbrev Pair := Fin 15 × Fin 15
abbrev Vtx := Fin 15 ⊕ Pair

def pcode (e : Pair) := 16*e.1.val+e.2.val
def qcode (e : Pair) := 256+pcode e

private theorem pc_lt (e : Pair) : pcode e < 256 := by
  have := e.1.isLt
  have := e.2.isLt
  dsimp [pcode]
  omega

private theorem pc_inj : Function.Injective pcode := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change 16*a.val+b.val = 16*c.val+d.val at h
  have := b.isLt
  have := d.isLt
  apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

private theorem qc_inj : Function.Injective qcode :=
  fun _ _ h => pc_inj (Nat.add_left_cancel h)

def rim (i : Fin 15) : Vtx := .inl i
def tipNode (i j : Fin 15) : Vtx := .inr (i,j)

structure Rule where
  clause : Clause
  ring : List Vtx

def validVertex (m : Fin 5 → Bool) (q : Clause) : Vtx → Bool
  | .inl i => pentActive m i
  | .inr p => q.contains (qcode p)

def link (m : Fin 5 → Bool) (q : Clause) : Vtx → Vtx → Bool
  | .inl i,.inl j => pentBase m i j || q.contains (pcode (i,j)) || q.contains (pcode (j,i))
  | .inr p,.inl i | .inl i,.inr p => i == p.1 || i == p.2
  | .inr _,.inr _ => false

def scan (m : Fin 5 → Bool) (r : Rule) (n : Nat) [NeZero n] : Bool :=
  r.ring.length == n && decide r.ring.Nodup && r.ring.all (validVertex m r.clause) &&
    (List.finRange n).all fun i =>
      let a := (r.ring[i.val]?).getD (rim 0)
      let b := (r.ring[(i+1 : Fin n).val]?).getD (rim 0)
      link m r.clause a b

def ruleOK (m : Fin 5 → Bool) (r : Rule) := scan m r 4 || scan m r 8

private theorem scan_sound {V : Type*} {G : SimpleGraph V} (m : Fin 5 → Bool)
    (f : Vtx → V) (r : Rule) (n : Nat) [NeZero n]
    (next : ∀ i j : Fin n, (cycleGraph n).Adj i j → i+1=j ∨ j+1=i)
    (inj : Set.InjOn f {v | validVertex m r.clause v = true})
    (adj : ∀ a b, validVertex m r.clause a = true → validVertex m r.clause b = true →
      link m r.clause a b = true → G.Adj (f a) (f b)) (ok : scan m r n = true) :
    cycleGraph n ⊑ G := by
  simp only [scan,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,true_implies] at ok
  let ix (i : Fin n) : Fin r.ring.length := Fin.cast ok.1.1.1.symm i
  let idx (i : Fin n) := r.ring.get (ix i)
  have readIx (i : Fin n) : (r.ring[i.val]?).getD (rim 0) = idx i := by
    simp [idx,ix,List.getElem?_eq_getElem (l := r.ring) (i := i.val) (by have := i.isLt; omega)]
  have active (i : Fin n) := ok.1.2 (idx i) (r.ring.get_mem (ix i))
  have edges (i : Fin n) : G.Adj (f (idx i)) (f (idx (i+1))) := by
    have h := ok.2 i
    simp only [readIx] at h
    exact adj _ _ (active _) (active _) h
  refine ⟨⟨⟨f ∘ idx,?_⟩,?_⟩⟩
  · intro i j h
    change G.Adj (f (idx i)) (f (idx j))
    rcases next i j h with e | e
    · simpa only [← e] using edges i
    · simpa only [← e] using (edges j).symm
  · intro i j h
    have eq := inj (active i) (active j) h
    exact Fin.ext (congrArg (fun t : Fin r.ring.length => t.val) (ok.1.1.2.injective_get eq))

inductive Bank where
  | block (base : Nat) (rules : List Rule)
  | fork (pivot : Nat) (left right : Bank)

def lookup : Bank → Nat → Option Rule
  | .block base rows, i => rows[i-base]?
  | .fork pivot left right, i => if i < pivot then lookup left i else lookup right i

def bankOK (m : Fin 5 → Bool) : Bank → Bool
  | .block _ rows => rows.all (ruleOK m)
  | .fork _ l r => bankOK m l && bankOK m r

private theorem lookup_sound (m : Fin 5 → Bool) (b : Bank) (ok : bankOK m b = true)
    (i : Nat) (q : Rule) (found : lookup b i = some q) : ruleOK m q = true := by
  induction b with
  | block off rows =>
    obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp found
    exact eq ▸ List.all_eq_true.mp ok _ (List.getElem_mem h)
  | fork pivot l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : i < pivot
    · exact il hl (by simpa [lookup,h] using found)
    · exact ir hr (by simpa [lookup,h] using found)

def clauses (b : Bank) (i : Nat) : Option Clause := (lookup b i).map Rule.clause

structure Deck where
  domain : List Nat
  rules : Bank
  bans : List (Nat × Nat)
  plan : Plan

def limit (m : Fin 5 → Bool) := if pentMarkCount m = 0 then 12 else 8

def accepts (m : Fin 5 → Bool) (d : Deck) : Bool :=
  let qs := clauses d.rules
  (bankOK m d.rules) &&
  ((List.finRange 15).all fun i => (List.finRange 15).all fun j =>
    !decide ((i,j) ∈ pentPairs m) ||
      ((d.domain.contains (pcode (i,j)) || blocked qs [] d.bans (pcode (i,j))) &&
       (d.domain.contains (qcode (i,j)) || blocked qs [] d.bans (qcode (i,j))))) &&
  planOK d.domain qs (limit m) d.plan [] []

theorem weighted_sound {V : Type*} {G : SimpleGraph V} (m : Fin 5 → Bool) (d : Deck)
    (checked : accepts m d = true) (f : Fin 15 → V)
    (inj : Set.InjOn f {i | pentActive m i = true})
    (base : ∀ i j, pentBase m i j = true → G.Adj (f i) (f j))
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    (E D : Finset Pair) (eSub : E ⊆ pentPairs m) (dSub : D ⊆ pentPairs m)
    (direct : ∀ p ∈ E, G.Adj (f p.1) (f p.2)) (tip : Pair → V)
    (separate : Set.InjOn tip (D : Set Pair))
    (outside : ∀ p ∈ D, ∀ i, pentActive m i = true → f i ≠ tip p)
    (double : ∀ p ∈ D, G.Adj (tip p) (f p.1) ∧ G.Adj (tip p) (f p.2)) :
    2*E.card+D.card ≤ limit m := by
  classical
  let S := E.image pcode ∪ D.image qcode
  have disj : Disjoint (E.image pcode) (D.image qcode) := by
    apply Finset.disjoint_left.mpr
    rintro w hw hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hw
    obtain ⟨q,_,eq⟩ := mem_image.mp hq
    have := pc_lt p
    dsimp [qcode] at eq
    omega
  have pmem (p : Pair) : pcode p ∈ S ↔ p ∈ E := by
    change _ ∈ _ ∪ _ ↔ _
    rw [mem_union]
    constructor
    · rintro (hp | hp)
      · obtain ⟨q,hq,eq⟩ := mem_image.mp hp
        exact pc_inj eq ▸ hq
      · obtain ⟨q,_,eq⟩ := mem_image.mp hp
        have := pc_lt p
        dsimp [qcode] at eq
        omega
    · exact fun h => Or.inl (mem_image_of_mem _ h)
  have qmem (p : Pair) : qcode p ∈ S ↔ p ∈ D := by
    change _ ∈ _ ∪ _ ↔ _
    rw [mem_union]
    constructor
    · rintro (hp | hp)
      · obtain ⟨q,_,eq⟩ := mem_image.mp hp
        have := pc_lt q
        dsimp [qcode] at eq
        omega
      · obtain ⟨q,hq,eq⟩ := mem_image.mp hp
        exact qc_inj eq ▸ hq
    · exact fun h => Or.inr (mem_image_of_mem _ h)
  have count : S.card + (S.filter (· < 256)).card = 2*E.card + D.card := by
    have fil : S.filter (· < 256) = E.image pcode := by
      ext x
      constructor
      · intro hx
        obtain ⟨hx,hlt⟩ := mem_filter.mp hx
        rcases mem_union.mp hx with h | h
        · exact h
        · obtain ⟨q,_,rfl⟩ := mem_image.mp h
          dsimp [qcode] at hlt
          omega
      · intro h
        obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨(pmem p).mpr hp,pc_lt _⟩
    rw [fil,show S.card = _ from card_union_of_disjoint disj,
      card_image_of_injective _ pc_inj,card_image_of_injective _ qc_inj]
    omega
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,
    List.mem_finRange,true_implies] at checked
  have free : ∀ i q, clauses d.rules i = some q → ¬ ∀ e ∈ q, e ∈ S := by
    intro i q hq all
    cases hr : lookup d.rules i with
    | none => simp [clauses,hr] at hq
    | some r =>
      have eq : r.clause = q := by simpa [clauses,hr] using hq
      subst q
      let label : Vtx → V := Sum.elim f tip
      have dv {p : Pair} (hp : validVertex m r.clause (.inr p) = true) : p ∈ D :=
        (qmem p).mp (all _ (List.contains_iff_mem.mp hp))
      have safe : Set.InjOn label {v | validVertex m r.clause v = true} := by
        intro a ha b hb e
        cases a with
        | inl a =>
          cases b with
          | inl b => exact congrArg Sum.inl (inj ha hb e)
          | inr b => exact (outside b (dv hb) a ha e).elim
        | inr a =>
          cases b with
          | inl b => exact (outside a (dv ha) b hb e.symm).elim
          | inr b => exact congrArg Sum.inr (separate (dv ha) (dv hb) e)
      have links (a b : Vtx) (ha : validVertex m r.clause a = true)
          (hb : validVertex m r.clause b = true) (h : link m r.clause a b = true) :
          G.Adj (label a) (label b) := by
        cases a with
        | inl a =>
          cases b with
          | inl b =>
            simp only [link,Bool.or_eq_true,List.contains_iff_mem] at h
            rcases h with (h | h) | h
            · exact base _ _ h
            · exact direct _ ((pmem _).mp (all _ h))
            · exact (direct _ ((pmem _).mp (all _ h))).symm
          | inr b =>
            simp only [link,Bool.or_eq_true,beq_iff_eq] at h
            rcases h with rfl | rfl
            · exact (double _ (dv hb)).1.symm
            · exact (double _ (dv hb)).2.symm
        | inr a =>
          cases b with
          | inl b =>
            simp only [link,Bool.or_eq_true,beq_iff_eq] at h
            rcases h with rfl | rfl
            · exact (double _ (dv ha)).1
            · exact (double _ (dv ha)).2
          | inr b => exact False.elim (Bool.noConfusion h)
      rcases Bool.or_eq_true_iff.mp (lookup_sound m _ checked.1.1 i r hr) with h4 | h8
      · exact no4 (scan_sound m label _ 4 (by decide) safe links h4)
      · exact no8 (scan_sound m label _ 8 (by decide) safe links h8)
  have domain : ∀ e ∈ S, e ∈ d.domain := by
    have cov (p : Pair) (hp : p ∈ pentPairs m) := checked.1.2 p.1 p.2
    intro e he
    rcases mem_union.mp he with h | h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have hv := cov p (eSub hp)
      simp only [eSub hp,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,
        Bool.or_eq_true,List.contains_iff_mem] at hv
      exact hv.1.elim id fun bad => (blocked_sound free (by simp) bad he).elim
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have hv := cov p (dSub hp)
      simp only [dSub hp,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,
        Bool.or_eq_true,List.contains_iff_mem] at hv
      exact hv.2.elim id fun bad => (blocked_sound free (by simp) bad he).elim
  rw [← count]
  exact planOK_sound _ _ _ _ S domain free [] [] (by simp) (by simp) checked.2

end Pentagon64Finite.Weighted
namespace Pentagon64Finite.Weighted
namespace Deck0
private def marks : Fin 5 → Bool := ![false,false,false,false,false]
private def domain : List Nat := [86,89,90,91,92,105,106,107,108,120,123,124,125,126,139,140,141,142,154,157,158,173,174,188,222,345,346,347,348,361,362,363,364,379,380,381,382,395,396,397,398,413,414,429,430]
private def b5 : Bank := .block 0 [
⟨[87],[rim 0,rim 1,rim 7,rim 5]⟩,
⟨[88],[rim 0,rim 1,rim 8,rim 5]⟩,
⟨[93],[rim 0,rim 4,rim 13,rim 5]⟩,
⟨[94],[rim 0,rim 4,rim 14,rim 5]⟩,
⟨[103],[rim 0,rim 1,rim 7,rim 6]⟩,
⟨[104],[rim 0,rim 1,rim 8,rim 6]⟩,
⟨[109],[rim 0,rim 4,rim 13,rim 6]⟩,
⟨[110],[rim 0,rim 4,rim 14,rim 6]⟩,
⟨[121],[rim 1,rim 2,rim 9,rim 7]⟩,
⟨[122],[rim 1,rim 2,rim 10,rim 7]⟩,
⟨[137],[rim 1,rim 2,rim 9,rim 8]⟩,
⟨[138],[rim 1,rim 2,rim 10,rim 8]⟩,
⟨[155],[rim 2,rim 3,rim 11,rim 9]⟩,
⟨[156],[rim 2,rim 3,rim 12,rim 9]⟩,
⟨[171],[rim 2,rim 3,rim 11,rim 10]⟩,
⟨[172],[rim 2,rim 3,rim 12,rim 10]⟩,
⟨[189],[rim 3,rim 4,rim 13,rim 11]⟩,
⟨[190],[rim 3,rim 4,rim 14,rim 11]⟩,
⟨[205],[rim 3,rim 4,rim 13,rim 12]⟩,
⟨[206],[rim 3,rim 4,rim 14,rim 12]⟩,
⟨[342],[rim 0,rim 5,tipNode 5 6,rim 6]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb5 : bankOK marks b5 = true := by decide
private def b6 : Bank := .block 21 [
⟨[343],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,tipNode 5 7,rim 5]⟩,
⟨[344],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,tipNode 5 8,rim 5]⟩,
⟨[349],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 5 13,rim 5]⟩,
⟨[350],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,tipNode 5 14,rim 5]⟩,
⟨[359],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,tipNode 6 7,rim 6]⟩,
⟨[360],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,tipNode 6 8,rim 6]⟩,
⟨[365],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 6 13,rim 6]⟩,
⟨[366],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,tipNode 6 14,rim 6]⟩,
⟨[376],[rim 1,rim 7,tipNode 7 8,rim 8]⟩,
⟨[377],[rim 0,rim 1,rim 7,tipNode 7 9,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[378],[rim 0,rim 1,rim 7,tipNode 7 10,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[393],[rim 0,rim 1,rim 8,tipNode 8 9,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[394],[rim 0,rim 1,rim 8,tipNode 8 10,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[410],[rim 2,rim 9,tipNode 9 10,rim 10]⟩,
⟨[411],[rim 0,rim 1,rim 2,rim 9,tipNode 9 11,rim 11,rim 3,rim 4]⟩,
⟨[412],[rim 0,rim 1,rim 2,rim 9,tipNode 9 12,rim 12,rim 3,rim 4]⟩,
⟨[427],[rim 0,rim 1,rim 2,rim 10,tipNode 10 11,rim 11,rim 3,rim 4]⟩,
⟨[428],[rim 0,rim 1,rim 2,rim 10,tipNode 10 12,rim 12,rim 3,rim 4]⟩,
⟨[444],[rim 3,rim 11,tipNode 11 12,rim 12]⟩,
⟨[445],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 11 13,rim 13,rim 4]⟩,
⟨[446],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 11 14,rim 14,rim 4]⟩,
⟨[461],[rim 0,rim 1,rim 2,rim 3,rim 12,tipNode 12 13,rim 13,rim 4]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb6 : bankOK marks b6 = true := by decide
private def b4 : Bank := .fork 21 b5 b6
private theorem okb4 : bankOK marks b4 = true := Bool.and_eq_true_iff.mpr ⟨okb5,okb6⟩
private def b8 : Bank := .block 43 [
⟨[462],[rim 0,rim 1,rim 2,rim 3,rim 12,tipNode 12 14,rim 14,rim 4]⟩,
⟨[478],[rim 4,rim 13,tipNode 13 14,rim 14]⟩,
⟨[173,345],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 9,tipNode 5 9,rim 5]⟩,
⟨[346,361],[rim 0,rim 5,tipNode 5 10,rim 10,rim 2,rim 9,tipNode 6 9,rim 6]⟩,
⟨[347,364],[rim 0,rim 5,tipNode 5 11,rim 11,rim 3,rim 12,tipNode 6 12,rim 6]⟩,
⟨[348,363],[rim 0,rim 5,tipNode 5 12,rim 12,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[379,396],[rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 12,tipNode 8 12,rim 8]⟩,
⟨[380,395],[rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 11,tipNode 8 11,rim 8]⟩,
⟨[381,398],[rim 1,rim 7,tipNode 7 13,rim 13,rim 4,rim 14,tipNode 8 14,rim 8]⟩,
⟨[382,397],[rim 1,rim 7,tipNode 7 14,rim 14,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[413,430],[rim 2,rim 9,tipNode 9 13,rim 13,rim 4,rim 14,tipNode 10 14,rim 10]⟩,
⟨[414,429],[rim 2,rim 9,tipNode 9 14,rim 14,rim 4,rim 13,tipNode 10 13,rim 10]⟩,
⟨[158,346],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 10,tipNode 5 10,rim 5]⟩,
⟨[158,362],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 10,tipNode 6 10,rim 6]⟩,
⟨[158,381],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 13,tipNode 7 13,rim 7]⟩,
⟨[158,397],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[158,173,413],[rim 2,rim 3,rim 4,rim 14,rim 9,tipNode 9 13,rim 13,rim 10]⟩,
⟨[158,173,430],[rim 2,rim 3,rim 4,rim 13,rim 10,tipNode 10 14,rim 14,rim 9]⟩,
⟨[158,345,382],[rim 0,rim 1,rim 7,tipNode 7 14,rim 14,rim 9,tipNode 5 9,rim 5]⟩,
⟨[158,361,398],[rim 0,rim 1,rim 8,tipNode 8 14,rim 14,rim 9,tipNode 6 9,rim 6]⟩,
⟨[141,173],[rim 0,rim 1,rim 8,rim 13,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[141,379],[rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 4,rim 13,rim 8]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb8 : bankOK marks b8 = true := by decide
private def b9 : Bank := .block 65 [
⟨[141,380],[rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 4,rim 13,rim 8]⟩,
⟨[141,414],[rim 1,rim 2,rim 9,tipNode 9 14,rim 14,rim 4,rim 13,rim 8]⟩,
⟨[141,430],[rim 1,rim 2,rim 10,tipNode 10 14,rim 14,rim 4,rim 13,rim 8]⟩,
⟨[141,158,398],[rim 2,rim 3,rim 4,rim 13,rim 8,tipNode 8 14,rim 14,rim 9]⟩,
⟨[345,362],[rim 0,rim 5,tipNode 5 9,rim 9,rim 2,rim 10,tipNode 6 10,rim 6]⟩,
⟨[141,395,429],[rim 2,rim 3,rim 11,tipNode 8 11,rim 8,rim 13,tipNode 10 13,rim 10]⟩,
⟨[141,396,413],[rim 2,rim 3,rim 12,tipNode 8 12,rim 8,rim 13,tipNode 9 13,rim 9]⟩,
⟨[126,158],[rim 0,rim 1,rim 7,rim 14,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[126,395],[rim 1,rim 7,rim 14,rim 4,rim 3,rim 11,tipNode 8 11,rim 8]⟩,
⟨[126,396],[rim 1,rim 7,rim 14,rim 4,rim 3,rim 12,tipNode 8 12,rim 8]⟩,
⟨[126,413],[rim 1,rim 2,rim 9,tipNode 9 13,rim 13,rim 4,rim 14,rim 7]⟩,
⟨[126,429],[rim 1,rim 2,rim 10,tipNode 10 13,rim 13,rim 4,rim 14,rim 7]⟩,
⟨[126,141,381],[rim 0,rim 1,rim 8,rim 13,tipNode 7 13,rim 7,rim 14,rim 4]⟩,
⟨[126,141,398],[rim 0,rim 1,rim 7,rim 14,tipNode 8 14,rim 8,rim 13,rim 4]⟩,
⟨[126,173,381],[rim 2,rim 3,rim 4,rim 14,rim 7,tipNode 7 13,rim 13,rim 10]⟩,
⟨[173,398],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 14,tipNode 8 14,rim 8]⟩,
⟨[126,379,414],[rim 2,rim 3,rim 11,tipNode 7 11,rim 7,rim 14,tipNode 9 14,rim 9]⟩,
⟨[126,380,430],[rim 2,rim 3,rim 12,tipNode 7 12,rim 7,rim 14,tipNode 10 14,rim 10]⟩,
⟨[126,174],[rim 0,rim 1,rim 7,rim 14,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[158,174],[rim 2,rim 9,rim 14,rim 10]⟩,
⟨[173,174],[rim 4,rim 13,rim 10,rim 14]⟩,
⟨[174,345],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 9,tipNode 5 9,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb9 : bankOK marks b9 = true := by decide
private def b7 : Bank := .fork 65 b8 b9
private theorem okb7 : bankOK marks b7 = true := Bool.and_eq_true_iff.mpr ⟨okb8,okb9⟩
private def b3 : Bank := .fork 43 b4 b7
private theorem okb3 : bankOK marks b3 = true := Bool.and_eq_true_iff.mpr ⟨okb4,okb7⟩
private def b12 : Bank := .block 87 [
⟨[174,361],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 9,tipNode 6 9,rim 6]⟩,
⟨[174,381],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 13,tipNode 7 13,rim 7]⟩,
⟨[174,397],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[141,174,429],[rim 0,rim 1,rim 8,rim 13,tipNode 10 13,rim 10,rim 14,rim 4]⟩,
⟨[174,346,382],[rim 0,rim 1,rim 7,tipNode 7 14,rim 14,rim 10,tipNode 5 10,rim 5]⟩,
⟨[174,362,398],[rim 0,rim 1,rim 8,tipNode 8 14,rim 14,rim 10,tipNode 6 10,rim 6]⟩,
⟨[141,157],[rim 0,rim 1,rim 8,rim 13,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[157,158],[rim 4,rim 13,rim 9,rim 14]⟩,
⟨[157,173],[rim 2,rim 9,rim 13,rim 10]⟩,
⟨[157,346],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 10,tipNode 5 10,rim 5]⟩,
⟨[157,362],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 10,tipNode 6 10,rim 6]⟩,
⟨[157,382],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 14,tipNode 7 14,rim 7]⟩,
⟨[157,398],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 14,tipNode 8 14,rim 8]⟩,
⟨[126,157,414],[rim 0,rim 1,rim 7,rim 14,tipNode 9 14,rim 9,rim 13,rim 4]⟩,
⟨[157,174,414],[rim 2,rim 3,rim 4,rim 13,rim 9,tipNode 9 14,rim 14,rim 10]⟩,
⟨[157,174,429],[rim 2,rim 3,rim 4,rim 14,rim 10,tipNode 10 13,rim 13,rim 9]⟩,
⟨[157,345,397],[rim 0,rim 1,rim 8,tipNode 8 13,rim 13,rim 9,tipNode 5 9,rim 5]⟩,
⟨[157,361,381],[rim 0,rim 1,rim 7,tipNode 7 13,rim 13,rim 9,tipNode 6 9,rim 6]⟩,
⟨[222,381],[rim 1,rim 2,rim 3,rim 4,rim 14,rim 13,tipNode 7 13,rim 7]⟩,
⟨[222,382],[rim 1,rim 2,rim 3,rim 4,rim 13,rim 14,tipNode 7 14,rim 7]⟩,
⟨[222,397],[rim 1,rim 2,rim 3,rim 4,rim 14,rim 13,tipNode 8 13,rim 8]⟩,
⟨[222,398],[rim 1,rim 2,rim 3,rim 4,rim 13,rim 14,tipNode 8 14,rim 8]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb12 : bankOK marks b12 = true := by decide
private def b13 : Bank := .block 109 [
⟨[222,413],[rim 0,rim 1,rim 2,rim 9,tipNode 9 13,rim 13,rim 14,rim 4]⟩,
⟨[222,414],[rim 0,rim 1,rim 2,rim 9,tipNode 9 14,rim 14,rim 13,rim 4]⟩,
⟨[222,429],[rim 0,rim 1,rim 2,rim 10,tipNode 10 13,rim 13,rim 14,rim 4]⟩,
⟨[222,430],[rim 0,rim 1,rim 2,rim 10,tipNode 10 14,rim 14,rim 13,rim 4]⟩,
⟨[188,347],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 11,tipNode 5 11,rim 5]⟩,
⟨[188,348],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 12,tipNode 5 12,rim 5]⟩,
⟨[188,363],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 11,tipNode 6 11,rim 6]⟩,
⟨[188,364],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 12,tipNode 6 12,rim 6]⟩,
⟨[188,379],[rim 0,rim 1,rim 7,tipNode 7 11,rim 11,rim 12,rim 3,rim 4]⟩,
⟨[188,380],[rim 0,rim 1,rim 7,tipNode 7 12,rim 12,rim 11,rim 3,rim 4]⟩,
⟨[188,395],[rim 0,rim 1,rim 8,tipNode 8 11,rim 11,rim 12,rim 3,rim 4]⟩,
⟨[188,396],[rim 0,rim 1,rim 8,tipNode 8 12,rim 12,rim 11,rim 3,rim 4]⟩,
⟨[154,345],[rim 0,rim 4,rim 3,rim 2,rim 10,rim 9,tipNode 5 9,rim 5]⟩,
⟨[154,346],[rim 0,rim 4,rim 3,rim 2,rim 9,rim 10,tipNode 5 10,rim 5]⟩,
⟨[154,361],[rim 0,rim 4,rim 3,rim 2,rim 10,rim 9,tipNode 6 9,rim 6]⟩,
⟨[154,362],[rim 0,rim 4,rim 3,rim 2,rim 9,rim 10,tipNode 6 10,rim 6]⟩,
⟨[154,413],[rim 0,rim 1,rim 2,rim 10,rim 9,tipNode 9 13,rim 13,rim 4]⟩,
⟨[154,414],[rim 0,rim 1,rim 2,rim 10,rim 9,tipNode 9 14,rim 14,rim 4]⟩,
⟨[154,429],[rim 0,rim 1,rim 2,rim 9,rim 10,tipNode 10 13,rim 13,rim 4]⟩,
⟨[154,430],[rim 0,rim 1,rim 2,rim 9,rim 10,tipNode 10 14,rim 14,rim 4]⟩,
⟨[126,154,157],[rim 1,rim 2,rim 10,rim 9,rim 13,rim 4,rim 14,rim 7]⟩,
⟨[141,154,174],[rim 1,rim 2,rim 9,rim 10,rim 14,rim 4,rim 13,rim 8]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb13 : bankOK marks b13 = true := by decide
private def b11 : Bank := .fork 109 b12 b13
private theorem okb11 : bankOK marks b11 = true := Bool.and_eq_true_iff.mpr ⟨okb12,okb13⟩
private def b15 : Bank := .block 131 [
⟨[154,157,222],[rim 0,rim 1,rim 2,rim 10,rim 9,rim 13,rim 14,rim 4]⟩,
⟨[154,158,222],[rim 0,rim 1,rim 2,rim 10,rim 9,rim 14,rim 13,rim 4]⟩,
⟨[154,173,222],[rim 0,rim 1,rim 2,rim 9,rim 10,rim 13,rim 14,rim 4]⟩,
⟨[154,174,222],[rim 0,rim 1,rim 2,rim 9,rim 10,rim 14,rim 13,rim 4]⟩,
⟨[126,142],[rim 1,rim 7,rim 14,rim 8]⟩,
⟨[141,142],[rim 4,rim 13,rim 8,rim 14]⟩,
⟨[142,158],[rim 0,rim 1,rim 8,rim 14,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[142,174],[rim 0,rim 1,rim 8,rim 14,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[142,379],[rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 4,rim 14,rim 8]⟩,
⟨[142,380],[rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 4,rim 14,rim 8]⟩,
⟨[142,413],[rim 1,rim 2,rim 9,tipNode 9 13,rim 13,rim 4,rim 14,rim 8]⟩,
⟨[142,429],[rim 1,rim 2,rim 10,tipNode 10 13,rim 13,rim 4,rim 14,rim 8]⟩,
⟨[142,395,430],[rim 2,rim 3,rim 11,tipNode 8 11,rim 8,rim 14,tipNode 10 14,rim 10]⟩,
⟨[142,396,414],[rim 2,rim 3,rim 12,tipNode 8 12,rim 8,rim 14,tipNode 9 14,rim 9]⟩,
⟨[173,361],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 9,tipNode 6 9,rim 6]⟩,
⟨[173,382],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 14,tipNode 7 14,rim 7]⟩,
⟨[142,173,397],[rim 2,rim 3,rim 4,rim 14,rim 8,tipNode 8 13,rim 13,rim 10]⟩,
⟨[142,173,430],[rim 0,rim 1,rim 8,rim 14,tipNode 10 14,rim 10,rim 13,rim 4]⟩,
⟨[142,173,222,362],[rim 0,rim 1,rim 8,rim 14,rim 13,rim 10,tipNode 6 10,rim 6]⟩,
⟨[173,362,381],[rim 0,rim 1,rim 7,tipNode 7 13,rim 13,rim 10,tipNode 6 10,rim 6]⟩,
⟨[173,346,348],[rim 3,rim 4,rim 13,rim 10,tipNode 5 10,rim 5,tipNode 5 12,rim 12]⟩,
⟨[142,363,395],[rim 0,rim 4,rim 14,rim 8,tipNode 8 11,rim 11,tipNode 6 11,rim 6]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb15 : bankOK marks b15 = true := by decide
private def b16 : Bank := .block 153 [
⟨[142,157,397],[rim 2,rim 3,rim 4,rim 14,rim 8,tipNode 8 13,rim 13,rim 9]⟩,
⟨[142,157,414],[rim 0,rim 1,rim 8,rim 14,tipNode 9 14,rim 9,rim 13,rim 4]⟩,
⟨[142,157,222,361],[rim 0,rim 1,rim 8,rim 14,rim 13,rim 9,tipNode 6 9,rim 6]⟩,
⟨[142,396,430],[rim 2,rim 3,rim 12,tipNode 8 12,rim 8,rim 14,tipNode 10 14,rim 10]⟩,
⟨[157,345,348],[rim 3,rim 4,rim 13,rim 9,tipNode 5 9,rim 5,tipNode 5 12,rim 12]⟩,
⟨[142,154,157],[rim 1,rim 2,rim 10,rim 9,rim 13,rim 4,rim 14,rim 8]⟩,
⟨[142,154,173],[rim 1,rim 2,rim 9,rim 10,rim 13,rim 4,rim 14,rim 8]⟩,
⟨[142,364,396],[rim 0,rim 4,rim 14,rim 8,tipNode 8 12,rim 12,tipNode 6 12,rim 6]⟩,
⟨[142,347,395],[rim 0,rim 4,rim 14,rim 8,tipNode 8 11,rim 11,tipNode 5 11,rim 5]⟩,
⟨[125,126],[rim 4,rim 13,rim 7,rim 14]⟩,
⟨[125,141],[rim 1,rim 7,rim 13,rim 8]⟩,
⟨[125,157],[rim 0,rim 1,rim 7,rim 13,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[125,173],[rim 0,rim 1,rim 7,rim 13,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[125,395],[rim 1,rim 7,rim 13,rim 4,rim 3,rim 11,tipNode 8 11,rim 8]⟩,
⟨[125,396],[rim 1,rim 7,rim 13,rim 4,rim 3,rim 12,tipNode 8 12,rim 8]⟩,
⟨[125,414],[rim 1,rim 2,rim 9,tipNode 9 14,rim 14,rim 4,rim 13,rim 7]⟩,
⟨[125,430],[rim 1,rim 2,rim 10,tipNode 10 14,rim 14,rim 4,rim 13,rim 7]⟩,
⟨[125,379,429],[rim 2,rim 3,rim 11,tipNode 7 11,rim 7,rim 13,tipNode 10 13,rim 10]⟩,
⟨[125,380,413],[rim 2,rim 3,rim 12,tipNode 7 12,rim 7,rim 13,tipNode 9 13,rim 9]⟩,
⟨[125,364,380],[rim 0,rim 4,rim 13,rim 7,tipNode 7 12,rim 12,tipNode 6 12,rim 6]⟩,
⟨[125,347,379],[rim 0,rim 4,rim 13,rim 7,tipNode 7 11,rim 11,tipNode 5 11,rim 5]⟩,
⟨[125,142,382],[rim 0,rim 1,rim 8,rim 14,tipNode 7 14,rim 7,rim 13,rim 4]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb16 : bankOK marks b16 = true := by decide
private def b14 : Bank := .fork 153 b15 b16
private theorem okb14 : bankOK marks b14 = true := Bool.and_eq_true_iff.mpr ⟨okb15,okb16⟩
private def b10 : Bank := .fork 131 b11 b14
private theorem okb10 : bankOK marks b10 = true := Bool.and_eq_true_iff.mpr ⟨okb11,okb14⟩
private def b2 : Bank := .fork 87 b3 b10
private theorem okb2 : bankOK marks b2 = true := Bool.and_eq_true_iff.mpr ⟨okb3,okb10⟩
private def b20 : Bank := .block 175 [
⟨[125,142,397],[rim 0,rim 1,rim 7,rim 13,tipNode 8 13,rim 8,rim 14,rim 4]⟩,
⟨[125,154,174],[rim 1,rim 2,rim 9,rim 10,rim 14,rim 4,rim 13,rim 7]⟩,
⟨[125,174,382],[rim 2,rim 3,rim 4,rim 13,rim 7,tipNode 7 14,rim 14,rim 10]⟩,
⟨[125,174,429],[rim 0,rim 1,rim 7,rim 13,tipNode 10 13,rim 10,rim 14,rim 4]⟩,
⟨[125,174,222,362],[rim 0,rim 1,rim 7,rim 13,rim 14,rim 10,tipNode 6 10,rim 6]⟩,
⟨[174,346,348],[rim 3,rim 4,rim 14,rim 10,tipNode 5 10,rim 5,tipNode 5 12,rim 12]⟩,
⟨[125,363,379],[rim 0,rim 4,rim 13,rim 7,tipNode 7 11,rim 11,tipNode 6 11,rim 6]⟩,
⟨[125,154,158],[rim 1,rim 2,rim 10,rim 9,rim 14,rim 4,rim 13,rim 7]⟩,
⟨[125,158,382],[rim 2,rim 3,rim 4,rim 13,rim 7,tipNode 7 14,rim 14,rim 9]⟩,
⟨[125,158,413],[rim 0,rim 1,rim 7,rim 13,tipNode 9 13,rim 9,rim 14,rim 4]⟩,
⟨[125,158,222,361],[rim 0,rim 1,rim 7,rim 13,rim 14,rim 9,tipNode 6 9,rim 6]⟩,
⟨[125,380,429],[rim 2,rim 3,rim 12,tipNode 7 12,rim 7,rim 13,tipNode 10 13,rim 10]⟩,
⟨[158,345,348],[rim 3,rim 4,rim 14,rim 9,tipNode 5 9,rim 5,tipNode 5 12,rim 12]⟩,
⟨[120,379],[rim 0,rim 1,rim 8,rim 7,tipNode 7 11,rim 11,rim 3,rim 4]⟩,
⟨[120,380],[rim 0,rim 1,rim 8,rim 7,tipNode 7 12,rim 12,rim 3,rim 4]⟩,
⟨[120,381],[rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 7 13,rim 7,rim 8]⟩,
⟨[120,382],[rim 1,rim 2,rim 3,rim 4,rim 14,tipNode 7 14,rim 7,rim 8]⟩,
⟨[120,395],[rim 0,rim 1,rim 7,rim 8,tipNode 8 11,rim 11,rim 3,rim 4]⟩,
⟨[120,396],[rim 0,rim 1,rim 7,rim 8,tipNode 8 12,rim 12,rim 3,rim 4]⟩,
⟨[120,397],[rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 8 13,rim 8,rim 7]⟩,
⟨[120,398],[rim 1,rim 2,rim 3,rim 4,rim 14,tipNode 8 14,rim 8,rim 7]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb20 : bankOK marks b20 = true := by decide
private def b21 : Bank := .block 196 [
⟨[174,362,363],[rim 3,rim 4,rim 14,rim 10,tipNode 6 10,rim 6,tipNode 6 11,rim 11]⟩,
⟨[157,361,363],[rim 3,rim 4,rim 13,rim 9,tipNode 6 9,rim 6,tipNode 6 11,rim 11]⟩,
⟨[120,141,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 13,rim 8,rim 7]⟩,
⟨[120,141,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 13,rim 8,rim 7]⟩,
⟨[120,141,222],[rim 1,rim 2,rim 3,rim 4,rim 14,rim 13,rim 8,rim 7]⟩,
⟨[141,345,413],[rim 0,rim 1,rim 8,rim 13,tipNode 9 13,rim 9,tipNode 5 9,rim 5]⟩,
⟨[141,362,429],[rim 0,rim 1,rim 8,rim 13,tipNode 10 13,rim 10,tipNode 6 10,rim 6]⟩,
⟨[120,126,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 14,rim 7,rim 8]⟩,
⟨[120,126,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 14,rim 7,rim 8]⟩,
⟨[120,126,222],[rim 1,rim 2,rim 3,rim 4,rim 13,rim 14,rim 7,rim 8]⟩,
⟨[120,142,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 14,rim 8,rim 7]⟩,
⟨[120,142,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 14,rim 8,rim 7]⟩,
⟨[120,142,222],[rim 1,rim 2,rim 3,rim 4,rim 13,rim 14,rim 8,rim 7]⟩,
⟨[142,345,414],[rim 0,rim 1,rim 8,rim 14,tipNode 9 14,rim 9,tipNode 5 9,rim 5]⟩,
⟨[142,362,430],[rim 0,rim 1,rim 8,rim 14,tipNode 10 14,rim 10,tipNode 6 10,rim 6]⟩,
⟨[120,125,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 13,rim 7,rim 8]⟩,
⟨[120,125,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 13,rim 7,rim 8]⟩,
⟨[120,125,222],[rim 1,rim 2,rim 3,rim 4,rim 14,rim 13,rim 7,rim 8]⟩,
⟨[86,345],[rim 0,rim 4,rim 3,rim 2,rim 9,tipNode 5 9,rim 5,rim 6]⟩,
⟨[86,346],[rim 0,rim 4,rim 3,rim 2,rim 10,tipNode 5 10,rim 5,rim 6]⟩,
⟨[86,347],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 5 11,rim 5,rim 6]⟩,
⟨[86,348],[rim 0,rim 1,rim 2,rim 3,rim 12,tipNode 5 12,rim 5,rim 6]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb21 : bankOK marks b21 = true := by decide
private def b19 : Bank := .fork 196 b20 b21
private theorem okb19 : bankOK marks b19 = true := Bool.and_eq_true_iff.mpr ⟨okb20,okb21⟩
private def b23 : Bank := .block 218 [
⟨[86,361],[rim 0,rim 4,rim 3,rim 2,rim 9,tipNode 6 9,rim 6,rim 5]⟩,
⟨[86,362],[rim 0,rim 4,rim 3,rim 2,rim 10,tipNode 6 10,rim 6,rim 5]⟩,
⟨[86,363],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 6 11,rim 6,rim 5]⟩,
⟨[86,364],[rim 0,rim 1,rim 2,rim 3,rim 12,tipNode 6 12,rim 6,rim 5]⟩,
⟨[141,154,158],[rim 1,rim 2,rim 10,rim 9,rim 14,rim 4,rim 13,rim 8]⟩,
⟨[141,158,413],[rim 0,rim 1,rim 8,rim 13,tipNode 9 13,rim 9,rim 14,rim 4]⟩,
⟨[141,174,398],[rim 2,rim 3,rim 4,rim 13,rim 8,tipNode 8 14,rim 14,rim 10]⟩,
⟨[141,396,429],[rim 2,rim 3,rim 12,tipNode 8 12,rim 8,rim 13,tipNode 10 13,rim 10]⟩,
⟨[126,157,381],[rim 2,rim 3,rim 4,rim 14,rim 7,tipNode 7 13,rim 13,rim 9]⟩,
⟨[126,154,173],[rim 1,rim 2,rim 9,rim 10,rim 13,rim 4,rim 14,rim 7]⟩,
⟨[139,141],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 8,rim 13,rim 4]⟩,
⟨[139,142],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 8,rim 14,rim 4]⟩,
⟨[139,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[139,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[139,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[139,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[139,348],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 12,tipNode 5 12,rim 5]⟩,
⟨[139,364],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 12,tipNode 6 12,rim 6]⟩,
⟨[139,381],[rim 1,rim 7,tipNode 7 13,rim 13,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[139,382],[rim 1,rim 7,tipNode 7 14,rim 14,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[139,363,397],[rim 0,rim 4,rim 13,tipNode 8 13,rim 8,rim 11,tipNode 6 11,rim 6]⟩,
⟨[139,347,398],[rim 0,rim 4,rim 14,tipNode 8 14,rim 8,rim 11,tipNode 5 11,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb23 : bankOK marks b23 = true := by decide
private def b24 : Bank := .block 240 [
⟨[139,397,413],[rim 2,rim 3,rim 11,rim 8,tipNode 8 13,rim 13,tipNode 9 13,rim 9]⟩,
⟨[139,398,430],[rim 2,rim 3,rim 11,rim 8,tipNode 8 14,rim 14,tipNode 10 14,rim 10]⟩,
⟨[120,139,188],[rim 0,rim 1,rim 7,rim 8,rim 11,rim 12,rim 3,rim 4]⟩,
⟨[139,345,347],[rim 1,rim 2,rim 9,tipNode 5 9,rim 5,tipNode 5 11,rim 11,rim 8]⟩,
⟨[139,362,363],[rim 1,rim 2,rim 10,tipNode 6 10,rim 6,tipNode 6 11,rim 11,rim 8]⟩,
⟨[139,363,398],[rim 0,rim 4,rim 14,tipNode 8 14,rim 8,rim 11,tipNode 6 11,rim 6]⟩,
⟨[126,139,188],[rim 1,rim 7,rim 14,rim 4,rim 3,rim 12,rim 11,rim 8]⟩,
⟨[126,139,222],[rim 1,rim 7,rim 14,rim 13,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[126,139,379],[rim 0,rim 1,rim 8,rim 11,tipNode 7 11,rim 7,rim 14,rim 4]⟩,
⟨[126,139,398],[rim 1,rim 2,rim 3,rim 11,rim 8,tipNode 8 14,rim 14,rim 7]⟩,
⟨[120,126,139,414],[rim 2,rim 3,rim 11,rim 8,rim 7,rim 14,tipNode 9 14,rim 9]⟩,
⟨[126,380,414],[rim 2,rim 3,rim 12,tipNode 7 12,rim 7,rim 14,tipNode 9 14,rim 9]⟩,
⟨[126,346,430],[rim 0,rim 1,rim 7,rim 14,tipNode 10 14,rim 10,tipNode 5 10,rim 5]⟩,
⟨[139,347,397],[rim 0,rim 4,rim 13,tipNode 8 13,rim 8,rim 11,tipNode 5 11,rim 5]⟩,
⟨[139,361,363],[rim 1,rim 2,rim 9,tipNode 6 9,rim 6,tipNode 6 11,rim 11,rim 8]⟩,
⟨[125,139,188],[rim 1,rim 7,rim 13,rim 4,rim 3,rim 12,rim 11,rim 8]⟩,
⟨[125,139,222],[rim 1,rim 7,rim 13,rim 14,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[125,139,379],[rim 0,rim 1,rim 8,rim 11,tipNode 7 11,rim 7,rim 13,rim 4]⟩,
⟨[125,139,397],[rim 1,rim 2,rim 3,rim 11,rim 8,tipNode 8 13,rim 13,rim 7]⟩,
⟨[120,125,139,413],[rim 2,rim 3,rim 11,rim 8,rim 7,rim 13,tipNode 9 13,rim 9]⟩,
⟨[125,346,429],[rim 0,rim 1,rim 7,rim 13,tipNode 10 13,rim 10,tipNode 5 10,rim 5]⟩,
⟨[124,125],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 7,rim 13,rim 4]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb24 : bankOK marks b24 = true := by decide
private def b22 : Bank := .fork 240 b23 b24
private theorem okb22 : bankOK marks b22 = true := Bool.and_eq_true_iff.mpr ⟨okb23,okb24⟩
private def b18 : Bank := .fork 218 b19 b22
private theorem okb18 : bankOK marks b18 = true := Bool.and_eq_true_iff.mpr ⟨okb19,okb22⟩
private def b27 : Bank := .block 262 [
⟨[124,126],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 7,rim 14,rim 4]⟩,
⟨[124,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[124,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[124,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[124,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[124,347],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 11,tipNode 5 11,rim 5]⟩,
⟨[124,363],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[124,397],[rim 1,rim 7,rim 12,rim 3,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[124,398],[rim 1,rim 7,rim 12,rim 3,rim 4,rim 14,tipNode 8 14,rim 8]⟩,
⟨[124,364,381],[rim 0,rim 4,rim 13,tipNode 7 13,rim 7,rim 12,tipNode 6 12,rim 6]⟩,
⟨[124,348,382],[rim 0,rim 4,rim 14,tipNode 7 14,rim 7,rim 12,tipNode 5 12,rim 5]⟩,
⟨[124,139,379],[rim 1,rim 2,rim 3,rim 12,rim 7,tipNode 7 11,rim 11,rim 8]⟩,
⟨[124,139,396],[rim 1,rim 2,rim 3,rim 11,rim 8,tipNode 8 12,rim 12,rim 7]⟩,
⟨[124,381,413],[rim 2,rim 3,rim 12,rim 7,tipNode 7 13,rim 13,tipNode 9 13,rim 9]⟩,
⟨[124,382,430],[rim 2,rim 3,rim 12,rim 7,tipNode 7 14,rim 14,tipNode 10 14,rim 10]⟩,
⟨[120,124,188],[rim 0,rim 1,rim 8,rim 7,rim 12,rim 11,rim 3,rim 4]⟩,
⟨[124,142,188],[rim 1,rim 7,rim 12,rim 11,rim 3,rim 4,rim 14,rim 8]⟩,
⟨[124,142,222],[rim 1,rim 7,rim 12,rim 3,rim 4,rim 13,rim 14,rim 8]⟩,
⟨[124,142,382],[rim 1,rim 2,rim 3,rim 12,rim 7,tipNode 7 14,rim 14,rim 8]⟩,
⟨[124,142,396],[rim 0,rim 1,rim 7,rim 12,tipNode 8 12,rim 8,rim 14,rim 4]⟩,
⟨[124,346,348],[rim 1,rim 2,rim 10,tipNode 5 10,rim 5,tipNode 5 12,rim 12,rim 7]⟩,
⟨[120,124,142,364],[rim 0,rim 4,rim 14,rim 8,rim 7,rim 12,tipNode 6 12,rim 6]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb27 : bankOK marks b27 = true := by decide
private def b28 : Bank := .block 284 [
⟨[142,361,414],[rim 0,rim 1,rim 8,rim 14,tipNode 9 14,rim 9,tipNode 6 9,rim 6]⟩,
⟨[124,141,188],[rim 1,rim 7,rim 12,rim 11,rim 3,rim 4,rim 13,rim 8]⟩,
⟨[124,141,222],[rim 1,rim 7,rim 12,rim 3,rim 4,rim 14,rim 13,rim 8]⟩,
⟨[124,141,381],[rim 1,rim 2,rim 3,rim 12,rim 7,tipNode 7 13,rim 13,rim 8]⟩,
⟨[124,141,396],[rim 0,rim 1,rim 7,rim 12,tipNode 8 12,rim 8,rim 13,rim 4]⟩,
⟨[120,124,141,364],[rim 0,rim 4,rim 13,rim 8,rim 7,rim 12,tipNode 6 12,rim 6]⟩,
⟨[124,364,382],[rim 0,rim 4,rim 14,tipNode 7 14,rim 7,rim 12,tipNode 6 12,rim 6]⟩,
⟨[141,361,413],[rim 0,rim 1,rim 8,rim 13,tipNode 9 13,rim 9,tipNode 6 9,rim 6]⟩,
⟨[124,140],[rim 1,rim 7,rim 12,rim 8]⟩,
⟨[139,140],[rim 3,rim 11,rim 8,rim 12]⟩,
⟨[140,141],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 8,rim 13,rim 4]⟩,
⟨[140,142],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 8,rim 14,rim 4]⟩,
⟨[140,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[140,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[140,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[140,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[140,347],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 11,tipNode 5 11,rim 5]⟩,
⟨[140,363],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[140,381],[rim 1,rim 7,tipNode 7 13,rim 13,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[140,382],[rim 1,rim 7,tipNode 7 14,rim 14,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[140,364,397],[rim 0,rim 4,rim 13,tipNode 8 13,rim 8,rim 12,tipNode 6 12,rim 6]⟩,
⟨[140,348,398],[rim 0,rim 4,rim 14,tipNode 8 14,rim 8,rim 12,tipNode 5 12,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb28 : bankOK marks b28 = true := by decide
private def b26 : Bank := .fork 284 b27 b28
private theorem okb26 : bankOK marks b26 = true := Bool.and_eq_true_iff.mpr ⟨okb27,okb28⟩
private def b30 : Bank := .block 306 [
⟨[140,397,413],[rim 2,rim 3,rim 12,rim 8,tipNode 8 13,rim 13,tipNode 9 13,rim 9]⟩,
⟨[140,398,430],[rim 2,rim 3,rim 12,rim 8,tipNode 8 14,rim 14,tipNode 10 14,rim 10]⟩,
⟨[120,140,188],[rim 0,rim 1,rim 7,rim 8,rim 12,rim 11,rim 3,rim 4]⟩,
⟨[140,362,364],[rim 1,rim 2,rim 10,tipNode 6 10,rim 6,tipNode 6 12,rim 12,rim 8]⟩,
⟨[140,345,348],[rim 1,rim 2,rim 9,tipNode 5 9,rim 5,tipNode 5 12,rim 12,rim 8]⟩,
⟨[126,140,188],[rim 1,rim 7,rim 14,rim 4,rim 3,rim 11,rim 12,rim 8]⟩,
⟨[126,140,222],[rim 1,rim 7,rim 14,rim 13,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[126,140,380],[rim 0,rim 1,rim 8,rim 12,tipNode 7 12,rim 7,rim 14,rim 4]⟩,
⟨[126,140,398],[rim 1,rim 2,rim 3,rim 12,rim 8,tipNode 8 14,rim 14,rim 7]⟩,
⟨[140,361,364],[rim 1,rim 2,rim 9,tipNode 6 9,rim 6,tipNode 6 12,rim 12,rim 8]⟩,
⟨[120,126,140,414],[rim 2,rim 3,rim 12,rim 8,rim 7,rim 14,tipNode 9 14,rim 9]⟩,
⟨[140,348,397],[rim 0,rim 4,rim 13,tipNode 8 13,rim 8,rim 12,tipNode 5 12,rim 5]⟩,
⟨[125,140,188],[rim 1,rim 7,rim 13,rim 4,rim 3,rim 11,rim 12,rim 8]⟩,
⟨[125,140,222],[rim 1,rim 7,rim 13,rim 14,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[125,140,380],[rim 0,rim 1,rim 8,rim 12,tipNode 7 12,rim 7,rim 13,rim 4]⟩,
⟨[125,140,397],[rim 1,rim 2,rim 3,rim 12,rim 8,tipNode 8 13,rim 13,rim 7]⟩,
⟨[120,125,140,413],[rim 2,rim 3,rim 12,rim 8,rim 7,rim 13,tipNode 9 13,rim 9]⟩,
⟨[125,379,413],[rim 2,rim 3,rim 11,tipNode 7 11,rim 7,rim 13,tipNode 9 13,rim 9]⟩,
⟨[123,124],[rim 3,rim 11,rim 7,rim 12]⟩,
⟨[123,125],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 7,rim 13,rim 4]⟩,
⟨[123,126],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 7,rim 14,rim 4]⟩,
⟨[123,139],[rim 1,rim 7,rim 11,rim 8]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb30 : bankOK marks b30 = true := by decide
private def b31 : Bank := .block 328 [
⟨[123,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[123,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[123,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[123,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[123,348],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 12,tipNode 5 12,rim 5]⟩,
⟨[123,364],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 12,tipNode 6 12,rim 6]⟩,
⟨[123,397],[rim 1,rim 7,rim 11,rim 3,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[123,398],[rim 1,rim 7,rim 11,rim 3,rim 4,rim 14,tipNode 8 14,rim 8]⟩,
⟨[123,363,381],[rim 0,rim 4,rim 13,tipNode 7 13,rim 7,rim 11,tipNode 6 11,rim 6]⟩,
⟨[123,347,382],[rim 0,rim 4,rim 14,tipNode 7 14,rim 7,rim 11,tipNode 5 11,rim 5]⟩,
⟨[123,140,380],[rim 1,rim 2,rim 3,rim 11,rim 7,tipNode 7 12,rim 12,rim 8]⟩,
⟨[123,140,395],[rim 1,rim 2,rim 3,rim 12,rim 8,tipNode 8 11,rim 11,rim 7]⟩,
⟨[123,381,413],[rim 2,rim 3,rim 11,rim 7,tipNode 7 13,rim 13,tipNode 9 13,rim 9]⟩,
⟨[123,382,430],[rim 2,rim 3,rim 11,rim 7,tipNode 7 14,rim 14,tipNode 10 14,rim 10]⟩,
⟨[120,123,188],[rim 0,rim 1,rim 8,rim 7,rim 11,rim 12,rim 3,rim 4]⟩,
⟨[123,363,382],[rim 0,rim 4,rim 14,tipNode 7 14,rim 7,rim 11,tipNode 6 11,rim 6]⟩,
⟨[123,142,188],[rim 1,rim 7,rim 11,rim 12,rim 3,rim 4,rim 14,rim 8]⟩,
⟨[123,142,222],[rim 1,rim 7,rim 11,rim 3,rim 4,rim 13,rim 14,rim 8]⟩,
⟨[123,142,382],[rim 1,rim 2,rim 3,rim 11,rim 7,tipNode 7 14,rim 14,rim 8]⟩,
⟨[123,142,395],[rim 0,rim 1,rim 7,rim 11,tipNode 8 11,rim 8,rim 14,rim 4]⟩,
⟨[120,123,142,347],[rim 0,rim 4,rim 14,rim 8,rim 7,rim 11,tipNode 5 11,rim 5]⟩,
⟨[123,347,381],[rim 0,rim 4,rim 13,tipNode 7 13,rim 7,rim 11,tipNode 5 11,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb31 : bankOK marks b31 = true := by decide
private def b29 : Bank := .fork 328 b30 b31
private theorem okb29 : bankOK marks b29 = true := Bool.and_eq_true_iff.mpr ⟨okb30,okb31⟩
private def b25 : Bank := .fork 306 b26 b29
private theorem okb25 : bankOK marks b25 = true := Bool.and_eq_true_iff.mpr ⟨okb26,okb29⟩
private def b17 : Bank := .fork 262 b18 b25
private theorem okb17 : bankOK marks b17 = true := Bool.and_eq_true_iff.mpr ⟨okb18,okb25⟩
private def b1 : Bank := .fork 175 b2 b17
private theorem okb1 : bankOK marks b1 = true := Bool.and_eq_true_iff.mpr ⟨okb2,okb17⟩
private def b36 : Bank := .block 350 [
⟨[123,362,363],[rim 1,rim 2,rim 10,tipNode 6 10,rim 6,tipNode 6 11,rim 11,rim 7]⟩,
⟨[123,141,188],[rim 1,rim 7,rim 11,rim 12,rim 3,rim 4,rim 13,rim 8]⟩,
⟨[123,141,222],[rim 1,rim 7,rim 11,rim 3,rim 4,rim 14,rim 13,rim 8]⟩,
⟨[123,141,381],[rim 1,rim 2,rim 3,rim 11,rim 7,tipNode 7 13,rim 13,rim 8]⟩,
⟨[123,141,395],[rim 0,rim 1,rim 7,rim 11,tipNode 8 11,rim 8,rim 13,rim 4]⟩,
⟨[120,123,141,347],[rim 0,rim 4,rim 13,rim 8,rim 7,rim 11,tipNode 5 11,rim 5]⟩,
⟨[107,123],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 11,rim 6]⟩,
⟨[107,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[107,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[107,139],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 11,rim 6]⟩,
⟨[107,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[107,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[107,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[107,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[107,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[107,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[107,345],[rim 0,rim 5,tipNode 5 9,rim 9,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[107,346],[rim 0,rim 5,tipNode 5 10,rim 10,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[107,380],[rim 0,rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 11,rim 6]⟩,
⟨[107,396],[rim 0,rim 1,rim 8,tipNode 8 12,rim 12,rim 3,rim 11,rim 6]⟩,
⟨[107,361,395],[rim 1,rim 2,rim 9,tipNode 6 9,rim 6,rim 11,tipNode 8 11,rim 8]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb36 : bankOK marks b36 = true := by decide
private def b37 : Bank := .block 371 [
⟨[107,362,379],[rim 1,rim 2,rim 10,tipNode 6 10,rim 6,rim 11,tipNode 7 11,rim 7]⟩,
⟨[107,140,364],[rim 1,rim 2,rim 3,rim 11,rim 6,tipNode 6 12,rim 12,rim 8]⟩,
⟨[107,140,395],[rim 0,rim 4,rim 3,rim 12,rim 8,tipNode 8 11,rim 11,rim 6]⟩,
⟨[107,140,188,361],[rim 1,rim 2,rim 9,tipNode 6 9,rim 6,rim 11,rim 12,rim 8]⟩,
⟨[107,361,379],[rim 1,rim 2,rim 9,tipNode 6 9,rim 6,rim 11,tipNode 7 11,rim 7]⟩,
⟨[140,398,414],[rim 2,rim 3,rim 12,rim 8,tipNode 8 14,rim 14,tipNode 9 14,rim 9]⟩,
⟨[107,362,429],[rim 3,rim 4,rim 13,tipNode 10 13,rim 10,tipNode 6 10,rim 6,rim 11]⟩,
⟨[107,124,364],[rim 1,rim 2,rim 3,rim 11,rim 6,tipNode 6 12,rim 12,rim 7]⟩,
⟨[107,124,379],[rim 0,rim 4,rim 3,rim 12,rim 7,tipNode 7 11,rim 11,rim 6]⟩,
⟨[107,124,188,361],[rim 1,rim 2,rim 9,tipNode 6 9,rim 6,rim 11,rim 12,rim 7]⟩,
⟨[124,348,381],[rim 0,rim 4,rim 13,tipNode 7 13,rim 7,rim 12,tipNode 5 12,rim 5]⟩,
⟨[124,382,414],[rim 2,rim 3,rim 12,rim 7,tipNode 7 14,rim 14,tipNode 9 14,rim 9]⟩,
⟨[107,120,124],[rim 0,rim 1,rim 8,rim 7,rim 12,rim 3,rim 11,rim 6]⟩,
⟨[107,120,140],[rim 0,rim 1,rim 7,rim 8,rim 12,rim 3,rim 11,rim 6]⟩,
⟨[107,361,413],[rim 3,rim 4,rim 13,tipNode 9 13,rim 9,tipNode 6 9,rim 6,rim 11]⟩,
⟨[107,362,430],[rim 3,rim 4,rim 14,tipNode 10 14,rim 10,tipNode 6 10,rim 6,rim 11]⟩,
⟨[86,107,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 11,rim 6,rim 5]⟩,
⟨[86,107,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 11,rim 6,rim 5]⟩,
⟨[86,107,188],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 11,rim 6,rim 5]⟩,
⟨[107,379,381],[rim 0,rim 4,rim 13,tipNode 7 13,rim 7,tipNode 7 11,rim 11,rim 6]⟩,
⟨[107,395,398],[rim 0,rim 4,rim 14,tipNode 8 14,rim 8,tipNode 8 11,rim 11,rim 6]⟩,
⟨[92,124],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 12,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb37 : bankOK marks b37 = true := by decide
private def b35 : Bank := .fork 371 b36 b37
private theorem okb35 : bankOK marks b35 = true := Bool.and_eq_true_iff.mpr ⟨okb36,okb37⟩
private def b39 : Bank := .block 393 [
⟨[92,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 12,rim 5]⟩,
⟨[92,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 12,rim 5]⟩,
⟨[92,140],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 12,rim 5]⟩,
⟨[92,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 12,rim 5]⟩,
⟨[92,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 12,rim 5]⟩,
⟨[92,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 12,rim 5]⟩,
⟨[92,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 12,rim 5]⟩,
⟨[92,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 12,rim 5]⟩,
⟨[92,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 12,rim 5]⟩,
⟨[92,361],[rim 0,rim 5,rim 12,rim 3,rim 2,rim 9,tipNode 6 9,rim 6]⟩,
⟨[92,362],[rim 0,rim 5,rim 12,rim 3,rim 2,rim 10,tipNode 6 10,rim 6]⟩,
⟨[92,379],[rim 0,rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 12,rim 5]⟩,
⟨[92,395],[rim 0,rim 1,rim 8,tipNode 8 11,rim 11,rim 3,rim 12,rim 5]⟩,
⟨[92,345,396],[rim 1,rim 2,rim 9,tipNode 5 9,rim 5,rim 12,tipNode 8 12,rim 8]⟩,
⟨[92,346,380],[rim 1,rim 2,rim 10,tipNode 5 10,rim 5,rim 12,tipNode 7 12,rim 7]⟩,
⟨[92,345,413],[rim 3,rim 4,rim 13,tipNode 9 13,rim 9,tipNode 5 9,rim 5,rim 12]⟩,
⟨[92,346,430],[rim 3,rim 4,rim 14,tipNode 10 14,rim 10,tipNode 5 10,rim 5,rim 12]⟩,
⟨[92,107,347],[rim 0,rim 4,rim 3,rim 12,rim 5,tipNode 5 11,rim 11,rim 6]⟩,
⟨[92,107,364],[rim 0,rim 4,rim 3,rim 11,rim 6,tipNode 6 12,rim 12,rim 5]⟩,
⟨[86,92,188],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 12,rim 5,rim 6]⟩,
⟨[92,346,396],[rim 1,rim 2,rim 10,tipNode 5 10,rim 5,rim 12,tipNode 8 12,rim 8]⟩,
⟨[86,92,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 12,rim 5,rim 6]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb39 : bankOK marks b39 = true := by decide
private def b40 : Bank := .block 415 [
⟨[92,120,139],[rim 0,rim 1,rim 7,rim 8,rim 11,rim 3,rim 12,rim 5]⟩,
⟨[92,139,347],[rim 1,rim 2,rim 3,rim 12,rim 5,tipNode 5 11,rim 11,rim 8]⟩,
⟨[92,139,396],[rim 0,rim 4,rim 3,rim 11,rim 8,tipNode 8 12,rim 12,rim 5]⟩,
⟨[92,139,188,345],[rim 1,rim 2,rim 9,tipNode 5 9,rim 5,rim 12,rim 11,rim 8]⟩,
⟨[92,345,380],[rim 1,rim 2,rim 9,tipNode 5 9,rim 5,rim 12,tipNode 7 12,rim 7]⟩,
⟨[86,92,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 12,rim 5,rim 6]⟩,
⟨[92,120,123],[rim 0,rim 1,rim 8,rim 7,rim 11,rim 3,rim 12,rim 5]⟩,
⟨[92,123,347],[rim 1,rim 2,rim 3,rim 12,rim 5,tipNode 5 11,rim 11,rim 7]⟩,
⟨[92,123,380],[rim 0,rim 4,rim 3,rim 11,rim 7,tipNode 7 12,rim 12,rim 5]⟩,
⟨[92,123,188,345],[rim 1,rim 2,rim 9,tipNode 5 9,rim 5,rim 12,rim 11,rim 7]⟩,
⟨[105,107],[rim 0,rim 1,rim 2,rim 9,rim 6,rim 11,rim 3,rim 4]⟩,
⟨[105,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[105,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[105,125],[rim 0,rim 4,rim 13,rim 7,rim 1,rim 2,rim 9,rim 6]⟩,
⟨[105,126],[rim 0,rim 4,rim 14,rim 7,rim 1,rim 2,rim 9,rim 6]⟩,
⟨[105,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[105,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[105,141],[rim 0,rim 4,rim 13,rim 8,rim 1,rim 2,rim 9,rim 6]⟩,
⟨[105,142],[rim 0,rim 4,rim 14,rim 8,rim 1,rim 2,rim 9,rim 6]⟩,
⟨[105,157],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 9,rim 6]⟩,
⟨[105,158],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 9,rim 6]⟩,
⟨[105,347],[rim 0,rim 5,tipNode 5 11,rim 11,rim 3,rim 2,rim 9,rim 6]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb40 : bankOK marks b40 = true := by decide
private def b38 : Bank := .fork 415 b39 b40
private theorem okb38 : bankOK marks b38 = true := Bool.and_eq_true_iff.mpr ⟨okb39,okb40⟩
private def b34 : Bank := .fork 393 b35 b38
private theorem okb34 : bankOK marks b34 = true := Bool.and_eq_true_iff.mpr ⟨okb35,okb38⟩
private def b43 : Bank := .block 437 [
⟨[105,348],[rim 0,rim 5,tipNode 5 12,rim 12,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[105,429],[rim 0,rim 4,rim 13,tipNode 10 13,rim 10,rim 2,rim 9,rim 6]⟩,
⟨[105,430],[rim 0,rim 4,rim 14,tipNode 10 14,rim 10,rim 2,rim 9,rim 6]⟩,
⟨[105,364,413],[rim 3,rim 4,rim 13,tipNode 9 13,rim 9,rim 6,tipNode 6 12,rim 12]⟩,
⟨[105,363,414],[rim 3,rim 4,rim 14,tipNode 9 14,rim 9,rim 6,tipNode 6 11,rim 11]⟩,
⟨[105,364,380],[rim 1,rim 2,rim 9,rim 6,tipNode 6 12,rim 12,tipNode 7 12,rim 7]⟩,
⟨[105,363,395],[rim 1,rim 2,rim 9,rim 6,tipNode 6 11,rim 11,tipNode 8 11,rim 8]⟩,
⟨[105,174,222],[rim 0,rim 4,rim 13,rim 14,rim 10,rim 2,rim 9,rim 6]⟩,
⟨[105,174,362],[rim 2,rim 3,rim 4,rim 14,rim 10,tipNode 6 10,rim 6,rim 9]⟩,
⟨[105,174,414],[rim 0,rim 1,rim 2,rim 10,rim 14,tipNode 9 14,rim 9,rim 6]⟩,
⟨[105,154,174,364],[rim 3,rim 4,rim 14,rim 10,rim 9,rim 6,tipNode 6 12,rim 12]⟩,
⟨[105,363,379],[rim 1,rim 2,rim 9,rim 6,tipNode 6 11,rim 11,tipNode 7 11,rim 7]⟩,
⟨[174,396,398],[rim 2,rim 3,rim 12,tipNode 8 12,rim 8,tipNode 8 14,rim 14,rim 10]⟩,
⟨[105,173,222],[rim 0,rim 4,rim 14,rim 13,rim 10,rim 2,rim 9,rim 6]⟩,
⟨[105,173,362],[rim 2,rim 3,rim 4,rim 13,rim 10,tipNode 6 10,rim 6,rim 9]⟩,
⟨[105,173,413],[rim 0,rim 1,rim 2,rim 10,rim 13,tipNode 9 13,rim 9,rim 6]⟩,
⟨[105,154,173,364],[rim 3,rim 4,rim 13,rim 10,rim 9,rim 6,tipNode 6 12,rim 12]⟩,
⟨[105,364,414],[rim 3,rim 4,rim 14,tipNode 9 14,rim 9,rim 6,tipNode 6 12,rim 12]⟩,
⟨[173,346,381],[rim 0,rim 1,rim 7,tipNode 7 13,rim 13,rim 10,tipNode 5 10,rim 5]⟩,
⟨[173,396,397],[rim 2,rim 3,rim 12,tipNode 8 12,rim 8,tipNode 8 13,rim 13,rim 10]⟩,
⟨[86,105,154],[rim 0,rim 4,rim 3,rim 2,rim 10,rim 9,rim 6,rim 5]⟩,
⟨[86,105,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 9,rim 6,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb43 : bankOK marks b43 = true := by decide
private def b44 : Bank := .block 459 [
⟨[86,105,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 9,rim 6,rim 5]⟩,
⟨[105,381,413],[rim 0,rim 1,rim 7,tipNode 7 13,rim 13,tipNode 9 13,rim 9,rim 6]⟩,
⟨[105,398,414],[rim 0,rim 1,rim 8,tipNode 8 14,rim 14,tipNode 9 14,rim 9,rim 6]⟩,
⟨[92,105,154],[rim 0,rim 5,rim 12,rim 3,rim 2,rim 10,rim 9,rim 6]⟩,
⟨[92,105,188],[rim 0,rim 5,rim 12,rim 11,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[92,105,345],[rim 0,rim 4,rim 3,rim 12,rim 5,tipNode 5 9,rim 9,rim 6]⟩,
⟨[92,105,364],[rim 0,rim 1,rim 2,rim 9,rim 6,tipNode 6 12,rim 12,rim 5]⟩,
⟨[86,92,105,380],[rim 1,rim 2,rim 9,rim 6,rim 5,rim 12,tipNode 7 12,rim 7]⟩,
⟨[92,396,397],[rim 0,rim 4,rim 13,tipNode 8 13,rim 8,tipNode 8 12,rim 12,rim 5]⟩,
⟨[105,363,413],[rim 3,rim 4,rim 13,tipNode 9 13,rim 9,rim 6,tipNode 6 11,rim 11]⟩,
⟨[105,382,414],[rim 0,rim 1,rim 7,tipNode 7 14,rim 14,tipNode 9 14,rim 9,rim 6]⟩,
⟨[90,92],[rim 0,rim 1,rim 2,rim 10,rim 5,rim 12,rim 3,rim 4]⟩,
⟨[90,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[90,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[90,125],[rim 0,rim 4,rim 13,rim 7,rim 1,rim 2,rim 10,rim 5]⟩,
⟨[90,126],[rim 0,rim 4,rim 14,rim 7,rim 1,rim 2,rim 10,rim 5]⟩,
⟨[90,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[90,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[90,141],[rim 0,rim 4,rim 13,rim 8,rim 1,rim 2,rim 10,rim 5]⟩,
⟨[90,142],[rim 0,rim 4,rim 14,rim 8,rim 1,rim 2,rim 10,rim 5]⟩,
⟨[90,173],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 10,rim 5]⟩,
⟨[90,174],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 10,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb44 : bankOK marks b44 = true := by decide
private def b42 : Bank := .fork 459 b43 b44
private theorem okb42 : bankOK marks b42 = true := Bool.and_eq_true_iff.mpr ⟨okb43,okb44⟩
private def b46 : Bank := .block 481 [
⟨[90,363],[rim 0,rim 5,rim 10,rim 2,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[90,364],[rim 0,rim 5,rim 10,rim 2,rim 3,rim 12,tipNode 6 12,rim 6]⟩,
⟨[90,413],[rim 0,rim 4,rim 13,tipNode 9 13,rim 9,rim 2,rim 10,rim 5]⟩,
⟨[90,414],[rim 0,rim 4,rim 14,tipNode 9 14,rim 9,rim 2,rim 10,rim 5]⟩,
⟨[90,348,429],[rim 3,rim 4,rim 13,tipNode 10 13,rim 10,rim 5,tipNode 5 12,rim 12]⟩,
⟨[90,347,430],[rim 3,rim 4,rim 14,tipNode 10 14,rim 10,rim 5,tipNode 5 11,rim 11]⟩,
⟨[90,347,379],[rim 1,rim 2,rim 10,rim 5,tipNode 5 11,rim 11,tipNode 7 11,rim 7]⟩,
⟨[90,348,396],[rim 1,rim 2,rim 10,rim 5,tipNode 5 12,rim 12,tipNode 8 12,rim 8]⟩,
⟨[90,105,345],[rim 0,rim 1,rim 2,rim 10,rim 5,tipNode 5 9,rim 9,rim 6]⟩,
⟨[90,105,362],[rim 0,rim 1,rim 2,rim 9,rim 6,tipNode 6 10,rim 10,rim 5]⟩,
⟨[86,90,154],[rim 0,rim 4,rim 3,rim 2,rim 9,rim 10,rim 5,rim 6]⟩,
⟨[90,348,430],[rim 3,rim 4,rim 14,tipNode 10 14,rim 10,rim 5,tipNode 5 12,rim 12]⟩,
⟨[86,90,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 10,rim 5,rim 6]⟩,
⟨[90,158,222],[rim 0,rim 4,rim 13,rim 14,rim 9,rim 2,rim 10,rim 5]⟩,
⟨[90,158,345],[rim 2,rim 3,rim 4,rim 14,rim 9,tipNode 5 9,rim 5,rim 10]⟩,
⟨[90,158,430],[rim 0,rim 1,rim 2,rim 9,rim 14,tipNode 10 14,rim 10,rim 5]⟩,
⟨[90,154,158,348],[rim 3,rim 4,rim 14,rim 9,rim 10,rim 5,tipNode 5 12,rim 12]⟩,
⟨[158,361,382],[rim 0,rim 1,rim 7,tipNode 7 14,rim 14,rim 9,tipNode 6 9,rim 6]⟩,
⟨[158,396,398],[rim 2,rim 3,rim 12,tipNode 8 12,rim 8,tipNode 8 14,rim 14,rim 9]⟩,
⟨[86,90,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 10,rim 5,rim 6]⟩,
⟨[90,157,222],[rim 0,rim 4,rim 14,rim 13,rim 9,rim 2,rim 10,rim 5]⟩,
⟨[90,157,345],[rim 2,rim 3,rim 4,rim 13,rim 9,tipNode 5 9,rim 5,rim 10]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb46 : bankOK marks b46 = true := by decide
private def b47 : Bank := .block 503 [
⟨[90,157,429],[rim 0,rim 1,rim 2,rim 9,rim 13,tipNode 10 13,rim 10,rim 5]⟩,
⟨[90,154,157,348],[rim 3,rim 4,rim 13,rim 9,rim 10,rim 5,tipNode 5 12,rim 12]⟩,
⟨[157,396,397],[rim 2,rim 3,rim 12,tipNode 8 12,rim 8,tipNode 8 13,rim 13,rim 9]⟩,
⟨[90,107,154],[rim 0,rim 5,rim 10,rim 9,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[90,107,188],[rim 0,rim 5,rim 10,rim 2,rim 3,rim 12,rim 11,rim 6]⟩,
⟨[90,107,347],[rim 0,rim 1,rim 2,rim 10,rim 5,tipNode 5 11,rim 11,rim 6]⟩,
⟨[90,107,362],[rim 0,rim 4,rim 3,rim 11,rim 6,tipNode 6 10,rim 10,rim 5]⟩,
⟨[86,90,107,429],[rim 3,rim 4,rim 13,tipNode 10 13,rim 10,rim 5,rim 6,rim 11]⟩,
⟨[90,398,430],[rim 0,rim 1,rim 8,tipNode 8 14,rim 14,tipNode 10 14,rim 10,rim 5]⟩,
⟨[92,108],[rim 0,rim 5,rim 12,rim 6]⟩,
⟨[105,108],[rim 0,rim 1,rim 2,rim 9,rim 6,rim 12,rim 3,rim 4]⟩,
⟨[107,108],[rim 3,rim 11,rim 6,rim 12]⟩,
⟨[108,124],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 12,rim 6]⟩,
⟨[108,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[108,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[108,140],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 12,rim 6]⟩,
⟨[108,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[108,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[108,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[108,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[108,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[108,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 12,rim 6]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb47 : bankOK marks b47 = true := by decide
private def b45 : Bank := .fork 503 b46 b47
private theorem okb45 : bankOK marks b45 = true := Bool.and_eq_true_iff.mpr ⟨okb46,okb47⟩
private def b41 : Bank := .fork 481 b42 b45
private theorem okb41 : bankOK marks b41 = true := Bool.and_eq_true_iff.mpr ⟨okb42,okb45⟩
private def b33 : Bank := .fork 437 b34 b41
private theorem okb33 : bankOK marks b33 = true := Bool.and_eq_true_iff.mpr ⟨okb34,okb41⟩
private def b51 : Bank := .block 525 [
⟨[108,345],[rim 0,rim 5,tipNode 5 9,rim 9,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[108,346],[rim 0,rim 5,tipNode 5 10,rim 10,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[108,379],[rim 0,rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 12,rim 6]⟩,
⟨[108,395],[rim 0,rim 1,rim 8,tipNode 8 11,rim 11,rim 3,rim 12,rim 6]⟩,
⟨[108,361,396],[rim 1,rim 2,rim 9,tipNode 6 9,rim 6,rim 12,tipNode 8 12,rim 8]⟩,
⟨[108,362,380],[rim 1,rim 2,rim 10,tipNode 6 10,rim 6,rim 12,tipNode 7 12,rim 7]⟩,
⟨[108,139,363],[rim 1,rim 2,rim 3,rim 12,rim 6,tipNode 6 11,rim 11,rim 8]⟩,
⟨[108,139,396],[rim 0,rim 4,rim 3,rim 11,rim 8,tipNode 8 12,rim 12,rim 6]⟩,
⟨[108,139,188,361],[rim 1,rim 2,rim 9,tipNode 6 9,rim 6,rim 12,rim 11,rim 8]⟩,
⟨[108,361,380],[rim 1,rim 2,rim 9,tipNode 6 9,rim 6,rim 12,tipNode 7 12,rim 7]⟩,
⟨[139,398,414],[rim 2,rim 3,rim 11,rim 8,tipNode 8 14,rim 14,tipNode 9 14,rim 9]⟩,
⟨[108,362,429],[rim 3,rim 4,rim 13,tipNode 10 13,rim 10,tipNode 6 10,rim 6,rim 12]⟩,
⟨[108,123,363],[rim 1,rim 2,rim 3,rim 12,rim 6,tipNode 6 11,rim 11,rim 7]⟩,
⟨[108,123,380],[rim 0,rim 4,rim 3,rim 11,rim 7,tipNode 7 12,rim 12,rim 6]⟩,
⟨[108,123,188,361],[rim 1,rim 2,rim 9,tipNode 6 9,rim 6,rim 12,rim 11,rim 7]⟩,
⟨[123,382,414],[rim 2,rim 3,rim 11,rim 7,tipNode 7 14,rim 14,tipNode 9 14,rim 9]⟩,
⟨[108,120,123],[rim 0,rim 1,rim 8,rim 7,rim 11,rim 3,rim 12,rim 6]⟩,
⟨[108,120,139],[rim 0,rim 1,rim 7,rim 8,rim 11,rim 3,rim 12,rim 6]⟩,
⟨[108,361,413],[rim 3,rim 4,rim 13,tipNode 9 13,rim 9,tipNode 6 9,rim 6,rim 12]⟩,
⟨[108,362,430],[rim 3,rim 4,rim 14,tipNode 10 14,rim 10,tipNode 6 10,rim 6,rim 12]⟩,
⟨[86,108,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 12,rim 6,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb51 : bankOK marks b51 = true := by decide
private def b52 : Bank := .block 546 [
⟨[86,108,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 12,rim 6,rim 5]⟩,
⟨[86,108,188],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 12,rim 6,rim 5]⟩,
⟨[108,380,381],[rim 0,rim 4,rim 13,tipNode 7 13,rim 7,tipNode 7 12,rim 12,rim 6]⟩,
⟨[108,396,398],[rim 0,rim 4,rim 14,tipNode 8 14,rim 8,tipNode 8 12,rim 12,rim 6]⟩,
⟨[90,108,154],[rim 0,rim 5,rim 10,rim 9,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[90,108,188],[rim 0,rim 5,rim 10,rim 2,rim 3,rim 11,rim 12,rim 6]⟩,
⟨[90,108,348],[rim 0,rim 1,rim 2,rim 10,rim 5,tipNode 5 12,rim 12,rim 6]⟩,
⟨[90,108,362],[rim 0,rim 4,rim 3,rim 12,rim 6,tipNode 6 10,rim 10,rim 5]⟩,
⟨[86,90,108,429],[rim 3,rim 4,rim 13,tipNode 10 13,rim 10,rim 5,rim 6,rim 12]⟩,
⟨[90,347,429],[rim 3,rim 4,rim 13,tipNode 10 13,rim 10,rim 5,tipNode 5 11,rim 11]⟩,
⟨[90,91],[rim 0,rim 1,rim 2,rim 10,rim 5,rim 11,rim 3,rim 4]⟩,
⟨[91,92],[rim 3,rim 11,rim 5,rim 12]⟩,
⟨[91,107],[rim 0,rim 5,rim 11,rim 6]⟩,
⟨[91,123],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 11,rim 5]⟩,
⟨[91,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[91,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[91,139],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 11,rim 5]⟩,
⟨[91,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[91,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[91,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 11,rim 5]⟩,
⟨[91,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 11,rim 5]⟩,
⟨[91,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 11,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb52 : bankOK marks b52 = true := by decide
private def b50 : Bank := .fork 546 b51 b52
private theorem okb50 : bankOK marks b50 = true := Bool.and_eq_true_iff.mpr ⟨okb51,okb52⟩
private def b54 : Bank := .block 568 [
⟨[91,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 11,rim 5]⟩,
⟨[91,361],[rim 0,rim 5,rim 11,rim 3,rim 2,rim 9,tipNode 6 9,rim 6]⟩,
⟨[91,362],[rim 0,rim 5,rim 11,rim 3,rim 2,rim 10,tipNode 6 10,rim 6]⟩,
⟨[91,380],[rim 0,rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 11,rim 5]⟩,
⟨[91,396],[rim 0,rim 1,rim 8,tipNode 8 12,rim 12,rim 3,rim 11,rim 5]⟩,
⟨[91,345,395],[rim 1,rim 2,rim 9,tipNode 5 9,rim 5,rim 11,tipNode 8 11,rim 8]⟩,
⟨[91,346,379],[rim 1,rim 2,rim 10,tipNode 5 10,rim 5,rim 11,tipNode 7 11,rim 7]⟩,
⟨[91,345,413],[rim 3,rim 4,rim 13,tipNode 9 13,rim 9,tipNode 5 9,rim 5,rim 11]⟩,
⟨[91,346,430],[rim 3,rim 4,rim 14,tipNode 10 14,rim 10,tipNode 5 10,rim 5,rim 11]⟩,
⟨[91,108,348],[rim 0,rim 4,rim 3,rim 11,rim 5,tipNode 5 12,rim 12,rim 6]⟩,
⟨[91,108,363],[rim 0,rim 4,rim 3,rim 12,rim 6,tipNode 6 11,rim 11,rim 5]⟩,
⟨[86,91,188],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 11,rim 5,rim 6]⟩,
⟨[91,346,395],[rim 1,rim 2,rim 10,tipNode 5 10,rim 5,rim 11,tipNode 8 11,rim 8]⟩,
⟨[86,91,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 11,rim 5,rim 6]⟩,
⟨[91,120,140],[rim 0,rim 1,rim 7,rim 8,rim 12,rim 3,rim 11,rim 5]⟩,
⟨[91,140,348],[rim 1,rim 2,rim 3,rim 11,rim 5,tipNode 5 12,rim 12,rim 8]⟩,
⟨[91,140,395],[rim 0,rim 4,rim 3,rim 12,rim 8,tipNode 8 11,rim 11,rim 5]⟩,
⟨[91,140,188,397],[rim 0,rim 4,rim 13,tipNode 8 13,rim 8,rim 12,rim 11,rim 5]⟩,
⟨[91,345,379],[rim 1,rim 2,rim 9,tipNode 5 9,rim 5,rim 11,tipNode 7 11,rim 7]⟩,
⟨[91,346,429],[rim 3,rim 4,rim 13,tipNode 10 13,rim 10,tipNode 5 10,rim 5,rim 11]⟩,
⟨[86,91,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 11,rim 5,rim 6]⟩,
⟨[91,120,124],[rim 0,rim 1,rim 8,rim 7,rim 12,rim 3,rim 11,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb54 : bankOK marks b54 = true := by decide
private def b55 : Bank := .block 590 [
⟨[91,124,348],[rim 1,rim 2,rim 3,rim 11,rim 5,tipNode 5 12,rim 12,rim 7]⟩,
⟨[91,124,379],[rim 0,rim 4,rim 3,rim 12,rim 7,tipNode 7 11,rim 11,rim 5]⟩,
⟨[91,124,188,381],[rim 0,rim 4,rim 13,tipNode 7 13,rim 7,rim 12,rim 11,rim 5]⟩,
⟨[91,105,154],[rim 0,rim 5,rim 11,rim 3,rim 2,rim 10,rim 9,rim 6]⟩,
⟨[91,105,188],[rim 0,rim 5,rim 11,rim 12,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[91,105,345],[rim 0,rim 4,rim 3,rim 11,rim 5,tipNode 5 9,rim 9,rim 6]⟩,
⟨[91,105,363],[rim 0,rim 1,rim 2,rim 9,rim 6,tipNode 6 11,rim 11,rim 5]⟩,
⟨[86,91,105,413],[rim 3,rim 4,rim 13,tipNode 9 13,rim 9,rim 6,rim 5,rim 11]⟩,
⟨[91,379,381],[rim 0,rim 4,rim 13,tipNode 7 13,rim 7,tipNode 7 11,rim 11,rim 5]⟩,
⟨[90,106],[rim 0,rim 5,rim 10,rim 6]⟩,
⟨[105,106],[rim 2,rim 9,rim 6,rim 10]⟩,
⟨[106,107],[rim 0,rim 1,rim 2,rim 10,rim 6,rim 11,rim 3,rim 4]⟩,
⟨[106,108],[rim 0,rim 1,rim 2,rim 10,rim 6,rim 12,rim 3,rim 4]⟩,
⟨[106,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[106,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[106,125],[rim 0,rim 4,rim 13,rim 7,rim 1,rim 2,rim 10,rim 6]⟩,
⟨[106,126],[rim 0,rim 4,rim 14,rim 7,rim 1,rim 2,rim 10,rim 6]⟩,
⟨[106,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[106,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[106,141],[rim 0,rim 4,rim 13,rim 8,rim 1,rim 2,rim 10,rim 6]⟩,
⟨[106,142],[rim 0,rim 4,rim 14,rim 8,rim 1,rim 2,rim 10,rim 6]⟩,
⟨[106,173],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 10,rim 6]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb55 : bankOK marks b55 = true := by decide
private def b53 : Bank := .fork 590 b54 b55
private theorem okb53 : bankOK marks b53 = true := Bool.and_eq_true_iff.mpr ⟨okb54,okb55⟩
private def b49 : Bank := .fork 568 b50 b53
private theorem okb49 : bankOK marks b49 = true := Bool.and_eq_true_iff.mpr ⟨okb50,okb53⟩
private def b58 : Bank := .block 612 [
⟨[106,174],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 10,rim 6]⟩,
⟨[106,347],[rim 0,rim 5,tipNode 5 11,rim 11,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[106,348],[rim 0,rim 5,tipNode 5 12,rim 12,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[106,413],[rim 0,rim 4,rim 13,tipNode 9 13,rim 9,rim 2,rim 10,rim 6]⟩,
⟨[106,414],[rim 0,rim 4,rim 14,tipNode 9 14,rim 9,rim 2,rim 10,rim 6]⟩,
⟨[106,364,429],[rim 3,rim 4,rim 13,tipNode 10 13,rim 10,rim 6,tipNode 6 12,rim 12]⟩,
⟨[106,363,430],[rim 3,rim 4,rim 14,tipNode 10 14,rim 10,rim 6,tipNode 6 11,rim 11]⟩,
⟨[106,364,380],[rim 1,rim 2,rim 10,rim 6,tipNode 6 12,rim 12,tipNode 7 12,rim 7]⟩,
⟨[106,363,395],[rim 1,rim 2,rim 10,rim 6,tipNode 6 11,rim 11,tipNode 8 11,rim 8]⟩,
⟨[106,158,222],[rim 0,rim 4,rim 13,rim 14,rim 9,rim 2,rim 10,rim 6]⟩,
⟨[106,158,361],[rim 2,rim 3,rim 4,rim 14,rim 9,tipNode 6 9,rim 6,rim 10]⟩,
⟨[106,158,430],[rim 0,rim 1,rim 2,rim 9,rim 14,tipNode 10 14,rim 10,rim 6]⟩,
⟨[106,154,158,364],[rim 3,rim 4,rim 14,rim 9,rim 10,rim 6,tipNode 6 12,rim 12]⟩,
⟨[106,363,379],[rim 1,rim 2,rim 10,rim 6,tipNode 6 11,rim 11,tipNode 7 11,rim 7]⟩,
⟨[106,157,222],[rim 0,rim 4,rim 14,rim 13,rim 9,rim 2,rim 10,rim 6]⟩,
⟨[106,157,361],[rim 2,rim 3,rim 4,rim 13,rim 9,tipNode 6 9,rim 6,rim 10]⟩,
⟨[106,157,429],[rim 0,rim 1,rim 2,rim 9,rim 13,tipNode 10 13,rim 10,rim 6]⟩,
⟨[106,154,157,364],[rim 3,rim 4,rim 13,rim 9,rim 10,rim 6,tipNode 6 12,rim 12]⟩,
⟨[106,364,430],[rim 3,rim 4,rim 14,tipNode 10 14,rim 10,rim 6,tipNode 6 12,rim 12]⟩,
⟨[157,345,381],[rim 0,rim 1,rim 7,tipNode 7 13,rim 13,rim 9,tipNode 5 9,rim 5]⟩,
⟨[86,106,154],[rim 0,rim 4,rim 3,rim 2,rim 9,rim 10,rim 6,rim 5]⟩,
⟨[86,106,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 10,rim 6,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb58 : bankOK marks b58 = true := by decide
private def b59 : Bank := .block 634 [
⟨[86,106,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 10,rim 6,rim 5]⟩,
⟨[106,381,429],[rim 0,rim 1,rim 7,tipNode 7 13,rim 13,tipNode 10 13,rim 10,rim 6]⟩,
⟨[106,398,430],[rim 0,rim 1,rim 8,tipNode 8 14,rim 14,tipNode 10 14,rim 10,rim 6]⟩,
⟨[92,106,154],[rim 0,rim 5,rim 12,rim 3,rim 2,rim 9,rim 10,rim 6]⟩,
⟨[92,106,188],[rim 0,rim 5,rim 12,rim 11,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[92,106,346],[rim 0,rim 4,rim 3,rim 12,rim 5,tipNode 5 10,rim 10,rim 6]⟩,
⟨[92,106,364],[rim 0,rim 1,rim 2,rim 10,rim 6,tipNode 6 12,rim 12,rim 5]⟩,
⟨[86,92,106,380],[rim 1,rim 2,rim 10,rim 6,rim 5,rim 12,tipNode 7 12,rim 7]⟩,
⟨[106,363,429],[rim 3,rim 4,rim 13,tipNode 10 13,rim 10,rim 6,tipNode 6 11,rim 11]⟩,
⟨[106,382,430],[rim 0,rim 1,rim 7,tipNode 7 14,rim 14,tipNode 10 14,rim 10,rim 6]⟩,
⟨[91,106,154],[rim 0,rim 5,rim 11,rim 3,rim 2,rim 9,rim 10,rim 6]⟩,
⟨[91,106,188],[rim 0,rim 5,rim 11,rim 12,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[91,106,346],[rim 0,rim 4,rim 3,rim 11,rim 5,tipNode 5 10,rim 10,rim 6]⟩,
⟨[91,106,363],[rim 0,rim 1,rim 2,rim 10,rim 6,tipNode 6 11,rim 11,rim 5]⟩,
⟨[86,91,106,429],[rim 3,rim 4,rim 13,tipNode 10 13,rim 10,rim 6,rim 5,rim 11]⟩,
⟨[89,90],[rim 2,rim 9,rim 5,rim 10]⟩,
⟨[89,91],[rim 0,rim 1,rim 2,rim 9,rim 5,rim 11,rim 3,rim 4]⟩,
⟨[89,92],[rim 0,rim 1,rim 2,rim 9,rim 5,rim 12,rim 3,rim 4]⟩,
⟨[89,105],[rim 0,rim 5,rim 9,rim 6]⟩,
⟨[89,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[89,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[89,125],[rim 0,rim 4,rim 13,rim 7,rim 1,rim 2,rim 9,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb59 : bankOK marks b59 = true := by decide
private def b57 : Bank := .fork 634 b58 b59
private theorem okb57 : bankOK marks b57 = true := Bool.and_eq_true_iff.mpr ⟨okb58,okb59⟩
private def b61 : Bank := .block 656 [
⟨[89,126],[rim 0,rim 4,rim 14,rim 7,rim 1,rim 2,rim 9,rim 5]⟩,
⟨[89,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[89,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[89,141],[rim 0,rim 4,rim 13,rim 8,rim 1,rim 2,rim 9,rim 5]⟩,
⟨[89,142],[rim 0,rim 4,rim 14,rim 8,rim 1,rim 2,rim 9,rim 5]⟩,
⟨[89,157],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 9,rim 5]⟩,
⟨[89,158],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 9,rim 5]⟩,
⟨[89,363],[rim 0,rim 5,rim 9,rim 2,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[89,364],[rim 0,rim 5,rim 9,rim 2,rim 3,rim 12,tipNode 6 12,rim 6]⟩,
⟨[89,429],[rim 0,rim 4,rim 13,tipNode 10 13,rim 10,rim 2,rim 9,rim 5]⟩,
⟨[89,430],[rim 0,rim 4,rim 14,tipNode 10 14,rim 10,rim 2,rim 9,rim 5]⟩,
⟨[89,348,413],[rim 3,rim 4,rim 13,tipNode 9 13,rim 9,rim 5,tipNode 5 12,rim 12]⟩,
⟨[89,347,414],[rim 3,rim 4,rim 14,tipNode 9 14,rim 9,rim 5,tipNode 5 11,rim 11]⟩,
⟨[89,347,379],[rim 1,rim 2,rim 9,rim 5,tipNode 5 11,rim 11,tipNode 7 11,rim 7]⟩,
⟨[89,348,396],[rim 1,rim 2,rim 9,rim 5,tipNode 5 12,rim 12,tipNode 8 12,rim 8]⟩,
⟨[89,106,346],[rim 0,rim 1,rim 2,rim 9,rim 5,tipNode 5 10,rim 10,rim 6]⟩,
⟨[89,106,361],[rim 0,rim 1,rim 2,rim 10,rim 6,tipNode 6 9,rim 9,rim 5]⟩,
⟨[86,89,154],[rim 0,rim 4,rim 3,rim 2,rim 10,rim 9,rim 5,rim 6]⟩,
⟨[89,348,414],[rim 3,rim 4,rim 14,tipNode 9 14,rim 9,rim 5,tipNode 5 12,rim 12]⟩,
⟨[86,89,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 9,rim 5,rim 6]⟩,
⟨[89,174,222],[rim 0,rim 4,rim 13,rim 14,rim 10,rim 2,rim 9,rim 5]⟩,
⟨[89,174,346],[rim 2,rim 3,rim 4,rim 14,rim 10,tipNode 5 10,rim 5,rim 9]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb61 : bankOK marks b61 = true := by decide
private def b62 : Bank := .block 678 [
⟨[89,174,414],[rim 0,rim 1,rim 2,rim 10,rim 14,tipNode 9 14,rim 9,rim 5]⟩,
⟨[89,154,174,348],[rim 3,rim 4,rim 14,rim 10,rim 9,rim 5,tipNode 5 12,rim 12]⟩,
⟨[174,362,382],[rim 0,rim 1,rim 7,tipNode 7 14,rim 14,rim 10,tipNode 6 10,rim 6]⟩,
⟨[86,89,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 9,rim 5,rim 6]⟩,
⟨[89,173,222],[rim 0,rim 4,rim 14,rim 13,rim 10,rim 2,rim 9,rim 5]⟩,
⟨[89,173,346],[rim 2,rim 3,rim 4,rim 13,rim 10,tipNode 5 10,rim 5,rim 9]⟩,
⟨[89,173,413],[rim 0,rim 1,rim 2,rim 10,rim 13,tipNode 9 13,rim 9,rim 5]⟩,
⟨[89,154,173,348],[rim 3,rim 4,rim 13,rim 10,rim 9,rim 5,tipNode 5 12,rim 12]⟩,
⟨[89,108,154],[rim 0,rim 5,rim 9,rim 10,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[89,108,188],[rim 0,rim 5,rim 9,rim 2,rim 3,rim 11,rim 12,rim 6]⟩,
⟨[89,108,348],[rim 0,rim 1,rim 2,rim 9,rim 5,tipNode 5 12,rim 12,rim 6]⟩,
⟨[89,108,361],[rim 0,rim 4,rim 3,rim 12,rim 6,tipNode 6 9,rim 9,rim 5]⟩,
⟨[86,89,108,413],[rim 3,rim 4,rim 13,tipNode 9 13,rim 9,rim 5,rim 6,rim 12]⟩,
⟨[89,347,413],[rim 3,rim 4,rim 13,tipNode 9 13,rim 9,rim 5,tipNode 5 11,rim 11]⟩,
⟨[108,362,396],[rim 1,rim 2,rim 10,tipNode 6 10,rim 6,rim 12,tipNode 8 12,rim 8]⟩,
⟨[89,398,414],[rim 0,rim 1,rim 8,tipNode 8 14,rim 14,tipNode 9 14,rim 9,rim 5]⟩,
⟨[89,107,154],[rim 0,rim 5,rim 9,rim 10,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[89,107,188],[rim 0,rim 5,rim 9,rim 2,rim 3,rim 12,rim 11,rim 6]⟩,
⟨[89,107,347],[rim 0,rim 1,rim 2,rim 9,rim 5,tipNode 5 11,rim 11,rim 6]⟩,
⟨[89,107,361],[rim 0,rim 4,rim 3,rim 11,rim 6,tipNode 6 9,rim 9,rim 5]⟩,
⟨[86,89,107,413],[rim 3,rim 4,rim 13,tipNode 9 13,rim 9,rim 5,rim 6,rim 11]⟩,
⟨[107,362,395],[rim 1,rim 2,rim 10,tipNode 6 10,rim 6,rim 11,tipNode 8 11,rim 8]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb62 : bankOK marks b62 = true := by decide
private def b60 : Bank := .fork 678 b61 b62
private theorem okb60 : bankOK marks b60 = true := Bool.and_eq_true_iff.mpr ⟨okb61,okb62⟩
private def b56 : Bank := .fork 656 b57 b60
private theorem okb56 : bankOK marks b56 = true := Bool.and_eq_true_iff.mpr ⟨okb57,okb60⟩
private def b48 : Bank := .fork 612 b49 b56
private theorem okb48 : bankOK marks b48 = true := Bool.and_eq_true_iff.mpr ⟨okb49,okb56⟩
private def b32 : Bank := .fork 525 b33 b48
private theorem okb32 : bankOK marks b32 = true := Bool.and_eq_true_iff.mpr ⟨okb33,okb48⟩
private def b0 : Bank := .fork 350 b1 b32
private theorem okb0 : bankOK marks b0 = true := Bool.and_eq_true_iff.mpr ⟨okb1,okb32⟩
private def t18 : Plan := (.split 222 (.split 157 (.split 174 (.split 126 (.split 141 (.split 158 (.leaf [⟨[173,345],[45]⟩,⟨[346,361],[46]⟩,⟨[347,364],[47]⟩,⟨[348,363],[48]⟩,⟨[362],[]⟩,⟨[379,396],[49]⟩,⟨[380,395],[50]⟩,⟨[381,398],[51]⟩,⟨[397,382],[52]⟩,⟨[413,430],[53]⟩,⟨[414,429],[54]⟩] []) (.leaf [⟨[173,413,430],[59,60,53]⟩,⟨[414,429],[54]⟩,⟨[364,347],[47]⟩,⟨[379,396],[49]⟩,⟨[380,395],[50]⟩,⟨[348,363],[48]⟩,⟨[382,345],[61]⟩,⟨[398,361],[62]⟩,⟨[158],[]⟩] [(346,55),(362,56),(381,57),(397,58)])) (.leaf [⟨[158,381,398],[57,68,51]⟩,⟨[382,397],[52]⟩,⟨[364,347],[47]⟩,⟨[345,362],[69]⟩,⟨[348,363],[48]⟩,⟨[361,346],[46]⟩,⟨[395,429],[70]⟩,⟨[413,396],[71]⟩,⟨[141],[]⟩] [(173,63),(379,64),(380,65),(414,66),(430,67)])) (.leaf [⟨[141,173,381,398],[63,77,79,78,80,51]⟩,⟨[397,382],[52]⟩,⟨[364,347],[47]⟩,⟨[346,361],[46]⟩,⟨[348,363],[48]⟩,⟨[362,345],[69]⟩,⟨[379,414],[81]⟩,⟨[430,380],[82]⟩,⟨[126],[]⟩] [(158,72),(395,73),(396,74),(413,75),(429,76)])) (.leaf [⟨[141,414,429],[66,90,54]⟩,⟨[413,430],[53]⟩,⟨[364,347],[47]⟩,⟨[395,380],[50]⟩,⟨[396,379],[49]⟩,⟨[348,363],[48]⟩,⟨[382,346],[91]⟩,⟨[362,398],[92]⟩,⟨[174],[]⟩] [(126,83),(158,84),(173,85),(345,86),(361,87),(381,88),(397,89)])) (.leaf [⟨[126,414,429,174],[100,76,54,83,101,102]⟩,⟨[430,413],[53]⟩,⟨[364,347],[47]⟩,⟨[379,396],[49]⟩,⟨[380,395],[50]⟩,⟨[348,363],[48]⟩,⟨[397,345],[103]⟩,⟨[361,381],[104]⟩,⟨[157],[]⟩] [(141,93),(158,94),(173,95),(346,96),(362,97),(382,98),(398,99)])) (.leaf [⟨[126,158,174],[72,83,84]⟩,⟨[141,157,173],[93,63,95]⟩,⟨[364,347],[47]⟩,⟨[348,363],[48]⟩,⟨[379,396],[49]⟩,⟨[380,395],[50]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[222],[]⟩] [(381,105),(382,106),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt18 : planOK domain (clauses b0) (limit marks) t18 [] [188,154,142,125,120,86,139,124,140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t19 : Plan := (.split 222 (.leaf [⟨[126,158,174],[72,83,84]⟩,⟨[141,157,173],[93,63,95]⟩,⟨[413,430],[53]⟩,⟨[414,429],[54]⟩,⟨[381,398],[51]⟩,⟨[382,397],[52]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[188],[]⟩] [(347,113),(348,114),(363,115),(364,116),(379,117),(380,118),(395,119),(396,120)]) (.leaf [⟨[126,158,174],[72,83,84]⟩,⟨[141,157,173],[93,63,95]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[188],[]⟩,⟨[222],[]⟩] [(347,113),(348,114),(363,115),(364,116),(379,117),(380,118),(381,105),(382,106),(395,119),(396,120),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt19 : planOK domain (clauses b0) (limit marks) t19 [188] [154,142,125,120,86,139,124,140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t17 : Plan := .split 188 t18 t19
private theorem okt17 : planOK domain (clauses b0) (limit marks) t17 [] [154,142,125,120,86,139,124,140,123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt18,okt19⟩
private def t20 : Plan := (.split 188 (.split 222 (.leaf [⟨[126,157,158],[129,72,94]⟩,⟨[141,174,173],[130,63,85]⟩,⟨[364,347],[47]⟩,⟨[348,363],[48]⟩,⟨[379,396],[49]⟩,⟨[380,395],[50]⟩,⟨[381,398],[51]⟩,⟨[382,397],[52]⟩,⟨[154],[]⟩] [(345,121),(346,122),(361,123),(362,124),(413,125),(414,126),(429,127),(430,128)]) (.leaf [⟨[126,396],[74]⟩,⟨[141,379],[64]⟩,⟨[364,347],[47]⟩,⟨[348,363],[48]⟩,⟨[380,395],[50]⟩,⟨[154],[]⟩,⟨[222],[]⟩] [(157,131),(158,132),(173,133),(174,134),(345,121),(346,122),(361,123),(362,124),(381,105),(382,106),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)])) (.leaf [⟨[126,157,158],[129,72,94]⟩,⟨[141,174,173],[130,63,85]⟩,⟨[222,381,398],[105,108,51]⟩,⟨[382,397],[52]⟩,⟨[154],[]⟩,⟨[188],[]⟩] [(345,121),(346,122),(347,113),(348,114),(361,123),(362,124),(363,115),(364,116),(379,117),(380,118),(395,119),(396,120),(413,125),(414,126),(429,127),(430,128)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt20 : planOK domain (clauses b0) (limit marks) t20 [154] [142,125,120,86,139,124,140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t16 : Plan := .split 154 t17 t20
private theorem okt16 : planOK domain (clauses b0) (limit marks) t16 [] [142,125,120,86,139,124,140,123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt17,okt20⟩
private def t21 : Plan := (.split 154 (.split 157 (.split 173 (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[222,381,398],[105,108,51]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[382,397],[52]⟩,⟨[430,395],[143]⟩,⟨[348,363],[48]⟩,⟨[396,414],[144]⟩,⟨[142],[]⟩] [(126,135),(141,136),(158,137),(174,138),(379,139),(380,140),(413,141),(429,142)]) (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[222,381,362],[105,149,150]⟩,⟨[414,396],[144]⟩,⟨[348,346],[151]⟩,⟨[363,395],[152]⟩,⟨[142],[]⟩,⟨[173],[]⟩] [(126,135),(141,63),(158,137),(174,85),(345,45),(361,145),(379,139),(380,140),(382,146),(397,147),(398,80),(413,141),(429,142),(430,148)])) (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[222,381,361],[105,155,104]⟩,⟨[430,396],[156]⟩,⟨[348,345],[157]⟩,⟨[363,395],[152]⟩,⟨[142],[]⟩,⟨[157],[]⟩] [(126,135),(141,93),(158,94),(173,95),(174,138),(346,96),(362,97),(379,139),(380,140),(382,98),(397,153),(398,99),(413,141),(414,154),(429,142)])) (.leaf [⟨[222,381,398],[105,108,51]⟩,⟨[188,364,396],[116,120,160]⟩,⟨[382,397],[52]⟩,⟨[395,347],[161]⟩,⟨[348,363],[48]⟩,⟨[142],[]⟩,⟨[154],[]⟩] [(126,135),(141,136),(157,158),(158,137),(173,159),(174,138),(345,121),(346,122),(361,123),(362,124),(379,139),(380,140),(413,125),(414,126),(429,127),(430,128)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt21 : planOK domain (clauses b0) (limit marks) t21 [142] [125,120,86,139,124,140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t15 : Plan := .split 142 t16 t21
private theorem okt15 : planOK domain (clauses b0) (limit marks) t15 [] [125,120,86,139,124,140,123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt16,okt21⟩
private def t22 : Plan := (.split 158 (.split 174 (.split 142 (.split 154 (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[222,381,398],[105,108,51]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[382,397],[52]⟩,⟨[429,379],[170]⟩,⟨[348,363],[48]⟩,⟨[380,413],[171]⟩,⟨[125],[]⟩] [(126,162),(141,163),(157,164),(173,165),(395,166),(396,167),(414,168),(430,169)]) (.leaf [⟨[222,381,398],[105,108,51]⟩,⟨[188,364,380],[116,118,172]⟩,⟨[382,397],[52]⟩,⟨[379,347],[173]⟩,⟨[348,363],[48]⟩,⟨[125],[]⟩,⟨[154],[]⟩] [(126,162),(141,163),(157,164),(173,165),(345,121),(346,122),(361,123),(362,124),(395,166),(396,167),(413,125),(414,126),(429,127),(430,128)])) (.leaf [⟨[222,381,398],[105,108,51]⟩,⟨[154,345,362],[121,124,69]⟩,⟨[188,364,347],[116,113,47]⟩,⟨[348,363],[48]⟩,⟨[346,361],[46]⟩,⟨[125],[]⟩,⟨[142],[]⟩] [(126,135),(141,136),(157,164),(173,165),(379,139),(380,140),(382,174),(395,166),(396,167),(397,175),(413,141),(414,168),(429,142),(430,169)])) (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[222,398,362],[108,179,92]⟩,⟨[413,380],[171]⟩,⟨[348,346],[180]⟩,⟨[363,379],[181]⟩,⟨[125],[]⟩,⟨[174],[]⟩] [(126,83),(141,163),(142,138),(154,176),(157,164),(173,85),(345,86),(361,87),(381,88),(382,177),(395,166),(396,167),(397,89),(414,168),(429,178),(430,169)])) (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[222,398,361],[108,185,62]⟩,⟨[429,380],[186]⟩,⟨[348,345],[187]⟩,⟨[363,379],[181]⟩,⟨[125],[]⟩,⟨[158],[]⟩] [(126,72),(141,163),(142,137),(154,182),(157,94),(173,165),(174,84),(346,55),(362,56),(381,57),(382,183),(395,166),(396,167),(397,58),(413,184),(414,168),(430,169)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt22 : planOK domain (clauses b0) (limit marks) t22 [125] [120,86,139,124,140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t14 : Plan := .split 125 t15 t22
private theorem okt14 : planOK domain (clauses b0) (limit marks) t14 [] [120,86,139,124,140,123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt15,okt22⟩
private def t24 : Plan := (.split 142 (.split 154 (.split 126 (.split 141 (.split 157 (.split 174 (.split 188 (.leaf [⟨[158,362],[56]⟩,⟨[173,345],[45]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[364,347],[47]⟩,⟨[348,363],[48]⟩,⟨[414,429],[54]⟩,⟨[361,346],[46]⟩,⟨[120],[]⟩] [(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)]) (.leaf [⟨[158,362],[56]⟩,⟨[173,345],[45]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[414,429],[54]⟩,⟨[361,346],[46]⟩,⟨[120],[]⟩,⟨[188],[]⟩] [(347,113),(348,114),(363,115),(364,116),(379,117),(380,118),(381,190),(382,191),(395,119),(396,120),(397,194),(398,195)])) (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[346,348],[180]⟩,⟨[362,363],[196]⟩,⟨[414,429],[54]⟩,⟨[120],[]⟩,⟨[174],[]⟩] [(158,84),(173,85),(345,86),(361,87),(379,188),(380,189),(381,88),(382,191),(395,192),(396,193),(397,89),(398,195)])) (.leaf [⟨[174,414,429],[101,102,54]⟩,⟨[188,364,347],[116,113,47]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[348,345],[157]⟩,⟨[361,363],[197]⟩,⟨[120],[]⟩,⟨[157],[]⟩] [(158,94),(173,95),(346,96),(362,97),(379,188),(380,189),(381,190),(382,98),(395,192),(396,193),(397,194),(398,99)])) (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[413,345],[201]⟩,⟨[429,362],[202]⟩,⟨[348,363],[48]⟩,⟨[361,346],[46]⟩,⟨[120],[]⟩,⟨[141],[]⟩] [(157,93),(158,198),(173,63),(174,199),(222,200),(379,64),(380,65),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(414,66),(430,67)])) (.leaf [⟨[141,414],[66]⟩,⟨[188,364,347],[116,113,47]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[348,363],[48]⟩,⟨[430],[]⟩,⟨[120],[]⟩,⟨[126],[]⟩] [(157,203),(158,72),(173,204),(174,83),(222,205),(379,188),(380,189),(381,190),(382,191),(395,73),(396,74),(397,194),(398,195),(413,75),(429,76)])) (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[126,157,158,222],[129,72,94,205,131,132]⟩,⟨[141,174,173],[130,63,85]⟩,⟨[348,363],[48]⟩,⟨[120],[]⟩,⟨[154],[]⟩] [(345,121),(346,122),(361,123),(362,124),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(413,125),(414,126),(429,127),(430,128)])) (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[154,414,345],[126,121,209]⟩,⟨[348,363],[48]⟩,⟨[430,362],[210]⟩,⟨[361,346],[46]⟩,⟨[120],[]⟩,⟨[142],[]⟩] [(126,135),(141,136),(157,206),(158,137),(173,207),(174,138),(222,208),(379,139),(380,140),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(413,141),(429,142)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt24 : planOK domain (clauses b0) (limit marks) t24 [120] [125,86,139,124,140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t25 : Plan := (.split 154 (.leaf [⟨[142,413],[141]⟩,⟨[188,364,347],[116,113,47]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[348,363],[48]⟩,⟨[429],[]⟩,⟨[120],[]⟩,⟨[125],[]⟩] [(126,162),(141,163),(157,164),(158,211),(173,165),(174,212),(222,213),(379,188),(380,189),(381,190),(382,191),(395,166),(396,167),(397,194),(398,195),(414,168),(430,169)]) (.leaf [⟨[142],[]⟩,⟨[188,364,347],[116,113,47]⟩,⟨[348,363],[48]⟩,⟨[120],[]⟩,⟨[125],[]⟩,⟨[154],[]⟩] [(126,162),(141,163),(157,164),(158,182),(173,165),(174,176),(222,213),(345,121),(346,122),(361,123),(362,124),(379,188),(380,189),(381,190),(382,191),(395,166),(396,167),(397,194),(398,195),(413,125),(414,126),(429,127),(430,128)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt25 : planOK domain (clauses b0) (limit marks) t25 [125,120] [86,139,124,140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t23 : Plan := .split 125 t24 t25
private theorem okt23 : planOK domain (clauses b0) (limit marks) t23 [120] [86,139,124,140,123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt24,okt25⟩
private def t13 : Plan := .split 120 t14 t23
private theorem okt13 : planOK domain (clauses b0) (limit marks) t13 [] [86,139,124,140,123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt14,okt23⟩
private def t28 : Plan := (.split 142 (.split 222 (.split 126 (.split 141 (.split 154 (.leaf [⟨[157,173,398],[95,99,80]⟩,⟨[174,381,158],[88,84,57]⟩,⟨[188,379,396],[117,120,49]⟩,⟨[413,430],[53]⟩,⟨[414,429],[54]⟩,⟨[380,395],[50]⟩,⟨[397,382],[52]⟩,⟨[86],[]⟩] [(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221)]) (.leaf [⟨[157,173,398],[95,99,80]⟩,⟨[174,381,158],[88,84,57]⟩,⟨[188,379,396],[117,120,49]⟩,⟨[380,395],[50]⟩,⟨[397,382],[52]⟩,⟨[86],[]⟩,⟨[154],[]⟩] [(345,121),(346,122),(347,216),(348,217),(361,123),(362,124),(363,220),(364,221),(413,125),(414,126),(429,127),(430,128)])) (.leaf [⟨[188,395],[119]⟩,⟨[154,158,413],[222,125,223]⟩,⟨[382,397],[52]⟩,⟨[381,398,174],[51,88,224]⟩,⟨[396,429],[225]⟩,⟨[86],[]⟩,⟨[141],[]⟩] [(157,93),(173,63),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,64),(380,65),(414,66),(430,67)])) (.leaf [⟨[188,379],[117]⟩,⟨[154,414],[126]⟩,⟨[141,381,398,157,173],[77,78,51,93,226,99,63,79,80,95]⟩,⟨[397,382],[52]⟩,⟨[380,430],[82]⟩,⟨[86],[]⟩,⟨[126],[]⟩] [(158,72),(174,83),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(395,73),(396,74),(413,75),(429,76)])) (.split 126 (.leaf [⟨[158,174,154],[84,132,134]⟩,⟨[141,157,173],[93,63,95]⟩,⟨[188,395,380],[119,118,50]⟩,⟨[396,379],[49]⟩,⟨[86],[]⟩,⟨[222],[]⟩] [(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(381,105),(382,106),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)]) (.leaf [⟨[154,157,173],[129,133,95]⟩,⟨[188,379],[117]⟩,⟨[141,380],[65]⟩,⟨[86],[]⟩,⟨[126],[]⟩,⟨[222],[]⟩] [(158,72),(174,83),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(381,105),(382,106),(395,73),(396,74),(397,107),(398,108),(413,75),(414,110),(429,76),(430,112)]))) (.split 157 (.leaf [⟨[188,395],[119]⟩,⟨[154,173,430],[159,128,148]⟩,⟨[222,381,398],[105,108,51]⟩,⟨[382,397],[52]⟩,⟨[414,396],[144]⟩,⟨[86],[]⟩,⟨[142],[]⟩] [(126,135),(141,136),(158,137),(174,138),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,139),(380,140),(413,141),(429,142)]) (.leaf [⟨[188,395],[119]⟩,⟨[222,381],[105]⟩,⟨[430,396],[156]⟩,⟨[86],[]⟩,⟨[142],[]⟩,⟨[157],[]⟩] [(126,135),(141,93),(154,158),(158,94),(173,95),(174,138),(345,214),(346,96),(347,216),(348,217),(361,218),(362,97),(363,220),(364,221),(379,139),(380,140),(382,98),(397,153),(398,99),(413,141),(414,154),(429,142)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt28 : planOK domain (clauses b0) (limit marks) t28 [86] [125,120,139,124,140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t29 : Plan := (.split 142 (.split 158 (.leaf [⟨[188,379],[117]⟩,⟨[154,174,429],[176,127,178]⟩,⟨[222,398,381],[108,105,51]⟩,⟨[382,397],[52]⟩,⟨[413,380],[171]⟩,⟨[86],[]⟩,⟨[125],[]⟩] [(126,162),(141,163),(157,164),(173,165),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(395,166),(396,167),(414,168),(430,169)]) (.leaf [⟨[188,379],[117]⟩,⟨[222,398],[108]⟩,⟨[429,380],[186]⟩,⟨[86],[]⟩,⟨[125],[]⟩,⟨[158],[]⟩] [(126,72),(141,163),(154,182),(157,94),(173,165),(174,84),(345,214),(346,55),(347,216),(348,217),(361,218),(362,56),(363,220),(364,221),(381,57),(382,183),(395,166),(396,167),(397,58),(413,184),(414,168),(430,169)])) (.leaf [⟨[154],[]⟩,⟨[188],[]⟩,⟨[222,381,398],[105,108,51]⟩,⟨[86],[]⟩,⟨[125],[]⟩,⟨[142],[]⟩] [(126,135),(141,136),(157,164),(158,137),(173,165),(174,138),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,139),(380,140),(382,174),(395,166),(396,167),(397,175),(413,141),(414,168),(429,142),(430,169)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt29 : planOK domain (clauses b0) (limit marks) t29 [125,86] [120,139,124,140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t27 : Plan := .split 125 t28 t29
private theorem okt27 : planOK domain (clauses b0) (limit marks) t27 [86] [120,139,124,140,123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt28,okt29⟩
private def t30 : Plan := (.split 125 (.split 142 (.split 126 (.split 141 (.split 154 (.split 222 (.leaf [⟨[188],[]⟩,⟨[157,158],[94]⟩,⟨[174,173],[85]⟩,⟨[413,430],[53]⟩,⟨[414,429],[54]⟩,⟨[86],[]⟩,⟨[120],[]⟩] [(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)]) (.leaf [⟨[188],[]⟩,⟨[157,158],[94]⟩,⟨[174,173],[85]⟩,⟨[86],[]⟩,⟨[120],[]⟩,⟨[222],[]⟩] [(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,188),(380,189),(381,105),(382,106),(395,192),(396,193),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)])) (.leaf [⟨[188],[]⟩,⟨[157,158,222],[94,131,132]⟩,⟨[174,173],[85]⟩,⟨[86],[]⟩,⟨[120],[]⟩,⟨[154],[]⟩] [(345,121),(346,122),(347,216),(348,217),(361,123),(362,124),(363,220),(364,221),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(413,125),(414,126),(429,127),(430,128)])) (.leaf [⟨[188],[]⟩,⟨[154,413],[125]⟩,⟨[429],[]⟩,⟨[86],[]⟩,⟨[120],[]⟩,⟨[141],[]⟩] [(157,93),(158,198),(173,63),(174,199),(222,200),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,64),(380,65),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(414,66),(430,67)])) (.leaf [⟨[188],[]⟩,⟨[141,414],[66]⟩,⟨[154,430],[128]⟩,⟨[86],[]⟩,⟨[120],[]⟩,⟨[126],[]⟩] [(157,203),(158,72),(173,204),(174,83),(222,205),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,188),(380,189),(381,190),(382,191),(395,73),(396,74),(397,194),(398,195),(413,75),(429,76)])) (.leaf [⟨[188],[]⟩,⟨[154,414],[126]⟩,⟨[430],[]⟩,⟨[86],[]⟩,⟨[120],[]⟩,⟨[142],[]⟩] [(126,135),(141,136),(157,206),(158,137),(173,207),(174,138),(222,208),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,139),(380,140),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(413,141),(429,142)])) (.leaf [⟨[188],[]⟩,⟨[142,413],[141]⟩,⟨[154,429],[127]⟩,⟨[86],[]⟩,⟨[120],[]⟩,⟨[125],[]⟩] [(126,162),(141,163),(157,164),(158,211),(173,165),(174,212),(222,213),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,188),(380,189),(381,190),(382,191),(395,166),(396,167),(397,194),(398,195),(414,168),(430,169)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt30 : planOK domain (clauses b0) (limit marks) t30 [120,86] [139,124,140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t26 : Plan := .split 120 t27 t30
private theorem okt26 : planOK domain (clauses b0) (limit marks) t26 [86] [139,124,140,123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt27,okt30⟩
private def t12 : Plan := .split 86 t13 t26
private theorem okt12 : planOK domain (clauses b0) (limit marks) t12 [] [139,124,140,123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt13,okt26⟩
private def t31 : Plan := (.split 125 (.split 126 (.split 154 (.split 120 (.split 86 (.leaf [⟨[188,379,396],[117,120,49]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[380,395],[50]⟩,⟨[363,397],[238]⟩,⟨[414,429],[54]⟩,⟨[398,347],[239]⟩,⟨[139],[]⟩] [(141,228),(142,229),(157,230),(158,231),(173,232),(174,233),(348,234),(364,235),(381,236),(382,237)]) (.leaf [⟨[188,379,396],[117,120,49]⟩,⟨[222,397,413],[107,109,240]⟩,⟨[380,395],[50]⟩,⟨[398,430],[241]⟩,⟨[429,414],[54]⟩,⟨[86],[]⟩,⟨[139],[]⟩] [(141,228),(142,229),(157,230),(158,231),(173,232),(174,233),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(381,236),(382,237)])) (.leaf [⟨[222,413,430],[109,112,53]⟩,⟨[86,345,347],[214,216,243]⟩,⟨[414,429],[54]⟩,⟨[346,361],[46]⟩,⟨[363,362],[244]⟩,⟨[120],[]⟩,⟨[139],[]⟩] [(141,228),(142,229),(157,230),(158,231),(173,232),(174,233),(188,242),(348,234),(364,235),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)])) (.leaf [⟨[86,347],[216]⟩,⟨[222,397],[107]⟩,⟨[120,188,379,396],[242,188,117,193,120,49]⟩,⟨[380,395],[50]⟩,⟨[398,363],[245]⟩,⟨[139],[]⟩,⟨[154],[]⟩] [(141,228),(142,229),(157,230),(158,231),(173,232),(174,233),(345,121),(346,122),(348,234),(361,123),(362,124),(364,235),(381,236),(382,237),(413,125),(414,126),(429,127),(430,128)])) (.leaf [⟨[86,345,362],[214,219,69]⟩,⟨[120,380,414],[189,250,251]⟩,⟨[154,430,346],[128,122,252]⟩,⟨[397,347],[253]⟩,⟨[361,363],[254]⟩,⟨[126],[]⟩,⟨[139],[]⟩] [(141,228),(142,135),(157,230),(158,72),(173,232),(174,83),(188,246),(222,247),(348,234),(364,235),(379,248),(381,236),(382,237),(395,73),(396,74),(398,249),(413,75),(429,76)])) (.leaf [⟨[86,345,362],[214,219,69]⟩,⟨[120,380,413],[189,259,171]⟩,⟨[154,429,346],[127,122,260]⟩,⟨[398,347],[239]⟩,⟨[361,363],[254]⟩,⟨[125],[]⟩,⟨[139],[]⟩] [(126,162),(141,163),(142,229),(157,164),(158,231),(173,165),(174,233),(188,255),(222,256),(348,234),(364,235),(379,257),(381,236),(382,237),(395,166),(396,167),(397,258),(414,168),(430,169)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt31 : planOK domain (clauses b0) (limit marks) t31 [139] [124,140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t11 : Plan := .split 139 t12 t31
private theorem okt11 : planOK domain (clauses b0) (limit marks) t11 [] [124,140,123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt12,okt31⟩
private def t34 : Plan := (.split 154 (.split 120 (.split 86 (.split 139 (.leaf [⟨[188,379,396],[117,120,49]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[380,395],[50]⟩,⟨[364,381],[271]⟩,⟨[414,429],[54]⟩,⟨[382,348],[272]⟩,⟨[124],[]⟩] [(125,261),(126,262),(157,263),(158,264),(173,265),(174,266),(347,267),(363,268),(397,269),(398,270)]) (.leaf [⟨[188,380,395],[118,119,50]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[414,429],[54]⟩,⟨[124],[]⟩,⟨[139],[]⟩] [(125,261),(126,262),(157,230),(158,231),(173,232),(174,233),(347,267),(348,234),(363,268),(364,235),(379,273),(381,236),(382,237),(396,274),(397,269),(398,270)])) (.leaf [⟨[139,379,396],[273,274,49]⟩,⟨[188,380,395],[118,119,50]⟩,⟨[222,413,381],[109,105,275]⟩,⟨[414,429],[54]⟩,⟨[382,430],[276]⟩,⟨[86],[]⟩,⟨[124],[]⟩] [(125,261),(126,262),(157,263),(158,264),(173,265),(174,266),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(397,269),(398,270)])) (.split 86 (.leaf [⟨[139,364],[235]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[414,429],[54]⟩,⟨[348],[]⟩,⟨[120],[]⟩,⟨[124],[]⟩] [(125,261),(126,262),(157,263),(158,264),(173,265),(174,266),(188,277),(347,267),(363,268),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)]) (.leaf [⟨[139],[]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[414,429],[54]⟩,⟨[86],[]⟩,⟨[120],[]⟩,⟨[124],[]⟩] [(125,261),(126,262),(157,263),(158,264),(173,265),(174,266),(188,277),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)]))) (.split 120 (.split 139 (.leaf [⟨[86,364],[221]⟩,⟨[222,381],[105]⟩,⟨[188,379,396],[117,120,49]⟩,⟨[380,395],[50]⟩,⟨[382,348],[272]⟩,⟨[124],[]⟩,⟨[154],[]⟩] [(125,261),(126,262),(157,263),(158,264),(173,265),(174,266),(345,121),(346,122),(347,267),(361,123),(362,124),(363,268),(397,269),(398,270),(413,125),(414,126),(429,127),(430,128)]) (.leaf [⟨[86],[]⟩,⟨[222],[]⟩,⟨[188,380,395],[118,119,50]⟩,⟨[124],[]⟩,⟨[139],[]⟩,⟨[154],[]⟩] [(125,261),(126,262),(157,230),(158,231),(173,232),(174,233),(345,121),(346,122),(347,267),(348,234),(361,123),(362,124),(363,268),(364,235),(379,273),(381,236),(382,237),(396,274),(397,269),(398,270),(413,125),(414,126),(429,127),(430,128)])) (.leaf [⟨[222],[]⟩,⟨[86,364],[221]⟩,⟨[139,348],[234]⟩,⟨[120],[]⟩,⟨[124],[]⟩,⟨[154],[]⟩] [(125,261),(126,262),(157,263),(158,264),(173,265),(174,266),(188,277),(345,121),(346,122),(347,267),(361,123),(362,124),(363,268),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(413,125),(414,126),(429,127),(430,128)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt34 : planOK domain (clauses b0) (limit marks) t34 [124] [142,141,140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t35 : Plan := (.leaf [⟨[86,348,346],[217,215,282]⟩,⟨[120,381,364],[190,283,271]⟩,⟨[154,361,414],[123,126,284]⟩,⟨[395,430],[143]⟩,⟨[362,345],[69]⟩,⟨[124],[]⟩,⟨[142],[]⟩] [(125,261),(126,135),(139,229),(157,263),(158,137),(173,265),(174,138),(188,278),(222,279),(347,267),(363,268),(379,139),(380,140),(382,280),(396,281),(397,269),(398,270),(413,141),(429,142)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt35 : planOK domain (clauses b0) (limit marks) t35 [142,124] [141,140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t33 : Plan := .split 142 t34 t35
private theorem okt33 : planOK domain (clauses b0) (limit marks) t33 [124] [141,140,123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt34,okt35⟩
private def t36 : Plan := (.leaf [⟨[86,348,346],[217,215,282]⟩,⟨[120,382,364],[191,289,290]⟩,⟨[154,361,413],[123,125,291]⟩,⟨[395,429],[70]⟩,⟨[362,345],[69]⟩,⟨[124],[]⟩,⟨[141],[]⟩] [(125,163),(126,262),(139,228),(142,136),(157,93),(158,264),(173,63),(174,266),(188,285),(222,286),(347,267),(363,268),(379,64),(380,65),(381,287),(396,288),(397,269),(398,270),(414,66),(430,67)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt36 : planOK domain (clauses b0) (limit marks) t36 [141,124] [140,123,107,92,105,90,108,91,106,89] = true := by decide
private def t32 : Plan := .split 141 t33 t36
private theorem okt32 : planOK domain (clauses b0) (limit marks) t32 [124] [140,123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt33,okt36⟩
private def t10 : Plan := .split 124 t11 t32
private theorem okt10 : planOK domain (clauses b0) (limit marks) t10 [] [140,123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt11,okt32⟩
private def t37 : Plan := (.split 125 (.split 126 (.split 154 (.split 120 (.split 86 (.leaf [⟨[188,379,396],[117,120,49]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[380,395],[50]⟩,⟨[364,397],[304]⟩,⟨[414,429],[54]⟩,⟨[398,348],[305]⟩,⟨[140],[]⟩] [(124,292),(139,293),(141,294),(142,295),(157,296),(158,297),(173,298),(174,299),(347,300),(363,301),(381,302),(382,303)]) (.leaf [⟨[188,379,396],[117,120,49]⟩,⟨[222,397,413],[107,109,306]⟩,⟨[380,395],[50]⟩,⟨[398,430],[307]⟩,⟨[429,414],[54]⟩,⟨[86],[]⟩,⟨[140],[]⟩] [(124,292),(139,293),(141,294),(142,295),(157,296),(158,297),(173,298),(174,299),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(381,302),(382,303)])) (.leaf [⟨[222,413,430],[109,112,53]⟩,⟨[86,364,362],[221,219,309]⟩,⟨[414,429],[54]⟩,⟨[345,348],[310]⟩,⟨[346,361],[46]⟩,⟨[120],[]⟩,⟨[140],[]⟩] [(124,292),(139,293),(141,294),(142,295),(157,296),(158,297),(173,298),(174,299),(188,308),(347,300),(363,301),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)])) (.leaf [⟨[86,364],[221]⟩,⟨[222,397],[107]⟩,⟨[120,188,379,396],[308,188,117,193,120,49]⟩,⟨[380,395],[50]⟩,⟨[348,398],[305]⟩,⟨[140],[]⟩,⟨[154],[]⟩] [(124,292),(139,293),(141,294),(142,295),(157,296),(158,297),(173,298),(174,299),(345,121),(346,122),(347,300),(361,123),(362,124),(363,301),(381,302),(382,303),(413,125),(414,126),(429,127),(430,128)])) (.leaf [⟨[86,364,361],[221,218,315]⟩,⟨[120,379,414],[188,316,81]⟩,⟨[154,345,362],[121,124,69]⟩,⟨[397,348],[317]⟩,⟨[346,430],[252]⟩,⟨[126],[]⟩,⟨[140],[]⟩] [(124,262),(139,293),(141,294),(142,135),(157,296),(158,72),(173,298),(174,83),(188,311),(222,312),(347,300),(363,301),(380,313),(381,302),(382,303),(395,73),(396,74),(398,314),(413,75),(429,76)])) (.leaf [⟨[86,364,361],[221,218,315]⟩,⟨[120,379,413],[188,322,323]⟩,⟨[154,345,362],[121,124,69]⟩,⟨[398,348],[305]⟩,⟨[346,429],[260]⟩,⟨[125],[]⟩,⟨[140],[]⟩] [(124,261),(126,162),(139,293),(141,163),(142,295),(157,164),(158,297),(173,165),(174,299),(188,318),(222,319),(347,300),(363,301),(380,320),(381,302),(382,303),(395,166),(396,167),(397,321),(414,168),(430,169)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt37 : planOK domain (clauses b0) (limit marks) t37 [140] [123,107,92,105,90,108,91,106,89] = true := by decide
private def t9 : Plan := .split 140 t10 t37
private theorem okt9 : planOK domain (clauses b0) (limit marks) t9 [] [123,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt10,okt37⟩
private def t40 : Plan := (.split 154 (.split 120 (.split 86 (.split 140 (.leaf [⟨[188,379,396],[117,120,49]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[380,395],[50]⟩,⟨[363,381],[336]⟩,⟨[414,429],[54]⟩,⟨[382,347],[337]⟩,⟨[123],[]⟩] [(124,324),(125,325),(126,326),(139,327),(157,328),(158,329),(173,330),(174,331),(348,332),(364,333),(397,334),(398,335)]) (.leaf [⟨[188,379,396],[117,120,49]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[414,429],[54]⟩,⟨[123],[]⟩,⟨[140],[]⟩] [(124,292),(125,325),(126,326),(139,293),(157,296),(158,297),(173,298),(174,299),(347,300),(348,332),(363,301),(364,333),(380,338),(381,302),(382,303),(395,339),(397,334),(398,335)])) (.leaf [⟨[140,380,395],[338,339,50]⟩,⟨[188,379,396],[117,120,49]⟩,⟨[222,413,381],[109,105,340]⟩,⟨[414,429],[54]⟩,⟨[382,430],[341]⟩,⟨[86],[]⟩,⟨[123],[]⟩] [(124,324),(125,325),(126,326),(139,327),(157,328),(158,329),(173,330),(174,331),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(397,334),(398,335)])) (.split 86 (.leaf [⟨[140,347],[300]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[414,429],[54]⟩,⟨[363],[]⟩,⟨[120],[]⟩,⟨[123],[]⟩] [(124,324),(125,325),(126,326),(139,327),(157,328),(158,329),(173,330),(174,331),(188,342),(348,332),(364,333),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)]) (.leaf [⟨[140],[]⟩,⟨[222,413,430],[109,112,53]⟩,⟨[414,429],[54]⟩,⟨[86],[]⟩,⟨[120],[]⟩,⟨[123],[]⟩] [(124,324),(125,325),(126,326),(139,327),(157,328),(158,329),(173,330),(174,331),(188,342),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)]))) (.split 120 (.split 140 (.leaf [⟨[86,347],[216]⟩,⟨[222,381],[105]⟩,⟨[188,379,396],[117,120,49]⟩,⟨[380,395],[50]⟩,⟨[382,363],[343]⟩,⟨[123],[]⟩,⟨[154],[]⟩] [(124,324),(125,325),(126,326),(139,327),(157,328),(158,329),(173,330),(174,331),(345,121),(346,122),(348,332),(361,123),(362,124),(364,333),(397,334),(398,335),(413,125),(414,126),(429,127),(430,128)]) (.leaf [⟨[86],[]⟩,⟨[222],[]⟩,⟨[188,379,396],[117,120,49]⟩,⟨[123],[]⟩,⟨[140],[]⟩,⟨[154],[]⟩] [(124,292),(125,325),(126,326),(139,293),(157,296),(158,297),(173,298),(174,299),(345,121),(346,122),(347,300),(348,332),(361,123),(362,124),(363,301),(364,333),(380,338),(381,302),(382,303),(395,339),(397,334),(398,335),(413,125),(414,126),(429,127),(430,128)])) (.leaf [⟨[222],[]⟩,⟨[86,347],[216]⟩,⟨[140,363],[301]⟩,⟨[120],[]⟩,⟨[123],[]⟩,⟨[154],[]⟩] [(124,324),(125,325),(126,326),(139,327),(157,328),(158,329),(173,330),(174,331),(188,342),(345,121),(346,122),(348,332),(361,123),(362,124),(364,333),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(413,125),(414,126),(429,127),(430,128)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt40 : planOK domain (clauses b0) (limit marks) t40 [123] [142,141,107,92,105,90,108,91,106,89] = true := by decide
private def t41 : Plan := (.leaf [⟨[86,346,361],[215,218,46]⟩,⟨[120,381,347],[190,348,349]⟩,⟨[154,414,345],[126,121,209]⟩,⟨[396,430],[156]⟩,⟨[362,363],[350]⟩,⟨[123],[]⟩,⟨[142],[]⟩] [(124,324),(125,325),(126,135),(139,229),(140,295),(157,328),(158,137),(173,330),(174,138),(188,344),(222,345),(348,332),(364,333),(379,139),(380,140),(382,346),(395,347),(397,334),(398,335),(413,141),(429,142)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt41 : planOK domain (clauses b0) (limit marks) t41 [142,123] [141,107,92,105,90,108,91,106,89] = true := by decide
private def t39 : Plan := .split 142 t40 t41
private theorem okt39 : planOK domain (clauses b0) (limit marks) t39 [123] [141,107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt40,okt41⟩
private def t42 : Plan := (.leaf [⟨[86,346,361],[215,218,46]⟩,⟨[120,382,347],[191,355,337]⟩,⟨[154,413,345],[125,121,201]⟩,⟨[396,429],[225]⟩,⟨[362,363],[350]⟩,⟨[123],[]⟩,⟨[141],[]⟩] [(124,324),(125,163),(126,326),(139,228),(140,294),(142,136),(157,93),(158,329),(173,63),(174,331),(188,351),(222,352),(348,332),(364,333),(379,64),(380,65),(381,353),(395,354),(397,334),(398,335),(414,66),(430,67)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt42 : planOK domain (clauses b0) (limit marks) t42 [141,123] [107,92,105,90,108,91,106,89] = true := by decide
private def t38 : Plan := .split 141 t39 t42
private theorem okt38 : planOK domain (clauses b0) (limit marks) t38 [123] [107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt39,okt42⟩
private def t8 : Plan := .split 123 t9 t38
private theorem okt8 : planOK domain (clauses b0) (limit marks) t8 [] [107,92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt9,okt38⟩
private def t43 : Plan := (.split 86 (.split 120 (.split 222 (.split 124 (.split 140 (.leaf [⟨[154,413,430],[125,128,53]⟩,⟨[188,364,347],[116,113,47]⟩,⟨[381,398],[51]⟩,⟨[382,397],[52]⟩,⟨[348,363],[48]⟩,⟨[395,361],[370]⟩,⟨[414,429],[54]⟩,⟨[362,379],[371]⟩,⟨[107],[]⟩] [(123,356),(125,357),(126,358),(139,359),(141,360),(142,361),(157,362),(158,363),(173,364),(174,365),(345,366),(346,367),(380,368),(396,369)]) (.leaf [⟨[154,413,430],[125,128,53]⟩,⟨[188,379,361],[117,374,375]⟩,⟨[348,397],[317]⟩,⟨[398,414],[376]⟩,⟨[429,362],[377]⟩,⟨[107],[]⟩,⟨[140],[]⟩] [(123,356),(125,357),(126,358),(139,293),(141,294),(142,295),(157,296),(158,297),(173,298),(174,299),(345,366),(346,367),(347,300),(363,301),(364,372),(380,368),(381,302),(382,303),(395,373),(396,369)])) (.leaf [⟨[154,413,430],[125,128,53]⟩,⟨[188,395,361],[119,380,370]⟩,⟨[348,381],[381]⟩,⟨[382,414],[382]⟩,⟨[429,362],[377]⟩,⟨[107],[]⟩,⟨[124],[]⟩] [(123,324),(125,261),(126,262),(139,359),(140,292),(141,360),(142,361),(157,263),(158,264),(173,265),(174,266),(345,366),(346,367),(347,267),(363,268),(364,378),(379,379),(380,368),(396,369),(397,269),(398,270)])) (.leaf [⟨[154,361],[123]⟩,⟨[124,140,364,347],[292,378,372,267,300,47]⟩,⟨[188,348,363],[114,115,48]⟩,⟨[379,362],[371]⟩,⟨[395],[]⟩,⟨[107],[]⟩,⟨[222],[]⟩] [(123,356),(125,357),(126,358),(139,359),(141,360),(142,361),(157,362),(158,363),(173,364),(174,365),(345,366),(346,367),(380,368),(381,105),(382,106),(396,369),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)])) (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[222,414,429],[110,111,54]⟩,⟨[154,361,413],[123,125,385]⟩,⟨[348,363],[48]⟩,⟨[362,430],[386]⟩,⟨[107],[]⟩,⟨[120],[]⟩] [(123,356),(124,383),(125,357),(126,358),(139,359),(140,384),(141,360),(142,361),(157,362),(158,363),(173,364),(174,365),(345,366),(346,367),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)])) (.leaf [⟨[154,413,430],[125,128,53]⟩,⟨[120,379,381],[188,190,390]⟩,⟨[222,414,429],[110,111,54]⟩,⟨[395,398],[391]⟩,⟨[382,397],[52]⟩,⟨[86],[]⟩,⟨[107],[]⟩] [(123,356),(124,387),(125,357),(126,358),(139,359),(140,388),(141,360),(142,361),(157,362),(158,363),(173,364),(174,365),(188,389),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(380,368),(396,369)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt43 : planOK domain (clauses b0) (limit marks) t43 [107] [92,105,90,108,91,106,89] = true := by decide
private def t7 : Plan := .split 107 t8 t43
private theorem okt7 : planOK domain (clauses b0) (limit marks) t7 [] [92,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt8,okt43⟩
private def t46 : Plan := (.split 222 (.split 86 (.split 107 (.split 120 (.leaf [⟨[154,413,430],[125,128,53]⟩,⟨[188,364,347],[116,113,47]⟩,⟨[381,398],[51]⟩,⟨[382,397],[52]⟩,⟨[348,363],[48]⟩,⟨[396,345],[406]⟩,⟨[414,429],[54]⟩,⟨[346,380],[407]⟩,⟨[92],[]⟩] [(124,392),(125,393),(126,394),(140,395),(141,396),(142,397),(157,398),(158,399),(173,400),(174,401),(361,402),(362,403),(379,404),(395,405)]) (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[154,413,345],[125,121,408]⟩,⟨[348,363],[48]⟩,⟨[414,429],[54]⟩,⟨[346,430],[409]⟩,⟨[92],[]⟩,⟨[120],[]⟩] [(124,392),(125,393),(126,394),(140,395),(141,396),(142,397),(157,398),(158,399),(173,400),(174,401),(361,402),(362,403),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)])) (.leaf [⟨[188,348,363],[114,115,48]⟩,⟨[120,381,398],[190,195,51]⟩,⟨[154,413,430],[125,128,53]⟩,⟨[382,397],[52]⟩,⟨[414,429],[54]⟩,⟨[92],[]⟩,⟨[107],[]⟩] [(124,392),(125,357),(126,358),(140,395),(141,360),(142,361),(157,362),(158,363),(173,364),(174,365),(345,366),(346,367),(347,410),(361,402),(362,403),(364,411),(379,404),(380,368),(395,405),(396,369)])) (.split 120 (.leaf [⟨[107,380],[368]⟩,⟨[154,413,430],[125,128,53]⟩,⟨[381,398],[51]⟩,⟨[382,397],[52]⟩,⟨[414,429],[54]⟩,⟨[396],[]⟩,⟨[86],[]⟩,⟨[92],[]⟩] [(124,392),(125,393),(126,394),(140,395),(141,396),(142,397),(157,398),(158,399),(173,400),(174,401),(188,412),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,404),(395,405)]) (.leaf [⟨[107],[]⟩,⟨[154,413,430],[125,128,53]⟩,⟨[414,429],[54]⟩,⟨[86],[]⟩,⟨[92],[]⟩,⟨[120],[]⟩] [(124,392),(125,393),(126,394),(140,395),(141,396),(142,397),(157,398),(158,399),(173,400),(174,401),(188,412),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)]))) (.split 86 (.split 107 (.leaf [⟨[120,380],[189]⟩,⟨[154,345],[121]⟩,⟨[188,364,347],[116,113,47]⟩,⟨[348,363],[48]⟩,⟨[346,396],[413]⟩,⟨[92],[]⟩,⟨[222],[]⟩] [(124,392),(125,393),(126,394),(140,395),(141,396),(142,397),(157,398),(158,399),(173,400),(174,401),(361,402),(362,403),(379,404),(381,105),(382,106),(395,405),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)]) (.leaf [⟨[120],[]⟩,⟨[154],[]⟩,⟨[188,348,363],[114,115,48]⟩,⟨[92],[]⟩,⟨[107],[]⟩,⟨[222],[]⟩] [(124,392),(125,357),(126,358),(140,395),(141,360),(142,361),(157,362),(158,363),(173,364),(174,365),(345,366),(346,367),(347,410),(361,402),(362,403),(364,411),(379,404),(380,368),(381,105),(382,106),(395,405),(396,369),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)])) (.leaf [⟨[154],[]⟩,⟨[107,380],[368]⟩,⟨[120,396],[193]⟩,⟨[86],[]⟩,⟨[92],[]⟩,⟨[222],[]⟩] [(124,392),(125,393),(126,394),(140,395),(141,396),(142,397),(157,398),(158,399),(173,400),(174,401),(188,412),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,404),(381,105),(382,106),(395,405),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt46 : planOK domain (clauses b0) (limit marks) t46 [92] [139,123,105,90,108,91,106,89] = true := by decide
private def t47 : Plan := (.leaf [⟨[154,414,429],[126,127,54]⟩,⟨[188,380,345],[118,418,419]⟩,⟨[222,397,413],[107,109,240]⟩,⟨[363,398],[245]⟩,⟨[430,346],[409]⟩,⟨[92],[]⟩,⟨[139],[]⟩] [(86,414),(107,359),(120,415),(124,392),(125,393),(126,394),(140,293),(141,228),(142,229),(157,230),(158,231),(173,232),(174,233),(347,416),(348,234),(361,402),(362,403),(364,235),(379,404),(381,236),(382,237),(395,405),(396,417)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt47 : planOK domain (clauses b0) (limit marks) t47 [139,92] [123,105,90,108,91,106,89] = true := by decide
private def t45 : Plan := .split 139 t46 t47
private theorem okt45 : planOK domain (clauses b0) (limit marks) t45 [92] [123,105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt46,okt47⟩
private def t48 : Plan := (.leaf [⟨[154,414,429],[126,127,54]⟩,⟨[188,396,345],[120,424,406]⟩,⟨[222,381,413],[105,109,340]⟩,⟨[363,382],[343]⟩,⟨[430,346],[409]⟩,⟨[92],[]⟩,⟨[123],[]⟩] [(86,420),(107,356),(120,421),(124,324),(125,325),(126,326),(139,327),(140,395),(141,396),(142,397),(157,328),(158,329),(173,330),(174,331),(347,422),(348,332),(361,402),(362,403),(364,333),(379,404),(380,423),(395,405),(397,334),(398,335)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt48 : planOK domain (clauses b0) (limit marks) t48 [123,92] [105,90,108,91,106,89] = true := by decide
private def t44 : Plan := .split 123 t45 t48
private theorem okt44 : planOK domain (clauses b0) (limit marks) t44 [92] [105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt45,okt48⟩
private def t6 : Plan := .split 92 t7 t44
private theorem okt6 : planOK domain (clauses b0) (limit marks) t6 [] [105,90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt7,okt44⟩
private def t49 : Plan := (.split 92 (.split 86 (.split 120 (.split 173 (.split 174 (.split 154 (.leaf [⟨[188,379,396],[117,120,49]⟩,⟨[222,381,398],[105,108,51]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[380,395],[50]⟩,⟨[382,397],[52]⟩,⟨[364,413],[440]⟩,⟨[414,363],[441]⟩,⟨[105],[]⟩] [(107,425),(123,426),(124,427),(125,428),(126,429),(139,430),(140,431),(141,432),(142,433),(157,434),(158,435),(347,436),(348,437),(429,438),(430,439)]) (.leaf [⟨[222,381,398],[105,108,51]⟩,⟨[188,364,380],[116,118,442]⟩,⟨[382,397],[52]⟩,⟨[379,396],[49]⟩,⟨[395,363],[443]⟩,⟨[105],[]⟩,⟨[154],[]⟩] [(107,425),(123,426),(124,427),(125,428),(126,429),(139,430),(140,431),(141,432),(142,433),(157,434),(158,435),(345,121),(346,122),(347,436),(348,437),(361,123),(362,124),(413,125),(414,126),(429,127),(430,128)])) (.leaf [⟨[154,413,364],[125,447,440]⟩,⟨[188,379,363],[117,115,448]⟩,⟨[346,382],[91]⟩,⟨[380,395],[50]⟩,⟨[398,396],[449]⟩,⟨[105],[]⟩,⟨[174],[]⟩] [(107,365),(123,331),(124,266),(125,428),(126,83),(139,233),(140,299),(141,432),(142,138),(157,434),(158,84),(222,444),(345,86),(347,436),(348,437),(361,87),(362,445),(381,88),(397,89),(414,446),(429,438),(430,439)])) (.leaf [⟨[154,414,364],[126,453,454]⟩,⟨[188,379,363],[117,115,448]⟩,⟨[346,381],[455]⟩,⟨[380,395],[50]⟩,⟨[397,396],[456]⟩,⟨[105],[]⟩,⟨[173],[]⟩] [(107,364),(123,330),(124,265),(125,165),(126,429),(139,232),(140,298),(141,63),(142,433),(157,95),(158,435),(174,85),(222,450),(345,45),(347,436),(348,437),(361,145),(362,451),(382,146),(398,80),(413,452),(429,438),(430,439)])) (.split 154 (.leaf [⟨[188,364],[116]⟩,⟨[222,173,413],[450,109,452]⟩,⟨[346,361],[46]⟩,⟨[345,362,174],[69,86,445]⟩,⟨[363,414],[441]⟩,⟨[105],[]⟩,⟨[120],[]⟩] [(107,425),(123,426),(124,427),(125,428),(126,429),(139,430),(140,431),(141,432),(142,433),(157,434),(158,435),(347,436),(348,437),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(429,438),(430,439)]) (.leaf [⟨[188,364],[116]⟩,⟨[222,173,174],[133,134,85]⟩,⟨[363],[]⟩,⟨[105],[]⟩,⟨[120],[]⟩,⟨[154],[]⟩] [(107,425),(123,426),(124,427),(125,428),(126,429),(139,430),(140,431),(141,432),(142,433),(157,434),(158,435),(345,121),(346,122),(347,436),(348,437),(361,123),(362,124),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(413,125),(414,126),(429,127),(430,128)]))) (.leaf [⟨[188,379,396],[117,120,49]⟩,⟨[222,413,381],[109,105,460]⟩,⟨[120,380,395],[189,192,50]⟩,⟨[414,398],[461]⟩,⟨[397,382],[52]⟩,⟨[86],[]⟩,⟨[105],[]⟩] [(107,425),(123,426),(124,427),(125,428),(126,429),(139,430),(140,431),(141,432),(142,433),(154,457),(157,434),(158,435),(173,458),(174,459),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(429,438),(430,439)])) (.leaf [⟨[86,346,380],[215,466,407]⟩,⟨[120,396,397],[193,194,467]⟩,⟨[222,381,398],[105,108,51]⟩,⟨[363,413],[468]⟩,⟨[382,414],[469]⟩,⟨[92],[]⟩,⟨[105],[]⟩] [(107,425),(123,426),(124,392),(125,393),(126,394),(139,430),(140,395),(141,396),(142,397),(154,462),(157,398),(158,399),(173,400),(174,401),(188,463),(345,464),(347,436),(348,437),(361,402),(362,403),(364,465),(379,404),(395,405),(429,438),(430,439)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt49 : planOK domain (clauses b0) (limit marks) t49 [105] [90,108,91,106,89] = true := by decide
private def t5 : Plan := .split 105 t6 t49
private theorem okt5 : planOK domain (clauses b0) (limit marks) t5 [] [90,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt6,okt49⟩
private def t53 : Plan := (.split 120 (.split 86 (.split 105 (.split 154 (.leaf [⟨[188,379,396],[117,120,49]⟩,⟨[222,381,398],[105,108,51]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[380,395],[50]⟩,⟨[382,397],[52]⟩,⟨[348,429],[485]⟩,⟨[430,347],[486]⟩,⟨[90],[]⟩] [(92,470),(123,471),(124,472),(125,473),(126,474),(139,475),(140,476),(141,477),(142,478),(173,479),(174,480),(363,481),(364,482),(413,483),(414,484)]) (.leaf [⟨[222,381,398],[105,108,51]⟩,⟨[188,379,347],[117,113,487]⟩,⟨[382,397],[52]⟩,⟨[380,395],[50]⟩,⟨[348,396],[488]⟩,⟨[90],[]⟩,⟨[154],[]⟩] [(92,470),(123,471),(124,472),(125,473),(126,474),(139,475),(140,476),(141,477),(142,478),(173,479),(174,480),(345,121),(346,122),(361,123),(362,124),(363,481),(364,482),(413,125),(414,126),(429,127),(430,128)])) (.leaf [⟨[154,346,361],[122,123,46]⟩,⟨[188,379,396],[117,120,49]⟩,⟨[222,381,398],[105,108,51]⟩,⟨[380,395],[50]⟩,⟨[382,397],[52]⟩,⟨[90],[]⟩,⟨[105],[]⟩] [(92,470),(123,426),(124,427),(125,428),(126,429),(139,430),(140,431),(141,432),(142,433),(173,479),(174,480),(345,489),(347,436),(348,437),(362,490),(363,481),(364,482),(413,483),(414,484),(429,438),(430,439)])) (.split 222 (.leaf [⟨[105,429],[438]⟩,⟨[188,379,396],[117,120,49]⟩,⟨[381,398],[51]⟩,⟨[382,397],[52]⟩,⟨[380,395],[50]⟩,⟨[430],[]⟩,⟨[86],[]⟩,⟨[90],[]⟩] [(92,470),(123,471),(124,472),(125,473),(126,474),(139,475),(140,476),(141,477),(142,478),(154,491),(173,479),(174,480),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(413,483),(414,484)]) (.leaf [⟨[105],[]⟩,⟨[188,379,396],[117,120,49]⟩,⟨[380,395],[50]⟩,⟨[86],[]⟩,⟨[90],[]⟩,⟨[222],[]⟩] [(92,470),(123,471),(124,472),(125,473),(126,474),(139,475),(140,476),(141,477),(142,478),(154,491),(173,479),(174,480),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(381,105),(382,106),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)]))) (.split 86 (.split 105 (.leaf [⟨[188,347],[113]⟩,⟨[222,429],[111]⟩,⟨[154,345,362],[121,124,69]⟩,⟨[346,361],[46]⟩,⟨[348,430],[492]⟩,⟨[90],[]⟩,⟨[120],[]⟩] [(92,470),(123,471),(124,472),(125,473),(126,474),(139,475),(140,476),(141,477),(142,478),(173,479),(174,480),(363,481),(364,482),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(413,483),(414,484)]) (.leaf [⟨[188],[]⟩,⟨[222],[]⟩,⟨[154,346,361],[122,123,46]⟩,⟨[90],[]⟩,⟨[105],[]⟩,⟨[120],[]⟩] [(92,470),(123,426),(124,427),(125,428),(126,429),(139,430),(140,431),(141,432),(142,433),(173,479),(174,480),(345,489),(347,436),(348,437),(362,490),(363,481),(364,482),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(413,483),(414,484),(429,438),(430,439)])) (.leaf [⟨[188],[]⟩,⟨[105,429],[438]⟩,⟨[222,430],[112]⟩,⟨[86],[]⟩,⟨[90],[]⟩,⟨[120],[]⟩] [(92,470),(123,471),(124,472),(125,473),(126,474),(139,475),(140,476),(141,477),(142,478),(154,491),(173,479),(174,480),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(413,483),(414,484)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt53 : planOK domain (clauses b0) (limit marks) t53 [90] [158,157,107,108,91,106,89] = true := by decide
private def t54 : Plan := (.split 120 (.leaf [⟨[154,429,348],[127,497,485]⟩,⟨[188,379,347],[117,113,487]⟩,⟨[361,382],[498]⟩,⟨[380,395],[50]⟩,⟨[398,396],[499]⟩,⟨[90],[]⟩,⟨[158],[]⟩] [(86,493),(92,399),(105,435),(123,329),(124,264),(125,473),(126,72),(139,231),(140,297),(141,477),(142,137),(173,479),(174,84),(222,494),(345,495),(346,55),(362,56),(363,481),(364,482),(381,57),(397,58),(413,483),(414,484),(430,496)]) (.leaf [⟨[188,347],[113]⟩,⟨[154,361],[123]⟩,⟨[429,348],[485]⟩,⟨[90],[]⟩,⟨[120],[]⟩,⟨[158],[]⟩] [(86,493),(92,399),(105,435),(123,329),(124,264),(125,211),(126,72),(139,231),(140,297),(141,198),(142,137),(173,479),(174,84),(222,494),(345,495),(346,55),(362,56),(363,481),(364,482),(379,188),(380,189),(381,57),(382,191),(395,192),(396,193),(397,58),(398,195),(413,483),(414,484),(430,496)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt54 : planOK domain (clauses b0) (limit marks) t54 [158,90] [157,107,108,91,106,89] = true := by decide
private def t52 : Plan := .split 158 t53 t54
private theorem okt52 : planOK domain (clauses b0) (limit marks) t52 [90] [157,107,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt53,okt54⟩
private def t55 : Plan := (.split 120 (.leaf [⟨[154,430,348],[128,504,492]⟩,⟨[188,379,347],[117,113,487]⟩,⟨[361,381],[104]⟩,⟨[380,395],[50]⟩,⟨[397,396],[505]⟩,⟨[90],[]⟩,⟨[157],[]⟩] [(86,500),(92,398),(105,434),(123,328),(124,263),(125,164),(126,474),(139,230),(140,296),(141,93),(142,478),(158,94),(173,95),(174,480),(222,501),(345,502),(346,96),(362,97),(363,481),(364,482),(382,98),(398,99),(413,483),(414,484),(429,503)]) (.leaf [⟨[188,347],[113]⟩,⟨[154,361],[123]⟩,⟨[430,348],[492]⟩,⟨[90],[]⟩,⟨[120],[]⟩,⟨[157],[]⟩] [(86,500),(92,398),(105,434),(123,328),(124,263),(125,164),(126,203),(139,230),(140,296),(141,93),(142,206),(158,94),(173,95),(174,480),(222,501),(345,502),(346,96),(362,97),(363,481),(364,482),(379,188),(380,189),(381,190),(382,98),(395,192),(396,193),(397,194),(398,99),(413,483),(414,484),(429,503)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt55 : planOK domain (clauses b0) (limit marks) t55 [157,90] [107,108,91,106,89] = true := by decide
private def t51 : Plan := .split 157 t52 t55
private theorem okt51 : planOK domain (clauses b0) (limit marks) t51 [90] [107,108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt52,okt55⟩
private def t56 : Plan := (.leaf [⟨[86,348,429],[217,510,485]⟩,⟨[120,379,381],[188,190,390]⟩,⟨[222,397,382],[107,106,52]⟩,⟨[361,395],[370]⟩,⟨[398,430],[511]⟩,⟨[90],[]⟩,⟨[107],[]⟩] [(92,470),(105,425),(123,356),(124,472),(125,357),(126,358),(139,359),(140,476),(141,360),(142,361),(154,506),(157,362),(158,363),(173,364),(174,365),(188,507),(345,366),(346,367),(347,508),(362,509),(363,481),(364,482),(380,368),(396,369),(413,483),(414,484)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt56 : planOK domain (clauses b0) (limit marks) t56 [107,90] [108,91,106,89] = true := by decide
private def t50 : Plan := .split 107 t51 t56
private theorem okt50 : planOK domain (clauses b0) (limit marks) t50 [90] [108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt51,okt56⟩
private def t4 : Plan := .split 90 t5 t50
private theorem okt4 : planOK domain (clauses b0) (limit marks) t4 [] [108,91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt5,okt50⟩
private def t57 : Plan := (.split 90 (.split 86 (.split 120 (.split 222 (.split 123 (.split 139 (.leaf [⟨[154,413,430],[125,128,53]⟩,⟨[188,364,347],[116,113,47]⟩,⟨[381,398],[51]⟩,⟨[382,397],[52]⟩,⟨[348,363],[48]⟩,⟨[396,361],[529]⟩,⟨[414,429],[54]⟩,⟨[362,380],[530]⟩,⟨[108],[]⟩] [(92,512),(105,513),(107,514),(124,515),(125,516),(126,517),(140,518),(141,519),(142,520),(157,521),(158,522),(173,523),(174,524),(345,525),(346,526),(379,527),(395,528)]) (.leaf [⟨[154,413,430],[125,128,53]⟩,⟨[188,380,361],[118,533,534]⟩,⟨[347,397],[253]⟩,⟨[398,414],[535]⟩,⟨[429,362],[536]⟩,⟨[108],[]⟩,⟨[139],[]⟩] [(92,512),(105,430),(107,359),(124,515),(125,516),(126,517),(140,293),(141,228),(142,229),(157,230),(158,231),(173,232),(174,233),(345,525),(346,526),(348,234),(363,531),(364,235),(379,527),(381,236),(382,237),(395,528),(396,532)])) (.leaf [⟨[154,413,430],[125,128,53]⟩,⟨[188,396,361],[120,539,529]⟩,⟨[347,381],[349]⟩,⟨[382,414],[540]⟩,⟨[429,362],[536]⟩,⟨[108],[]⟩,⟨[123],[]⟩] [(92,512),(105,426),(107,356),(124,324),(125,325),(126,326),(139,327),(140,518),(141,519),(142,520),(157,328),(158,329),(173,330),(174,331),(345,525),(346,526),(348,332),(363,537),(364,333),(379,527),(380,538),(395,528),(397,334),(398,335)])) (.leaf [⟨[154,361],[123]⟩,⟨[123,139,348,363],[327,332,234,537,531,48]⟩,⟨[188,347,364],[113,116,47]⟩,⟨[380,362],[530]⟩,⟨[396],[]⟩,⟨[108],[]⟩,⟨[222],[]⟩] [(92,512),(105,513),(107,514),(124,515),(125,516),(126,517),(140,518),(141,519),(142,520),(157,521),(158,522),(173,523),(174,524),(345,525),(346,526),(379,527),(381,105),(382,106),(395,528),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)])) (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[222,414,429],[110,111,54]⟩,⟨[154,361,413],[123,125,543]⟩,⟨[348,363],[48]⟩,⟨[362,430],[544]⟩,⟨[108],[]⟩,⟨[120],[]⟩] [(92,512),(105,513),(107,514),(123,541),(124,515),(125,516),(126,517),(139,542),(140,518),(141,519),(142,520),(157,521),(158,522),(173,523),(174,524),(345,525),(346,526),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)])) (.leaf [⟨[154,413,430],[125,128,53]⟩,⟨[120,380,381],[189,190,548]⟩,⟨[222,414,429],[110,111,54]⟩,⟨[396,398],[549]⟩,⟨[382,397],[52]⟩,⟨[86],[]⟩,⟨[108],[]⟩] [(92,512),(105,513),(107,514),(123,545),(124,515),(125,516),(126,517),(139,546),(140,518),(141,519),(142,520),(157,521),(158,522),(173,523),(174,524),(188,547),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,527),(395,528)])) (.leaf [⟨[86,347,429],[216,554,555]⟩,⟨[120,380,381],[189,190,548]⟩,⟨[222,397,382],[107,106,52]⟩,⟨[361,396],[529]⟩,⟨[398,430],[511]⟩,⟨[90],[]⟩,⟨[108],[]⟩] [(92,470),(105,513),(107,514),(123,471),(124,472),(125,473),(126,474),(139,475),(140,476),(141,477),(142,478),(154,550),(157,521),(158,522),(173,479),(174,480),(188,551),(345,525),(346,526),(348,552),(362,553),(363,481),(364,482),(379,527),(395,528),(413,483),(414,484)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt57 : planOK domain (clauses b0) (limit marks) t57 [108] [91,106,89] = true := by decide
private def t3 : Plan := .split 108 t4 t57
private theorem okt3 : planOK domain (clauses b0) (limit marks) t3 [] [91,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt4,okt57⟩
private def t61 : Plan := (.split 222 (.split 86 (.split 108 (.split 120 (.leaf [⟨[154,413,430],[125,128,53]⟩,⟨[188,364,347],[116,113,47]⟩,⟨[381,398],[51]⟩,⟨[382,397],[52]⟩,⟨[348,363],[48]⟩,⟨[395,345],[573]⟩,⟨[414,429],[54]⟩,⟨[346,379],[574]⟩,⟨[91],[]⟩] [(90,556),(92,557),(107,558),(123,559),(125,560),(126,561),(139,562),(141,563),(142,564),(157,565),(158,566),(173,567),(174,568),(361,569),(362,570),(380,571),(396,572)]) (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[154,413,345],[125,121,575]⟩,⟨[348,363],[48]⟩,⟨[414,429],[54]⟩,⟨[346,430],[576]⟩,⟨[91],[]⟩,⟨[120],[]⟩] [(90,556),(92,557),(107,558),(123,559),(125,560),(126,561),(139,562),(141,563),(142,564),(157,565),(158,566),(173,567),(174,568),(361,569),(362,570),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)])) (.leaf [⟨[188,364,347],[116,113,47]⟩,⟨[120,381,398],[190,195,51]⟩,⟨[154,413,430],[125,128,53]⟩,⟨[382,397],[52]⟩,⟨[414,429],[54]⟩,⟨[91],[]⟩,⟨[108],[]⟩] [(90,556),(92,512),(107,514),(123,559),(125,516),(126,517),(139,562),(141,519),(142,520),(157,521),(158,522),(173,523),(174,524),(345,525),(346,526),(348,577),(361,569),(362,570),(363,578),(379,527),(380,571),(395,528),(396,572)])) (.split 120 (.leaf [⟨[108,379],[527]⟩,⟨[154,413,430],[125,128,53]⟩,⟨[381,398],[51]⟩,⟨[382,397],[52]⟩,⟨[414,429],[54]⟩,⟨[395],[]⟩,⟨[86],[]⟩,⟨[91],[]⟩] [(90,556),(92,557),(107,558),(123,559),(125,560),(126,561),(139,562),(141,563),(142,564),(157,565),(158,566),(173,567),(174,568),(188,579),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(380,571),(396,572)]) (.leaf [⟨[108],[]⟩,⟨[154,413,430],[125,128,53]⟩,⟨[414,429],[54]⟩,⟨[86],[]⟩,⟨[91],[]⟩,⟨[120],[]⟩] [(90,556),(92,557),(107,558),(123,559),(125,560),(126,561),(139,562),(141,563),(142,564),(157,565),(158,566),(173,567),(174,568),(188,579),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195)]))) (.split 86 (.split 108 (.leaf [⟨[120,379],[188]⟩,⟨[154,345],[121]⟩,⟨[188,364,347],[116,113,47]⟩,⟨[348,363],[48]⟩,⟨[346,395],[580]⟩,⟨[91],[]⟩,⟨[222],[]⟩] [(90,556),(92,557),(107,558),(123,559),(125,560),(126,561),(139,562),(141,563),(142,564),(157,565),(158,566),(173,567),(174,568),(361,569),(362,570),(380,571),(381,105),(382,106),(396,572),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)]) (.leaf [⟨[120],[]⟩,⟨[154],[]⟩,⟨[188,364,347],[116,113,47]⟩,⟨[91],[]⟩,⟨[108],[]⟩,⟨[222],[]⟩] [(90,556),(92,512),(107,514),(123,559),(125,516),(126,517),(139,562),(141,519),(142,520),(157,521),(158,522),(173,523),(174,524),(345,525),(346,526),(348,577),(361,569),(362,570),(363,578),(379,527),(380,571),(381,105),(382,106),(395,528),(396,572),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)])) (.leaf [⟨[154],[]⟩,⟨[108,379],[527]⟩,⟨[120,395],[192]⟩,⟨[86],[]⟩,⟨[91],[]⟩,⟨[222],[]⟩] [(90,556),(92,557),(107,558),(123,559),(125,560),(126,561),(139,562),(141,563),(142,564),(157,565),(158,566),(173,567),(174,568),(188,579),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(380,571),(381,105),(382,106),(396,572),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt61 : planOK domain (clauses b0) (limit marks) t61 [91] [140,124,105,106,89] = true := by decide
private def t62 : Plan := (.leaf [⟨[154,413,430],[125,128,53]⟩,⟨[188,364,397],[116,585,304]⟩,⟨[222,398,414],[108,110,376]⟩,⟨[379,345],[586]⟩,⟨[429,346],[587]⟩,⟨[91],[]⟩,⟨[140],[]⟩] [(86,581),(90,476),(92,395),(107,558),(108,518),(120,582),(123,559),(125,560),(126,561),(139,293),(141,294),(142,295),(157,296),(158,297),(173,298),(174,299),(347,300),(348,583),(361,569),(362,570),(363,301),(380,571),(381,302),(382,303),(395,584),(396,572)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt62 : planOK domain (clauses b0) (limit marks) t62 [140,91] [124,105,106,89] = true := by decide
private def t60 : Plan := .split 140 t61 t62
private theorem okt60 : planOK domain (clauses b0) (limit marks) t60 [91] [124,105,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt61,okt62⟩
private def t63 : Plan := (.leaf [⟨[154,413,430],[125,128,53]⟩,⟨[188,364,381],[116,592,271]⟩,⟨[222,382,414],[106,110,382]⟩,⟨[395,345],[573]⟩,⟨[429,346],[587]⟩,⟨[91],[]⟩,⟨[124],[]⟩] [(86,588),(90,472),(92,392),(107,558),(108,515),(120,589),(123,324),(125,261),(126,262),(139,562),(140,292),(141,563),(142,564),(157,263),(158,264),(173,265),(174,266),(347,267),(348,590),(361,569),(362,570),(363,268),(379,591),(380,571),(396,572),(397,269),(398,270)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt63 : planOK domain (clauses b0) (limit marks) t63 [124,91] [105,106,89] = true := by decide
private def t59 : Plan := .split 124 t60 t63
private theorem okt59 : planOK domain (clauses b0) (limit marks) t59 [91] [105,106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt60,okt63⟩
private def t64 : Plan := (.leaf [⟨[86,364,413],[221,597,440]⟩,⟨[120,379,381],[188,190,598]⟩,⟨[222,397,382],[107,106,52]⟩,⟨[346,395],[580]⟩,⟨[398,414],[461]⟩,⟨[91],[]⟩,⟨[105],[]⟩] [(90,556),(92,557),(107,425),(108,513),(123,426),(124,427),(125,428),(126,429),(139,430),(140,431),(141,432),(142,433),(154,593),(157,434),(158,435),(173,567),(174,568),(188,594),(345,595),(347,436),(348,437),(361,569),(362,570),(363,596),(380,571),(396,572),(429,438),(430,439)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt64 : planOK domain (clauses b0) (limit marks) t64 [105,91] [106,89] = true := by decide
private def t58 : Plan := .split 105 t59 t64
private theorem okt58 : planOK domain (clauses b0) (limit marks) t58 [91] [106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt59,okt64⟩
private def t2 : Plan := .split 91 t3 t58
private theorem okt2 : planOK domain (clauses b0) (limit marks) t2 [] [106,89] = true := Bool.and_eq_true_iff.mpr ⟨okt3,okt58⟩
private def t66 : Plan := (.split 92 (.split 86 (.split 120 (.split 157 (.split 158 (.split 154 (.leaf [⟨[188,379,396],[117,120,49]⟩,⟨[222,381,398],[105,108,51]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[380,395],[50]⟩,⟨[382,397],[52]⟩,⟨[364,429],[617]⟩,⟨[430,363],[618]⟩,⟨[106],[]⟩] [(90,599),(105,600),(107,601),(108,602),(123,603),(124,604),(125,605),(126,606),(139,607),(140,608),(141,609),(142,610),(173,611),(174,612),(347,613),(348,614),(413,615),(414,616)]) (.leaf [⟨[222,381,398],[105,108,51]⟩,⟨[188,364,380],[116,118,619]⟩,⟨[382,397],[52]⟩,⟨[379,396],[49]⟩,⟨[395,363],[620]⟩,⟨[106],[]⟩,⟨[154],[]⟩] [(90,599),(105,600),(107,601),(108,602),(123,603),(124,604),(125,605),(126,606),(139,607),(140,608),(141,609),(142,610),(173,611),(174,612),(345,121),(346,122),(347,613),(348,614),(361,123),(362,124),(413,125),(414,126),(429,127),(430,128)])) (.leaf [⟨[154,429,364],[127,624,617]⟩,⟨[188,379,363],[117,115,625]⟩,⟨[345,382],[61]⟩,⟨[380,395],[50]⟩,⟨[398,396],[499]⟩,⟨[106],[]⟩,⟨[158],[]⟩] [(90,599),(105,435),(107,363),(108,522),(123,329),(124,264),(125,605),(126,72),(139,231),(140,297),(141,609),(142,137),(173,611),(174,84),(222,621),(346,55),(347,613),(348,614),(361,622),(362,56),(381,57),(397,58),(413,615),(414,616),(430,623)])) (.leaf [⟨[154,430,364],[128,629,630]⟩,⟨[188,379,363],[117,115,625]⟩,⟨[345,381],[631]⟩,⟨[380,395],[50]⟩,⟨[397,396],[505]⟩,⟨[106],[]⟩,⟨[157],[]⟩] [(90,599),(105,434),(107,362),(108,521),(123,328),(124,263),(125,164),(126,606),(139,230),(140,296),(141,93),(142,610),(158,94),(173,95),(174,612),(222,626),(346,96),(347,613),(348,614),(361,627),(362,97),(382,98),(398,99),(413,615),(414,616),(429,628)])) (.split 154 (.leaf [⟨[188,364],[116]⟩,⟨[222,157,429],[626,111,628]⟩,⟨[345,362],[69]⟩,⟨[346,361,158],[46,55,622]⟩,⟨[363,430],[618]⟩,⟨[106],[]⟩,⟨[120],[]⟩] [(90,599),(105,600),(107,601),(108,602),(123,603),(124,604),(125,605),(126,606),(139,607),(140,608),(141,609),(142,610),(173,611),(174,612),(347,613),(348,614),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(413,615),(414,616)]) (.leaf [⟨[188,364],[116]⟩,⟨[222,157,158],[131,132,94]⟩,⟨[363],[]⟩,⟨[106],[]⟩,⟨[120],[]⟩,⟨[154],[]⟩] [(90,599),(105,600),(107,601),(108,602),(123,603),(124,604),(125,605),(126,606),(139,607),(140,608),(141,609),(142,610),(173,611),(174,612),(345,121),(346,122),(347,613),(348,614),(361,123),(362,124),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(413,125),(414,126),(429,127),(430,128)]))) (.leaf [⟨[188,379,396],[117,120,49]⟩,⟨[222,429,381],[111,105,635]⟩,⟨[120,380,395],[189,192,50]⟩,⟨[430,398],[636]⟩,⟨[397,382],[52]⟩,⟨[86],[]⟩,⟨[106],[]⟩] [(90,599),(105,600),(107,601),(108,602),(123,603),(124,604),(125,605),(126,606),(139,607),(140,608),(141,609),(142,610),(154,632),(157,633),(158,634),(173,611),(174,612),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(413,615),(414,616)])) (.leaf [⟨[86,345,380],[214,641,419]⟩,⟨[120,396,397],[193,194,467]⟩,⟨[222,381,398],[105,108,51]⟩,⟨[363,429],[642]⟩,⟨[382,430],[643]⟩,⟨[92],[]⟩,⟨[106],[]⟩] [(90,470),(105,600),(107,601),(108,512),(123,603),(124,392),(125,393),(126,394),(139,607),(140,395),(141,396),(142,397),(154,637),(157,398),(158,399),(173,400),(174,401),(188,638),(346,639),(347,613),(348,614),(361,402),(362,403),(364,640),(379,404),(395,405),(413,615),(414,616)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt66 : planOK domain (clauses b0) (limit marks) t66 [106] [91,89] = true := by decide
private def t67 : Plan := (.leaf [⟨[86,364,429],[221,648,617]⟩,⟨[120,379,381],[188,190,598]⟩,⟨[222,397,382],[107,106,52]⟩,⟨[345,395],[573]⟩,⟨[398,430],[636]⟩,⟨[91],[]⟩,⟨[106],[]⟩] [(90,556),(92,557),(105,600),(107,558),(108,602),(123,559),(124,604),(125,560),(126,561),(139,562),(140,608),(141,563),(142,564),(154,644),(157,565),(158,566),(173,567),(174,568),(188,645),(346,646),(347,613),(348,614),(361,569),(362,570),(363,647),(380,571),(396,572),(413,615),(414,616)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt67 : planOK domain (clauses b0) (limit marks) t67 [91,106] [89] = true := by decide
private def t65 : Plan := .split 91 t66 t67
private theorem okt65 : planOK domain (clauses b0) (limit marks) t65 [106] [89] = true := Bool.and_eq_true_iff.mpr ⟨okt66,okt67⟩
private def t1 : Plan := .split 106 t2 t65
private theorem okt1 : planOK domain (clauses b0) (limit marks) t1 [] [89] = true := Bool.and_eq_true_iff.mpr ⟨okt2,okt65⟩
private def t72 : Plan := (.split 120 (.split 86 (.split 106 (.split 154 (.leaf [⟨[188,379,396],[117,120,49]⟩,⟨[222,381,398],[105,108,51]⟩,⟨[345,362],[69]⟩,⟨[346,361],[46]⟩,⟨[380,395],[50]⟩,⟨[382,397],[52]⟩,⟨[348,413],[667]⟩,⟨[414,347],[668]⟩,⟨[89],[]⟩] [(90,649),(91,650),(92,651),(105,652),(123,653),(124,654),(125,655),(126,656),(139,657),(140,658),(141,659),(142,660),(157,661),(158,662),(363,663),(364,664),(429,665),(430,666)]) (.leaf [⟨[222,381,398],[105,108,51]⟩,⟨[188,379,347],[117,113,669]⟩,⟨[382,397],[52]⟩,⟨[380,395],[50]⟩,⟨[348,396],[670]⟩,⟨[89],[]⟩,⟨[154],[]⟩] [(90,649),(91,650),(92,651),(105,652),(123,653),(124,654),(125,655),(126,656),(139,657),(140,658),(141,659),(142,660),(157,661),(158,662),(345,121),(346,122),(361,123),(362,124),(363,663),(364,664),(413,125),(414,126),(429,127),(430,128)])) (.leaf [⟨[154,345,362],[121,124,69]⟩,⟨[188,379,396],[117,120,49]⟩,⟨[222,381,398],[105,108,51]⟩,⟨[380,395],[50]⟩,⟨[382,397],[52]⟩,⟨[89],[]⟩,⟨[106],[]⟩] [(90,599),(91,650),(92,651),(105,600),(123,603),(124,604),(125,605),(126,606),(139,607),(140,608),(141,609),(142,610),(157,661),(158,662),(346,671),(347,613),(348,614),(361,672),(363,663),(364,664),(413,615),(414,616),(429,665),(430,666)])) (.split 222 (.leaf [⟨[106,413],[615]⟩,⟨[188,379,396],[117,120,49]⟩,⟨[381,398],[51]⟩,⟨[382,397],[52]⟩,⟨[380,395],[50]⟩,⟨[414],[]⟩,⟨[86],[]⟩,⟨[89],[]⟩] [(90,649),(91,650),(92,651),(105,652),(123,653),(124,654),(125,655),(126,656),(139,657),(140,658),(141,659),(142,660),(154,673),(157,661),(158,662),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(429,665),(430,666)]) (.leaf [⟨[106],[]⟩,⟨[188,379,396],[117,120,49]⟩,⟨[380,395],[50]⟩,⟨[86],[]⟩,⟨[89],[]⟩,⟨[222],[]⟩] [(90,649),(91,650),(92,651),(105,652),(123,653),(124,654),(125,655),(126,656),(139,657),(140,658),(141,659),(142,660),(154,673),(157,661),(158,662),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(381,105),(382,106),(397,107),(398,108),(413,109),(414,110),(429,111),(430,112)]))) (.split 86 (.split 106 (.leaf [⟨[188,347],[113]⟩,⟨[222,413],[109]⟩,⟨[154,345,362],[121,124,69]⟩,⟨[346,361],[46]⟩,⟨[348,414],[674]⟩,⟨[89],[]⟩,⟨[120],[]⟩] [(90,649),(91,650),(92,651),(105,652),(123,653),(124,654),(125,655),(126,656),(139,657),(140,658),(141,659),(142,660),(157,661),(158,662),(363,663),(364,664),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(429,665),(430,666)]) (.leaf [⟨[188],[]⟩,⟨[222],[]⟩,⟨[154,345,362],[121,124,69]⟩,⟨[89],[]⟩,⟨[106],[]⟩,⟨[120],[]⟩] [(90,599),(91,650),(92,651),(105,600),(123,603),(124,604),(125,605),(126,606),(139,607),(140,608),(141,609),(142,610),(157,661),(158,662),(346,671),(347,613),(348,614),(361,672),(363,663),(364,664),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(413,615),(414,616),(429,665),(430,666)])) (.leaf [⟨[188],[]⟩,⟨[106,413],[615]⟩,⟨[222,414],[110]⟩,⟨[86],[]⟩,⟨[89],[]⟩,⟨[120],[]⟩] [(90,649),(91,650),(92,651),(105,652),(123,653),(124,654),(125,655),(126,656),(139,657),(140,658),(141,659),(142,660),(154,673),(157,661),(158,662),(345,214),(346,215),(347,216),(348,217),(361,218),(362,219),(363,220),(364,221),(379,188),(380,189),(381,190),(382,191),(395,192),(396,193),(397,194),(398,195),(429,665),(430,666)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt72 : planOK domain (clauses b0) (limit marks) t72 [89] [174,173,108,107] = true := by decide
private def t73 : Plan := (.split 120 (.leaf [⟨[154,413,348],[125,679,667]⟩,⟨[188,379,347],[117,113,669]⟩,⟨[362,382],[680]⟩,⟨[380,395],[50]⟩,⟨[398,396],[449]⟩,⟨[89],[]⟩,⟨[174],[]⟩] [(86,675),(90,480),(91,568),(92,401),(105,652),(106,612),(123,331),(124,266),(125,655),(126,83),(139,233),(140,299),(141,659),(142,138),(157,661),(158,84),(222,676),(345,86),(346,677),(361,87),(363,663),(364,664),(381,88),(397,89),(414,678),(429,665),(430,666)]) (.leaf [⟨[188,347],[113]⟩,⟨[154,362],[124]⟩,⟨[413,348],[667]⟩,⟨[89],[]⟩,⟨[120],[]⟩,⟨[174],[]⟩] [(86,675),(90,480),(91,568),(92,401),(105,652),(106,612),(123,331),(124,266),(125,212),(126,83),(139,233),(140,299),(141,199),(142,138),(157,661),(158,84),(222,676),(345,86),(346,677),(361,87),(363,663),(364,664),(379,188),(380,189),(381,88),(382,191),(395,192),(396,193),(397,89),(398,195),(414,678),(429,665),(430,666)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt73 : planOK domain (clauses b0) (limit marks) t73 [174,89] [173,108,107] = true := by decide
private def t71 : Plan := .split 174 t72 t73
private theorem okt71 : planOK domain (clauses b0) (limit marks) t71 [89] [173,108,107] = true := Bool.and_eq_true_iff.mpr ⟨okt72,okt73⟩
private def t74 : Plan := (.split 120 (.leaf [⟨[154,414,348],[126,685,674]⟩,⟨[188,379,347],[117,113,669]⟩,⟨[362,381],[150]⟩,⟨[380,395],[50]⟩,⟨[397,396],[456]⟩,⟨[89],[]⟩,⟨[173],[]⟩] [(86,681),(90,479),(91,567),(92,400),(105,652),(106,611),(123,330),(124,265),(125,165),(126,656),(139,232),(140,298),(141,63),(142,660),(157,95),(158,662),(174,85),(222,682),(345,45),(346,683),(361,145),(363,663),(364,664),(382,146),(398,80),(413,684),(429,665),(430,666)]) (.leaf [⟨[188,347],[113]⟩,⟨[154,362],[124]⟩,⟨[414,348],[674]⟩,⟨[89],[]⟩,⟨[120],[]⟩,⟨[173],[]⟩] [(86,681),(90,479),(91,567),(92,400),(105,652),(106,611),(123,330),(124,265),(125,165),(126,204),(139,232),(140,298),(141,63),(142,207),(157,95),(158,662),(174,85),(222,682),(345,45),(346,683),(361,145),(363,663),(364,664),(379,188),(380,189),(381,190),(382,146),(395,192),(396,193),(397,194),(398,80),(413,684),(429,665),(430,666)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt74 : planOK domain (clauses b0) (limit marks) t74 [173,89] [108,107] = true := by decide
private def t70 : Plan := .split 173 t71 t74
private theorem okt70 : planOK domain (clauses b0) (limit marks) t70 [89] [108,107] = true := Bool.and_eq_true_iff.mpr ⟨okt71,okt74⟩
private def t75 : Plan := (.leaf [⟨[86,347,413],[216,690,691]⟩,⟨[120,380,381],[189,190,548]⟩,⟨[222,397,382],[107,106,52]⟩,⟨[362,396],[692]⟩,⟨[398,414],[693]⟩,⟨[89],[]⟩,⟨[108],[]⟩] [(90,649),(91,650),(92,512),(105,513),(106,602),(123,653),(124,515),(125,516),(126,517),(139,657),(140,518),(141,519),(142,520),(154,686),(157,521),(158,522),(173,523),(174,524),(188,687),(345,525),(346,526),(348,688),(361,689),(363,663),(364,664),(379,527),(395,528),(429,665),(430,666)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt75 : planOK domain (clauses b0) (limit marks) t75 [108,89] [107] = true := by decide
private def t69 : Plan := .split 108 t70 t75
private theorem okt69 : planOK domain (clauses b0) (limit marks) t69 [89] [107] = true := Bool.and_eq_true_iff.mpr ⟨okt70,okt75⟩
private def t76 : Plan := (.leaf [⟨[86,348,413],[217,698,667]⟩,⟨[120,379,381],[188,190,390]⟩,⟨[222,397,382],[107,106,52]⟩,⟨[362,395],[699]⟩,⟨[398,414],[693]⟩,⟨[89],[]⟩,⟨[107],[]⟩] [(90,649),(91,558),(92,651),(105,425),(106,601),(108,514),(123,356),(124,654),(125,357),(126,358),(139,359),(140,658),(141,360),(142,361),(154,694),(157,362),(158,363),(173,364),(174,365),(188,695),(345,366),(346,367),(347,696),(361,697),(363,663),(364,664),(380,368),(396,369),(429,665),(430,666)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt76 : planOK domain (clauses b0) (limit marks) t76 [107,89] [] = true := by decide
private def t68 : Plan := .split 107 t69 t76
private theorem okt68 : planOK domain (clauses b0) (limit marks) t68 [89] [] = true := Bool.and_eq_true_iff.mpr ⟨okt69,okt76⟩
private def t0 : Plan := .split 89 t1 t68
private theorem okt0 : planOK domain (clauses b0) (limit marks) t0 [] [] = true := Bool.and_eq_true_iff.mpr ⟨okt1,okt68⟩
def data : Deck := ⟨domain,b0,[(87,0),(88,1),(93,2),(94,3),(103,4),(104,5),(109,6),(110,7),(121,8),(122,9),(137,10),(138,11),(155,12),(156,13),(171,14),(172,15),(189,16),(190,17),(205,18),(206,19),(342,20),(343,21),(344,22),(349,23),(350,24),(359,25),(360,26),(365,27),(366,28),(376,29),(377,30),(378,31),(393,32),(394,33),(410,34),(411,35),(412,36),(427,37),(428,38),(444,39),(445,40),(446,41),(461,42),(462,43),(478,44)],t0⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ok : accepts marks data = true := by
  unfold accepts
  simp only [Bool.and_eq_true]
  exact ⟨⟨okb0,by decide⟩,okt0⟩
end Deck0
end Pentagon64Finite.Weighted
namespace Pentagon64Finite.Weighted
namespace Deck1
private def marks : Fin 5 → Bool := ![true,false,false,false,false]
private def domain : List Nat := [89,90,91,92,123,124,139,140,141,142,154,157,158,173,174,188,222,345,346,379,380,397,398]
private def b3 : Bank := .block 0 [
⟨[87],[rim 0,rim 1,rim 7,rim 5]⟩,
⟨[88],[rim 0,rim 1,rim 8,rim 5]⟩,
⟨[93],[rim 0,rim 4,rim 13,rim 5]⟩,
⟨[94],[rim 0,rim 4,rim 14,rim 5]⟩,
⟨[120],[rim 0,rim 1,rim 8,rim 7]⟩,
⟨[121],[rim 1,rim 2,rim 9,rim 7]⟩,
⟨[122],[rim 1,rim 2,rim 10,rim 7]⟩,
⟨[125],[rim 0,rim 4,rim 13,rim 7]⟩,
⟨[126],[rim 0,rim 4,rim 14,rim 7]⟩,
⟨[137],[rim 0,rim 4,rim 3,rim 2,rim 9,rim 8,rim 1,rim 7]⟩,
⟨[138],[rim 0,rim 4,rim 3,rim 2,rim 10,rim 8,rim 1,rim 7]⟩,
⟨[155],[rim 0,rim 4,rim 3,rim 11,rim 9,rim 2,rim 1,rim 7]⟩,
⟨[156],[rim 0,rim 4,rim 3,rim 12,rim 9,rim 2,rim 1,rim 7]⟩,
⟨[171],[rim 0,rim 4,rim 3,rim 11,rim 10,rim 2,rim 1,rim 7]⟩,
⟨[172],[rim 0,rim 4,rim 3,rim 12,rim 10,rim 2,rim 1,rim 7]⟩,
⟨[189],[rim 0,rim 4,rim 13,rim 11,rim 3,rim 2,rim 1,rim 7]⟩,
⟨[190],[rim 0,rim 4,rim 14,rim 11,rim 3,rim 2,rim 1,rim 7]⟩,
⟨[205],[rim 0,rim 4,rim 13,rim 12,rim 3,rim 2,rim 1,rim 7]⟩,
⟨[206],[rim 0,rim 4,rim 14,rim 12,rim 3,rim 2,rim 1,rim 7]⟩,
⟨[343],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,tipNode 5 7,rim 5]⟩,
⟨[344],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,tipNode 5 8,rim 5]⟩,
⟨[347],[rim 0,rim 5,tipNode 5 11,rim 11,rim 3,rim 2,rim 1,rim 7]⟩,
⟨[348],[rim 0,rim 5,tipNode 5 12,rim 12,rim 3,rim 2,rim 1,rim 7]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb3 : bankOK marks b3 = true := by decide
private def b4 : Bank := .block 23 [
⟨[349],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 5 13,rim 5]⟩,
⟨[350],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,tipNode 5 14,rim 5]⟩,
⟨[376],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,tipNode 7 8,rim 7]⟩,
⟨[377],[rim 0,rim 1,rim 7,tipNode 7 9,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[378],[rim 0,rim 1,rim 7,tipNode 7 10,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[381],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 7 13,rim 7]⟩,
⟨[382],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,tipNode 7 14,rim 7]⟩,
⟨[393],[rim 0,rim 1,rim 8,tipNode 8 9,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[394],[rim 0,rim 1,rim 8,tipNode 8 10,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[395],[rim 0,rim 4,rim 3,rim 11,tipNode 8 11,rim 8,rim 1,rim 7]⟩,
⟨[396],[rim 0,rim 4,rim 3,rim 12,tipNode 8 12,rim 8,rim 1,rim 7]⟩,
⟨[410],[rim 2,rim 9,tipNode 9 10,rim 10]⟩,
⟨[411],[rim 0,rim 1,rim 2,rim 9,tipNode 9 11,rim 11,rim 3,rim 4]⟩,
⟨[412],[rim 0,rim 1,rim 2,rim 9,tipNode 9 12,rim 12,rim 3,rim 4]⟩,
⟨[413],[rim 0,rim 4,rim 13,tipNode 9 13,rim 9,rim 2,rim 1,rim 7]⟩,
⟨[414],[rim 0,rim 4,rim 14,tipNode 9 14,rim 9,rim 2,rim 1,rim 7]⟩,
⟨[427],[rim 0,rim 1,rim 2,rim 10,tipNode 10 11,rim 11,rim 3,rim 4]⟩,
⟨[428],[rim 0,rim 1,rim 2,rim 10,tipNode 10 12,rim 12,rim 3,rim 4]⟩,
⟨[429],[rim 0,rim 4,rim 13,tipNode 10 13,rim 10,rim 2,rim 1,rim 7]⟩,
⟨[430],[rim 0,rim 4,rim 14,tipNode 10 14,rim 10,rim 2,rim 1,rim 7]⟩,
⟨[444],[rim 3,rim 11,tipNode 11 12,rim 12]⟩,
⟨[445],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 11 13,rim 13,rim 4]⟩,
⟨[446],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 11 14,rim 14,rim 4]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb4 : bankOK marks b4 = true := by decide
private def b2 : Bank := .fork 23 b3 b4
private theorem okb2 : bankOK marks b2 = true := Bool.and_eq_true_iff.mpr ⟨okb3,okb4⟩
private def b6 : Bank := .block 46 [
⟨[461],[rim 0,rim 1,rim 2,rim 3,rim 12,tipNode 12 13,rim 13,rim 4]⟩,
⟨[462],[rim 0,rim 1,rim 2,rim 3,rim 12,tipNode 12 14,rim 14,rim 4]⟩,
⟨[478],[rim 4,rim 13,tipNode 13 14,rim 14]⟩,
⟨[188,379],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 11,tipNode 7 11,rim 7]⟩,
⟨[222,397],[rim 0,rim 4,rim 14,rim 13,tipNode 8 13,rim 8,rim 1,rim 7]⟩,
⟨[154,345],[rim 0,rim 4,rim 3,rim 2,rim 10,rim 9,tipNode 5 9,rim 5]⟩,
⟨[154,346],[rim 0,rim 4,rim 3,rim 2,rim 9,rim 10,tipNode 5 10,rim 5]⟩,
⟨[141,379],[rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 4,rim 13,rim 8]⟩,
⟨[141,380],[rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 4,rim 13,rim 8]⟩,
⟨[222,398],[rim 0,rim 4,rim 13,rim 14,tipNode 8 14,rim 8,rim 1,rim 7]⟩,
⟨[90,141],[rim 0,rim 4,rim 13,rim 8,rim 1,rim 2,rim 10,rim 5]⟩,
⟨[90,379],[rim 0,rim 5,rim 10,rim 2,rim 3,rim 11,tipNode 7 11,rim 7]⟩,
⟨[90,380],[rim 0,rim 5,rim 10,rim 2,rim 3,rim 12,tipNode 7 12,rim 7]⟩,
⟨[154,158],[rim 0,rim 4,rim 14,rim 9,rim 10,rim 2,rim 1,rim 7]⟩,
⟨[158,222],[rim 0,rim 4,rim 13,rim 14,rim 9,rim 2,rim 1,rim 7]⟩,
⟨[158,346],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 10,tipNode 5 10,rim 5]⟩,
⟨[158,397],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[188,380],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 12,tipNode 7 12,rim 7]⟩,
⟨[158,345,398],[rim 0,rim 1,rim 8,tipNode 8 14,rim 14,rim 9,tipNode 5 9,rim 5]⟩,
⟨[90,142],[rim 0,rim 4,rim 14,rim 8,rim 1,rim 2,rim 10,rim 5]⟩,
⟨[141,142],[rim 4,rim 13,rim 8,rim 14]⟩,
⟨[142,158],[rim 0,rim 1,rim 8,rim 14,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[142,379],[rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 4,rim 14,rim 8]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb6 : bankOK marks b6 = true := by decide
private def b7 : Bank := .block 69 [
⟨[142,380],[rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 4,rim 14,rim 8]⟩,
⟨[90,173],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 10,rim 5]⟩,
⟨[141,173],[rim 0,rim 1,rim 8,rim 13,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[154,173],[rim 0,rim 4,rim 13,rim 10,rim 9,rim 2,rim 1,rim 7]⟩,
⟨[173,222],[rim 0,rim 4,rim 14,rim 13,rim 10,rim 2,rim 1,rim 7]⟩,
⟨[173,345],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 9,tipNode 5 9,rim 5]⟩,
⟨[173,398],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 14,tipNode 8 14,rim 8]⟩,
⟨[142,173,397],[rim 2,rim 3,rim 4,rim 14,rim 8,tipNode 8 13,rim 13,rim 10]⟩,
⟨[89,90],[rim 2,rim 9,rim 5,rim 10]⟩,
⟨[89,141],[rim 0,rim 4,rim 13,rim 8,rim 1,rim 2,rim 9,rim 5]⟩,
⟨[89,142],[rim 0,rim 4,rim 14,rim 8,rim 1,rim 2,rim 9,rim 5]⟩,
⟨[89,158],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 9,rim 5]⟩,
⟨[89,379],[rim 0,rim 5,rim 9,rim 2,rim 3,rim 11,tipNode 7 11,rim 7]⟩,
⟨[89,380],[rim 0,rim 5,rim 9,rim 2,rim 3,rim 12,tipNode 7 12,rim 7]⟩,
⟨[89,173,346],[rim 2,rim 3,rim 4,rim 13,rim 10,tipNode 5 10,rim 5,rim 9]⟩,
⟨[90,174],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 10,rim 5]⟩,
⟨[142,174],[rim 0,rim 1,rim 8,rim 14,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[154,174],[rim 0,rim 4,rim 14,rim 10,rim 9,rim 2,rim 1,rim 7]⟩,
⟨[158,174],[rim 2,rim 9,rim 14,rim 10]⟩,
⟨[173,174],[rim 4,rim 13,rim 10,rim 14]⟩,
⟨[174,222],[rim 0,rim 4,rim 13,rim 14,rim 10,rim 2,rim 1,rim 7]⟩,
⟨[174,345],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 9,tipNode 5 9,rim 5]⟩,
⟨[174,397],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 13,tipNode 8 13,rim 8]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb7 : bankOK marks b7 = true := by decide
private def b5 : Bank := .fork 69 b6 b7
private theorem okb5 : bankOK marks b5 = true := Bool.and_eq_true_iff.mpr ⟨okb6,okb7⟩
private def b1 : Bank := .fork 46 b2 b5
private theorem okb1 : bankOK marks b1 = true := Bool.and_eq_true_iff.mpr ⟨okb2,okb5⟩
private def b10 : Bank := .block 92 [
⟨[174,346,398],[rim 0,rim 1,rim 8,tipNode 8 14,rim 14,rim 10,tipNode 5 10,rim 5]⟩,
⟨[89,157],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 9,rim 5]⟩,
⟨[141,157],[rim 0,rim 1,rim 8,rim 13,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[154,157],[rim 0,rim 4,rim 13,rim 9,rim 10,rim 2,rim 1,rim 7]⟩,
⟨[157,158],[rim 4,rim 13,rim 9,rim 14]⟩,
⟨[157,173],[rim 2,rim 9,rim 13,rim 10]⟩,
⟨[157,222],[rim 0,rim 4,rim 14,rim 13,rim 9,rim 2,rim 1,rim 7]⟩,
⟨[157,346],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 10,tipNode 5 10,rim 5]⟩,
⟨[157,398],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 14,tipNode 8 14,rim 8]⟩,
⟨[157,345,397],[rim 0,rim 1,rim 8,tipNode 8 13,rim 13,rim 9,tipNode 5 9,rim 5]⟩,
⟨[89,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[90,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[140,141],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 8,rim 13,rim 4]⟩,
⟨[140,142],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 8,rim 14,rim 4]⟩,
⟨[140,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[140,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[140,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[140,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[140,188],[rim 0,rim 4,rim 3,rim 11,rim 12,rim 8,rim 1,rim 7]⟩,
⟨[140,379],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 11,tipNode 7 11,rim 7]⟩,
⟨[140,380,398],[rim 0,rim 4,rim 14,tipNode 8 14,rim 8,rim 12,tipNode 7 12,rim 7]⟩,
⟨[89,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[90,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 10,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb10 : bankOK marks b10 = true := by decide
private def b11 : Bank := .block 115 [
⟨[139,140],[rim 3,rim 11,rim 8,rim 12]⟩,
⟨[139,141],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 8,rim 13,rim 4]⟩,
⟨[139,142],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 8,rim 14,rim 4]⟩,
⟨[139,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[139,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[139,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[139,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[139,188],[rim 0,rim 4,rim 3,rim 12,rim 11,rim 8,rim 1,rim 7]⟩,
⟨[139,380],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 12,tipNode 7 12,rim 7]⟩,
⟨[139,379,398],[rim 0,rim 4,rim 14,tipNode 8 14,rim 8,rim 11,tipNode 7 11,rim 7]⟩,
⟨[89,91],[rim 0,rim 1,rim 2,rim 9,rim 5,rim 11,rim 3,rim 4]⟩,
⟨[90,91],[rim 0,rim 1,rim 2,rim 10,rim 5,rim 11,rim 3,rim 4]⟩,
⟨[91,139],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 11,rim 5]⟩,
⟨[91,140],[rim 0,rim 5,rim 11,rim 3,rim 12,rim 8,rim 1,rim 7]⟩,
⟨[91,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[91,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[91,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 11,rim 5]⟩,
⟨[91,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 11,rim 5]⟩,
⟨[91,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 11,rim 5]⟩,
⟨[91,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 11,rim 5]⟩,
⟨[91,188],[rim 0,rim 5,rim 11,rim 12,rim 3,rim 2,rim 1,rim 7]⟩,
⟨[91,380],[rim 0,rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 11,rim 5]⟩,
⟨[91,346,379],[rim 1,rim 2,rim 10,tipNode 5 10,rim 5,rim 11,tipNode 7 11,rim 7]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb11 : bankOK marks b11 = true := by decide
private def b9 : Bank := .fork 115 b10 b11
private theorem okb9 : bankOK marks b9 = true := Bool.and_eq_true_iff.mpr ⟨okb10,okb11⟩
private def b13 : Bank := .block 138 [
⟨[89,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[90,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[124,140],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 12,rim 7]⟩,
⟨[124,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[124,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[124,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 12,rim 7]⟩,
⟨[124,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 12,rim 7]⟩,
⟨[124,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 12,rim 7]⟩,
⟨[124,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 12,rim 7]⟩,
⟨[124,345],[rim 0,rim 5,tipNode 5 9,rim 9,rim 2,rim 3,rim 12,rim 7]⟩,
⟨[124,346],[rim 0,rim 5,tipNode 5 10,rim 10,rim 2,rim 3,rim 12,rim 7]⟩,
⟨[124,397],[rim 1,rim 7,rim 12,rim 3,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[124,398],[rim 1,rim 7,rim 12,rim 3,rim 4,rim 14,tipNode 8 14,rim 8]⟩,
⟨[124,139,379],[rim 1,rim 2,rim 3,rim 12,rim 7,tipNode 7 11,rim 11,rim 8]⟩,
⟨[91,124,379],[rim 0,rim 4,rim 3,rim 12,rim 7,tipNode 7 11,rim 11,rim 5]⟩,
⟨[89,92],[rim 0,rim 1,rim 2,rim 9,rim 5,rim 12,rim 3,rim 4]⟩,
⟨[90,92],[rim 0,rim 1,rim 2,rim 10,rim 5,rim 12,rim 3,rim 4]⟩,
⟨[91,92],[rim 3,rim 11,rim 5,rim 12]⟩,
⟨[92,124],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 12,rim 5]⟩,
⟨[92,139],[rim 0,rim 5,rim 12,rim 3,rim 11,rim 8,rim 1,rim 7]⟩,
⟨[92,140],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 12,rim 5]⟩,
⟨[92,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 12,rim 5]⟩,
⟨[92,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 12,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb13 : bankOK marks b13 = true := by decide
private def b14 : Bank := .block 161 [
⟨[92,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 12,rim 5]⟩,
⟨[92,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 12,rim 5]⟩,
⟨[92,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 12,rim 5]⟩,
⟨[92,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 12,rim 5]⟩,
⟨[92,188],[rim 0,rim 5,rim 12,rim 11,rim 3,rim 2,rim 1,rim 7]⟩,
⟨[92,379],[rim 0,rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 12,rim 5]⟩,
⟨[92,346,380],[rim 1,rim 2,rim 10,tipNode 5 10,rim 5,rim 12,tipNode 7 12,rim 7]⟩,
⟨[89,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[90,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[91,123],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 11,rim 5]⟩,
⟨[123,124],[rim 3,rim 11,rim 7,rim 12]⟩,
⟨[123,139],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 11,rim 7]⟩,
⟨[123,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[123,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[123,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 11,rim 7]⟩,
⟨[123,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 11,rim 7]⟩,
⟨[123,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 11,rim 7]⟩,
⟨[123,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 11,rim 7]⟩,
⟨[123,345],[rim 0,rim 5,tipNode 5 9,rim 9,rim 2,rim 3,rim 11,rim 7]⟩,
⟨[123,346],[rim 0,rim 5,tipNode 5 10,rim 10,rim 2,rim 3,rim 11,rim 7]⟩,
⟨[123,397],[rim 1,rim 7,rim 11,rim 3,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[123,398],[rim 1,rim 7,rim 11,rim 3,rim 4,rim 14,tipNode 8 14,rim 8]⟩,
⟨[123,140,380],[rim 1,rim 2,rim 3,rim 11,rim 7,tipNode 7 12,rim 12,rim 8]⟩,
⟨[92,123,380],[rim 0,rim 4,rim 3,rim 11,rim 7,tipNode 7 12,rim 12,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb14 : bankOK marks b14 = true := by decide
private def b12 : Bank := .fork 161 b13 b14
private theorem okb12 : bankOK marks b12 = true := Bool.and_eq_true_iff.mpr ⟨okb13,okb14⟩
private def b8 : Bank := .fork 138 b9 b12
private theorem okb8 : bankOK marks b8 = true := Bool.and_eq_true_iff.mpr ⟨okb9,okb12⟩
private def b0 : Bank := .fork 92 b1 b8
private theorem okb0 : bankOK marks b0 = true := Bool.and_eq_true_iff.mpr ⟨okb1,okb8⟩
private def t13 : Plan := (.split 141 (.split 154 (.leaf [⟨[188,379],[49]⟩,⟨[222,397],[50]⟩,⟨[345],[]⟩,⟨[346],[]⟩,⟨[380],[]⟩,⟨[398],[]⟩] []) (.leaf [⟨[188,379],[49]⟩,⟨[222,397],[50]⟩,⟨[380],[]⟩,⟨[398],[]⟩,⟨[154],[]⟩] [(345,51),(346,52)])) (.split 154 (.split 222 (.leaf [⟨[188],[]⟩,⟨[345],[]⟩,⟨[346],[]⟩,⟨[397],[]⟩,⟨[398],[]⟩,⟨[141],[]⟩] [(379,53),(380,54)]) (.leaf [⟨[188],[]⟩,⟨[345],[]⟩,⟨[346],[]⟩,⟨[141],[]⟩,⟨[222],[]⟩] [(379,53),(380,54),(397,50),(398,55)])) (.split 222 (.leaf [⟨[188],[]⟩,⟨[397],[]⟩,⟨[398],[]⟩,⟨[141],[]⟩,⟨[154],[]⟩] [(345,51),(346,52),(379,53),(380,54)]) (.leaf [⟨[188],[]⟩,⟨[141],[]⟩,⟨[154],[]⟩,⟨[222],[]⟩] [(345,51),(346,52),(379,53),(380,54),(397,50),(398,55)]))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt13 : planOK domain (clauses b0) (limit marks) t13 [] [90,158,142,173,89,174,157,140,139,91,124,92,123] = true := by decide
private def t14 : Plan := (.split 154 (.split 222 (.leaf [⟨[188],[]⟩,⟨[345],[]⟩,⟨[346],[]⟩,⟨[397],[]⟩,⟨[398],[]⟩,⟨[90],[]⟩] [(141,56),(379,57),(380,58)]) (.leaf [⟨[188],[]⟩,⟨[345],[]⟩,⟨[346],[]⟩,⟨[90],[]⟩,⟨[222],[]⟩] [(141,56),(379,57),(380,58),(397,50),(398,55)])) (.split 222 (.leaf [⟨[188],[]⟩,⟨[397],[]⟩,⟨[398],[]⟩,⟨[90],[]⟩,⟨[154],[]⟩] [(141,56),(345,51),(346,52),(379,57),(380,58)]) (.leaf [⟨[188],[]⟩,⟨[90],[]⟩,⟨[154],[]⟩,⟨[222],[]⟩] [(141,56),(345,51),(346,52),(379,57),(380,58),(397,50),(398,55)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt14 : planOK domain (clauses b0) (limit marks) t14 [90] [158,142,173,89,174,157,140,139,91,124,92,123] = true := by decide
private def t12 : Plan := .split 90 t13 t14
private theorem okt12 : planOK domain (clauses b0) (limit marks) t12 [] [158,142,173,89,174,157,140,139,91,124,92,123] = true := Bool.and_eq_true_iff.mpr ⟨okt13,okt14⟩
private def t15 : Plan := (.leaf [⟨[188,380],[63]⟩,⟨[90,141,379],[56,57,53]⟩,⟨[398,345],[64]⟩,⟨[158],[]⟩] [(154,59),(222,60),(346,61),(397,62)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt15 : planOK domain (clauses b0) (limit marks) t15 [158] [142,173,89,174,157,140,139,91,124,92,123] = true := by decide
private def t11 : Plan := .split 158 t12 t15
private theorem okt11 : planOK domain (clauses b0) (limit marks) t11 [] [142,173,89,174,157,140,139,91,124,92,123] = true := Bool.and_eq_true_iff.mpr ⟨okt12,okt15⟩
private def t16 : Plan := (.split 154 (.split 222 (.leaf [⟨[188],[]⟩,⟨[345],[]⟩,⟨[346],[]⟩,⟨[397],[]⟩,⟨[398],[]⟩,⟨[142],[]⟩] [(90,65),(141,66),(158,67),(379,68),(380,69)]) (.leaf [⟨[188],[]⟩,⟨[345],[]⟩,⟨[346],[]⟩,⟨[142],[]⟩,⟨[222],[]⟩] [(90,65),(141,66),(158,60),(379,68),(380,69),(397,50),(398,55)])) (.split 222 (.leaf [⟨[188],[]⟩,⟨[397],[]⟩,⟨[398],[]⟩,⟨[142],[]⟩,⟨[154],[]⟩] [(90,65),(141,66),(158,59),(345,51),(346,52),(379,68),(380,69)]) (.leaf [⟨[188],[]⟩,⟨[142],[]⟩,⟨[154],[]⟩,⟨[222],[]⟩] [(90,65),(141,66),(158,59),(345,51),(346,52),(379,68),(380,69),(397,50),(398,55)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt16 : planOK domain (clauses b0) (limit marks) t16 [142] [173,89,174,157,140,139,91,124,92,123] = true := by decide
private def t10 : Plan := .split 142 t11 t16
private theorem okt10 : planOK domain (clauses b0) (limit marks) t10 [] [173,89,174,157,140,139,91,124,92,123] = true := Bool.and_eq_true_iff.mpr ⟨okt11,okt16⟩
private def t17 : Plan := (.leaf [⟨[188,379],[49]⟩,⟨[158,142,397],[67,62,76]⟩,⟨[346],[]⟩,⟨[380],[]⟩,⟨[173],[]⟩] [(90,70),(141,71),(154,72),(222,73),(345,74),(398,75)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt17 : planOK domain (clauses b0) (limit marks) t17 [173] [89,174,157,140,139,91,124,92,123] = true := by decide
private def t9 : Plan := .split 173 t10 t17
private theorem okt9 : planOK domain (clauses b0) (limit marks) t9 [] [89,174,157,140,139,91,124,92,123] = true := Bool.and_eq_true_iff.mpr ⟨okt10,okt17⟩
private def t18 : Plan := (.split 173 (.split 154 (.split 222 (.leaf [⟨[188],[]⟩,⟨[345],[]⟩,⟨[346],[]⟩,⟨[397],[]⟩,⟨[398],[]⟩,⟨[89],[]⟩] [(90,77),(141,78),(142,79),(158,80),(379,81),(380,82)]) (.leaf [⟨[188],[]⟩,⟨[345],[]⟩,⟨[346],[]⟩,⟨[89],[]⟩,⟨[222],[]⟩] [(90,77),(141,78),(142,79),(158,60),(379,81),(380,82),(397,50),(398,55)])) (.split 222 (.leaf [⟨[188],[]⟩,⟨[397],[]⟩,⟨[398],[]⟩,⟨[89],[]⟩,⟨[154],[]⟩] [(90,77),(141,78),(142,79),(158,59),(345,51),(346,52),(379,81),(380,82)]) (.leaf [⟨[188],[]⟩,⟨[89],[]⟩,⟨[154],[]⟩,⟨[222],[]⟩] [(90,77),(141,78),(142,79),(158,59),(345,51),(346,52),(379,81),(380,82),(397,50),(398,55)]))) (.leaf [⟨[188],[]⟩,⟨[397],[]⟩,⟨[89],[]⟩,⟨[173],[]⟩] [(90,70),(141,71),(142,79),(154,72),(158,80),(222,73),(345,74),(346,83),(379,81),(380,82),(398,75)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt18 : planOK domain (clauses b0) (limit marks) t18 [89] [174,157,140,139,91,124,92,123] = true := by decide
private def t8 : Plan := .split 89 t9 t18
private theorem okt8 : planOK domain (clauses b0) (limit marks) t8 [] [174,157,140,139,91,124,92,123] = true := Bool.and_eq_true_iff.mpr ⟨okt9,okt18⟩
private def t19 : Plan := (.leaf [⟨[188,380],[63]⟩,⟨[89,141,379],[78,81,53]⟩,⟨[398,346],[92]⟩,⟨[174],[]⟩] [(90,84),(142,85),(154,86),(158,87),(173,88),(222,89),(345,90),(397,91)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt19 : planOK domain (clauses b0) (limit marks) t19 [174] [157,140,139,91,124,92,123] = true := by decide
private def t7 : Plan := .split 174 t8 t19
private theorem okt7 : planOK domain (clauses b0) (limit marks) t7 [] [157,140,139,91,124,92,123] = true := Bool.and_eq_true_iff.mpr ⟨okt8,okt19⟩
private def t20 : Plan := (.leaf [⟨[188,379],[49]⟩,⟨[174,90,142],[84,85,65]⟩,⟨[345,397],[101]⟩,⟨[380],[]⟩,⟨[157],[]⟩] [(89,93),(141,94),(154,95),(158,96),(173,97),(222,98),(346,99),(398,100)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt20 : planOK domain (clauses b0) (limit marks) t20 [157] [140,139,91,124,92,123] = true := by decide
private def t6 : Plan := .split 157 t7 t20
private theorem okt6 : planOK domain (clauses b0) (limit marks) t6 [] [140,139,91,124,92,123] = true := Bool.and_eq_true_iff.mpr ⟨okt7,okt20⟩
private def t21 : Plan := (.leaf [⟨[154,345],[51]⟩,⟨[222,397],[50]⟩,⟨[380,398],[112]⟩,⟨[346],[]⟩,⟨[140],[]⟩] [(89,102),(90,103),(141,104),(142,105),(157,106),(158,107),(173,108),(174,109),(188,110),(379,111)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt21 : planOK domain (clauses b0) (limit marks) t21 [140] [139,91,124,92,123] = true := by decide
private def t5 : Plan := .split 140 t6 t21
private theorem okt5 : planOK domain (clauses b0) (limit marks) t5 [] [139,91,124,92,123] = true := Bool.and_eq_true_iff.mpr ⟨okt6,okt21⟩
private def t22 : Plan := (.leaf [⟨[154,345],[51]⟩,⟨[222,397],[50]⟩,⟨[379,398],[124]⟩,⟨[346],[]⟩,⟨[139],[]⟩] [(89,113),(90,114),(140,115),(141,116),(142,117),(157,118),(158,119),(173,120),(174,121),(188,122),(380,123)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt22 : planOK domain (clauses b0) (limit marks) t22 [139] [91,124,92,123] = true := by decide
private def t4 : Plan := .split 139 t5 t22
private theorem okt4 : planOK domain (clauses b0) (limit marks) t4 [] [91,124,92,123] = true := Bool.and_eq_true_iff.mpr ⟨okt5,okt22⟩
private def t23 : Plan := (.leaf [⟨[154,345],[51]⟩,⟨[222,397],[50]⟩,⟨[379,346],[137]⟩,⟨[398],[]⟩,⟨[91],[]⟩] [(89,125),(90,126),(139,127),(140,128),(141,129),(142,130),(157,131),(158,132),(173,133),(174,134),(188,135),(380,136)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt23 : planOK domain (clauses b0) (limit marks) t23 [91] [124,92,123] = true := by decide
private def t3 : Plan := .split 91 t4 t23
private theorem okt3 : planOK domain (clauses b0) (limit marks) t3 [] [124,92,123] = true := Bool.and_eq_true_iff.mpr ⟨okt4,okt23⟩
private def t24 : Plan := (.split 91 (.split 139 (.split 188 (.leaf [⟨[222],[]⟩,⟨[154],[]⟩,⟨[379],[]⟩,⟨[380],[]⟩,⟨[124],[]⟩] [(89,138),(90,139),(140,140),(141,141),(142,142),(157,143),(158,144),(173,145),(174,146),(345,147),(346,148),(397,149),(398,150)]) (.leaf [⟨[222],[]⟩,⟨[154],[]⟩,⟨[124],[]⟩,⟨[188],[]⟩] [(89,138),(90,139),(140,110),(141,141),(142,142),(157,143),(158,144),(173,145),(174,146),(345,147),(346,148),(379,49),(380,63),(397,149),(398,150)])) (.leaf [⟨[222],[]⟩,⟨[154],[]⟩,⟨[124],[]⟩,⟨[139],[]⟩] [(89,113),(90,114),(140,115),(141,116),(142,117),(157,118),(158,119),(173,120),(174,121),(188,122),(345,147),(346,148),(379,151),(380,123),(397,149),(398,150)])) (.leaf [⟨[222],[]⟩,⟨[154],[]⟩,⟨[91],[]⟩,⟨[124],[]⟩] [(89,125),(90,126),(139,127),(140,128),(141,129),(142,130),(157,131),(158,132),(173,133),(174,134),(188,135),(345,147),(346,148),(379,152),(380,136),(397,149),(398,150)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt24 : planOK domain (clauses b0) (limit marks) t24 [124] [92,123] = true := by decide
private def t2 : Plan := .split 124 t3 t24
private theorem okt2 : planOK domain (clauses b0) (limit marks) t2 [] [92,123] = true := Bool.and_eq_true_iff.mpr ⟨okt3,okt24⟩
private def t25 : Plan := (.leaf [⟨[154,345],[51]⟩,⟨[222,397],[50]⟩,⟨[380,346],[167]⟩,⟨[398],[]⟩,⟨[92],[]⟩] [(89,153),(90,154),(91,155),(124,156),(139,157),(140,158),(141,159),(142,160),(157,161),(158,162),(173,163),(174,164),(188,165),(379,166)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt25 : planOK domain (clauses b0) (limit marks) t25 [92] [123] = true := by decide
private def t1 : Plan := .split 92 t2 t25
private theorem okt1 : planOK domain (clauses b0) (limit marks) t1 [] [123] = true := Bool.and_eq_true_iff.mpr ⟨okt2,okt25⟩
private def t26 : Plan := (.split 92 (.split 140 (.split 188 (.leaf [⟨[222],[]⟩,⟨[154],[]⟩,⟨[379],[]⟩,⟨[380],[]⟩,⟨[123],[]⟩] [(89,168),(90,169),(91,170),(124,171),(139,172),(141,173),(142,174),(157,175),(158,176),(173,177),(174,178),(345,179),(346,180),(397,181),(398,182)]) (.leaf [⟨[222],[]⟩,⟨[154],[]⟩,⟨[123],[]⟩,⟨[188],[]⟩] [(89,168),(90,169),(91,135),(124,171),(139,122),(141,173),(142,174),(157,175),(158,176),(173,177),(174,178),(345,179),(346,180),(379,49),(380,63),(397,181),(398,182)])) (.leaf [⟨[222],[]⟩,⟨[154],[]⟩,⟨[123],[]⟩,⟨[140],[]⟩] [(89,102),(90,103),(91,128),(124,140),(139,115),(141,104),(142,105),(157,106),(158,107),(173,108),(174,109),(188,110),(345,179),(346,180),(379,111),(380,183),(397,181),(398,182)])) (.leaf [⟨[222],[]⟩,⟨[154],[]⟩,⟨[92],[]⟩,⟨[123],[]⟩] [(89,153),(90,154),(91,155),(124,156),(139,157),(140,158),(141,159),(142,160),(157,161),(158,162),(173,163),(174,164),(188,165),(345,179),(346,180),(379,166),(380,184),(397,181),(398,182)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt26 : planOK domain (clauses b0) (limit marks) t26 [123] [] = true := by decide
private def t0 : Plan := .split 123 t1 t26
private theorem okt0 : planOK domain (clauses b0) (limit marks) t0 [] [] = true := Bool.and_eq_true_iff.mpr ⟨okt1,okt26⟩
def data : Deck := ⟨domain,b0,[(87,0),(88,1),(93,2),(94,3),(120,4),(121,5),(122,6),(125,7),(126,8),(137,9),(138,10),(155,11),(156,12),(171,13),(172,14),(189,15),(190,16),(205,17),(206,18),(343,19),(344,20),(347,21),(348,22),(349,23),(350,24),(376,25),(377,26),(378,27),(381,28),(382,29),(393,30),(394,31),(395,32),(396,33),(410,34),(411,35),(412,36),(413,37),(414,38),(427,39),(428,40),(429,41),(430,42),(444,43),(445,44),(446,45),(461,46),(462,47),(478,48)],t0⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ok : accepts marks data = true := by
  unfold accepts
  simp only [Bool.and_eq_true]
  exact ⟨⟨okb0,by decide⟩,okt0⟩
end Deck1
end Pentagon64Finite.Weighted
namespace Pentagon64Finite.Weighted
namespace Deck2
private def marks : Fin 5 → Bool := ![false,true,false,false,false]
private def domain : List Nat := [86,90,91,92,106,107,108,123,124,125,126,157,158,173,174,188,222,346,362,379,380,413,414]
private def b3 : Bank := .block 0 [
⟨[87],[rim 0,rim 1,rim 7,rim 5]⟩,
⟨[89],[rim 0,rim 1,rim 9,rim 5]⟩,
⟨[93],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 4,rim 13,rim 5]⟩,
⟨[94],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 4,rim 14,rim 5]⟩,
⟨[103],[rim 0,rim 1,rim 7,rim 6]⟩,
⟨[105],[rim 0,rim 1,rim 9,rim 6]⟩,
⟨[109],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 4,rim 13,rim 6]⟩,
⟨[110],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 4,rim 14,rim 6]⟩,
⟨[121],[rim 1,rim 2,rim 9,rim 7]⟩,
⟨[122],[rim 1,rim 2,rim 10,rim 7]⟩,
⟨[154],[rim 1,rim 2,rim 10,rim 9]⟩,
⟨[155],[rim 2,rim 3,rim 11,rim 9]⟩,
⟨[156],[rim 2,rim 3,rim 12,rim 9]⟩,
⟨[171],[rim 0,rim 1,rim 9,rim 2,rim 10,rim 11,rim 3,rim 4]⟩,
⟨[172],[rim 0,rim 1,rim 9,rim 2,rim 10,rim 12,rim 3,rim 4]⟩,
⟨[189],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 11,rim 13,rim 4]⟩,
⟨[190],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 11,rim 14,rim 4]⟩,
⟨[205],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 12,rim 13,rim 4]⟩,
⟨[206],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 12,rim 14,rim 4]⟩,
⟨[342],[rim 0,rim 5,tipNode 5 6,rim 6]⟩,
⟨[343],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,tipNode 5 7,rim 5]⟩,
⟨[345],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 9,tipNode 5 9,rim 5]⟩,
⟨[347],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 11,tipNode 5 11,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb3 : bankOK marks b3 = true := by decide
private def b4 : Bank := .block 23 [
⟨[348],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 12,tipNode 5 12,rim 5]⟩,
⟨[349],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 5 13,rim 5]⟩,
⟨[350],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,tipNode 5 14,rim 5]⟩,
⟨[359],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,tipNode 6 7,rim 6]⟩,
⟨[361],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 9,tipNode 6 9,rim 6]⟩,
⟨[363],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[364],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 12,tipNode 6 12,rim 6]⟩,
⟨[365],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 6 13,rim 6]⟩,
⟨[366],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,tipNode 6 14,rim 6]⟩,
⟨[377],[rim 0,rim 1,rim 7,tipNode 7 9,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[378],[rim 0,rim 1,rim 7,tipNode 7 10,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[381],[rim 1,rim 7,tipNode 7 13,rim 13,rim 4,rim 3,rim 2,rim 9]⟩,
⟨[382],[rim 1,rim 7,tipNode 7 14,rim 14,rim 4,rim 3,rim 2,rim 9]⟩,
⟨[410],[rim 0,rim 1,rim 9,tipNode 9 10,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[411],[rim 0,rim 1,rim 2,rim 9,tipNode 9 11,rim 11,rim 3,rim 4]⟩,
⟨[412],[rim 0,rim 1,rim 2,rim 9,tipNode 9 12,rim 12,rim 3,rim 4]⟩,
⟨[427],[rim 0,rim 1,rim 2,rim 10,tipNode 10 11,rim 11,rim 3,rim 4]⟩,
⟨[428],[rim 0,rim 1,rim 2,rim 10,tipNode 10 12,rim 12,rim 3,rim 4]⟩,
⟨[429],[rim 0,rim 1,rim 9,rim 2,rim 10,tipNode 10 13,rim 13,rim 4]⟩,
⟨[430],[rim 0,rim 1,rim 9,rim 2,rim 10,tipNode 10 14,rim 14,rim 4]⟩,
⟨[444],[rim 3,rim 11,tipNode 11 12,rim 12]⟩,
⟨[445],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 11 13,rim 13,rim 4]⟩,
⟨[446],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 11 14,rim 14,rim 4]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb4 : bankOK marks b4 = true := by decide
private def b2 : Bank := .fork 23 b3 b4
private theorem okb2 : bankOK marks b2 = true := Bool.and_eq_true_iff.mpr ⟨okb3,okb4⟩
private def b6 : Bank := .block 46 [
⟨[461],[rim 0,rim 1,rim 2,rim 3,rim 12,tipNode 12 13,rim 13,rim 4]⟩,
⟨[462],[rim 0,rim 1,rim 2,rim 3,rim 12,tipNode 12 14,rim 14,rim 4]⟩,
⟨[478],[rim 4,rim 13,tipNode 13 14,rim 14]⟩,
⟨[188,379],[rim 0,rim 1,rim 7,tipNode 7 11,rim 11,rim 12,rim 3,rim 4]⟩,
⟨[222,413],[rim 0,rim 1,rim 2,rim 9,tipNode 9 13,rim 13,rim 14,rim 4]⟩,
⟨[124,413],[rim 1,rim 7,rim 12,rim 3,rim 4,rim 13,tipNode 9 13,rim 9]⟩,
⟨[124,414],[rim 1,rim 7,rim 12,rim 3,rim 4,rim 14,tipNode 9 14,rim 9]⟩,
⟨[188,380],[rim 0,rim 1,rim 7,tipNode 7 12,rim 12,rim 11,rim 3,rim 4]⟩,
⟨[86,346],[rim 0,rim 1,rim 9,rim 2,rim 10,tipNode 5 10,rim 5,rim 6]⟩,
⟨[86,362],[rim 0,rim 1,rim 9,rim 2,rim 10,tipNode 6 10,rim 6,rim 5]⟩,
⟨[123,124],[rim 3,rim 11,rim 7,rim 12]⟩,
⟨[123,413],[rim 1,rim 7,rim 11,rim 3,rim 4,rim 13,tipNode 9 13,rim 9]⟩,
⟨[123,414],[rim 1,rim 7,rim 11,rim 3,rim 4,rim 14,tipNode 9 14,rim 9]⟩,
⟨[106,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[106,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[106,413],[rim 0,rim 4,rim 13,tipNode 9 13,rim 9,rim 2,rim 10,rim 6]⟩,
⟨[106,414],[rim 0,rim 4,rim 14,tipNode 9 14,rim 9,rim 2,rim 10,rim 6]⟩,
⟨[86,92],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 12,rim 5,rim 6]⟩,
⟨[92,124],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 12,rim 5]⟩,
⟨[92,188],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 11,rim 12,rim 5]⟩,
⟨[92,362],[rim 0,rim 5,rim 12,rim 3,rim 2,rim 10,tipNode 6 10,rim 6]⟩,
⟨[92,379],[rim 0,rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 12,rim 5]⟩,
⟨[222,414],[rim 0,rim 1,rim 2,rim 9,tipNode 9 14,rim 14,rim 13,rim 4]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb6 : bankOK marks b6 = true := by decide
private def b7 : Bank := .block 69 [
⟨[92,346,380],[rim 1,rim 2,rim 10,tipNode 5 10,rim 5,rim 12,tipNode 7 12,rim 7]⟩,
⟨[86,107],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 11,rim 6,rim 5]⟩,
⟨[106,107],[rim 0,rim 1,rim 2,rim 10,rim 6,rim 11,rim 3,rim 4]⟩,
⟨[107,123],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 11,rim 6]⟩,
⟨[107,188],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 12,rim 11,rim 6]⟩,
⟨[107,346],[rim 0,rim 5,tipNode 5 10,rim 10,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[107,380],[rim 0,rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 11,rim 6]⟩,
⟨[107,124,379],[rim 0,rim 4,rim 3,rim 12,rim 7,tipNode 7 11,rim 11,rim 6]⟩,
⟨[90,92],[rim 0,rim 1,rim 2,rim 10,rim 5,rim 12,rim 3,rim 4]⟩,
⟨[90,106],[rim 0,rim 5,rim 10,rim 6]⟩,
⟨[90,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[90,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[90,413],[rim 0,rim 4,rim 13,tipNode 9 13,rim 9,rim 2,rim 10,rim 5]⟩,
⟨[90,414],[rim 0,rim 4,rim 14,tipNode 9 14,rim 9,rim 2,rim 10,rim 5]⟩,
⟨[90,107,362],[rim 0,rim 4,rim 3,rim 11,rim 6,tipNode 6 10,rim 10,rim 5]⟩,
⟨[86,108],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 12,rim 6,rim 5]⟩,
⟨[92,108],[rim 0,rim 5,rim 12,rim 6]⟩,
⟨[106,108],[rim 0,rim 1,rim 2,rim 10,rim 6,rim 12,rim 3,rim 4]⟩,
⟨[107,108],[rim 3,rim 11,rim 6,rim 12]⟩,
⟨[108,124],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 12,rim 6]⟩,
⟨[108,188],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 11,rim 12,rim 6]⟩,
⟨[108,346],[rim 0,rim 5,tipNode 5 10,rim 10,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[108,379],[rim 0,rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 12,rim 6]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb7 : bankOK marks b7 = true := by decide
private def b5 : Bank := .fork 69 b6 b7
private theorem okb5 : bankOK marks b5 = true := Bool.and_eq_true_iff.mpr ⟨okb6,okb7⟩
private def b1 : Bank := .fork 46 b2 b5
private theorem okb1 : bankOK marks b1 = true := Bool.and_eq_true_iff.mpr ⟨okb2,okb5⟩
private def b10 : Bank := .block 92 [
⟨[108,362,380],[rim 1,rim 2,rim 10,tipNode 6 10,rim 6,rim 12,tipNode 7 12,rim 7]⟩,
⟨[86,91],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 11,rim 5,rim 6]⟩,
⟨[90,91],[rim 0,rim 1,rim 2,rim 10,rim 5,rim 11,rim 3,rim 4]⟩,
⟨[91,92],[rim 3,rim 11,rim 5,rim 12]⟩,
⟨[91,107],[rim 0,rim 5,rim 11,rim 6]⟩,
⟨[91,123],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 11,rim 5]⟩,
⟨[91,188],[rim 0,rim 1,rim 9,rim 2,rim 3,rim 12,rim 11,rim 5]⟩,
⟨[91,362],[rim 0,rim 5,rim 11,rim 3,rim 2,rim 10,tipNode 6 10,rim 6]⟩,
⟨[91,380],[rim 0,rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 11,rim 5]⟩,
⟨[91,346,379],[rim 1,rim 2,rim 10,tipNode 5 10,rim 5,rim 11,tipNode 7 11,rim 7]⟩,
⟨[90,174],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 10,rim 5]⟩,
⟨[91,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 11,rim 5]⟩,
⟨[92,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 12,rim 5]⟩,
⟨[106,174],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 10,rim 6]⟩,
⟨[107,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[108,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[123,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[124,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[174,222],[rim 0,rim 1,rim 9,rim 2,rim 10,rim 14,rim 13,rim 4]⟩,
⟨[174,413],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 13,tipNode 9 13,rim 9]⟩,
⟨[174,362,414],[rim 0,rim 1,rim 9,tipNode 9 14,rim 14,rim 10,tipNode 6 10,rim 6]⟩,
⟨[90,173],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 10,rim 5]⟩,
⟨[91,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 11,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb10 : bankOK marks b10 = true := by decide
private def b11 : Bank := .block 115 [
⟨[92,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 12,rim 5]⟩,
⟨[106,173],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 10,rim 6]⟩,
⟨[107,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[108,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[123,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[124,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[173,174],[rim 4,rim 13,rim 10,rim 14]⟩,
⟨[173,222],[rim 0,rim 1,rim 9,rim 2,rim 10,rim 13,rim 14,rim 4]⟩,
⟨[173,414],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 14,tipNode 9 14,rim 9]⟩,
⟨[173,362,413],[rim 0,rim 1,rim 9,tipNode 9 13,rim 13,rim 10,tipNode 6 10,rim 6]⟩,
⟨[90,125],[rim 0,rim 4,rim 13,rim 7,rim 1,rim 2,rim 10,rim 5]⟩,
⟨[91,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[92,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 12,rim 5]⟩,
⟨[106,125],[rim 0,rim 4,rim 13,rim 7,rim 1,rim 2,rim 10,rim 6]⟩,
⟨[107,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[108,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[123,125],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 7,rim 13,rim 4]⟩,
⟨[124,125],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 7,rim 13,rim 4]⟩,
⟨[125,173],[rim 0,rim 1,rim 7,rim 13,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[125,174],[rim 1,rim 7,rim 13,rim 4,rim 14,rim 10,rim 2,rim 9]⟩,
⟨[125,222],[rim 1,rim 7,rim 13,rim 14,rim 4,rim 3,rim 2,rim 9]⟩,
⟨[125,414],[rim 1,rim 2,rim 9,tipNode 9 14,rim 14,rim 4,rim 13,rim 7]⟩,
⟨[125,380,413],[rim 2,rim 3,rim 12,tipNode 7 12,rim 7,rim 13,tipNode 9 13,rim 9]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb11 : bankOK marks b11 = true := by decide
private def b9 : Bank := .fork 115 b10 b11
private theorem okb9 : bankOK marks b9 = true := Bool.and_eq_true_iff.mpr ⟨okb10,okb11⟩
private def b13 : Bank := .block 138 [
⟨[90,158],[rim 0,rim 4,rim 14,rim 9,rim 1,rim 2,rim 10,rim 5]⟩,
⟨[91,158],[rim 0,rim 1,rim 9,rim 14,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[92,158],[rim 0,rim 1,rim 9,rim 14,rim 4,rim 3,rim 12,rim 5]⟩,
⟨[106,158],[rim 0,rim 4,rim 14,rim 9,rim 1,rim 2,rim 10,rim 6]⟩,
⟨[107,158],[rim 0,rim 1,rim 9,rim 14,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[108,158],[rim 0,rim 1,rim 9,rim 14,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[123,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[124,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[158,174],[rim 0,rim 1,rim 9,rim 14,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[158,346],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 10,tipNode 5 10,rim 5]⟩,
⟨[158,362],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 10,tipNode 6 10,rim 6]⟩,
⟨[158,379],[rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 4,rim 14,rim 9]⟩,
⟨[158,380],[rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 4,rim 14,rim 9]⟩,
⟨[158,173,413],[rim 2,rim 3,rim 4,rim 14,rim 9,tipNode 9 13,rim 13,rim 10]⟩,
⟨[125,158,413],[rim 0,rim 1,rim 7,rim 13,tipNode 9 13,rim 9,rim 14,rim 4]⟩,
⟨[90,126],[rim 0,rim 4,rim 14,rim 7,rim 1,rim 2,rim 10,rim 5]⟩,
⟨[91,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[92,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 12,rim 5]⟩,
⟨[106,126],[rim 0,rim 4,rim 14,rim 7,rim 1,rim 2,rim 10,rim 6]⟩,
⟨[107,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[108,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[123,126],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 7,rim 14,rim 4]⟩,
⟨[124,126],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 7,rim 14,rim 4]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb13 : bankOK marks b13 = true := by decide
private def b14 : Bank := .block 161 [
⟨[125,126],[rim 4,rim 13,rim 7,rim 14]⟩,
⟨[126,158],[rim 0,rim 1,rim 7,rim 14,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[126,173],[rim 1,rim 7,rim 14,rim 4,rim 13,rim 10,rim 2,rim 9]⟩,
⟨[126,174],[rim 0,rim 1,rim 7,rim 14,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[126,222],[rim 1,rim 7,rim 14,rim 13,rim 4,rim 3,rim 2,rim 9]⟩,
⟨[126,413],[rim 1,rim 2,rim 9,tipNode 9 13,rim 13,rim 4,rim 14,rim 7]⟩,
⟨[126,380,414],[rim 2,rim 3,rim 12,tipNode 7 12,rim 7,rim 14,tipNode 9 14,rim 9]⟩,
⟨[90,157],[rim 0,rim 4,rim 13,rim 9,rim 1,rim 2,rim 10,rim 5]⟩,
⟨[91,157],[rim 0,rim 1,rim 9,rim 13,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[92,157],[rim 0,rim 1,rim 9,rim 13,rim 4,rim 3,rim 12,rim 5]⟩,
⟨[106,157],[rim 0,rim 4,rim 13,rim 9,rim 1,rim 2,rim 10,rim 6]⟩,
⟨[107,157],[rim 0,rim 1,rim 9,rim 13,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[108,157],[rim 0,rim 1,rim 9,rim 13,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[123,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[124,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[125,157],[rim 0,rim 1,rim 7,rim 13,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[157,158],[rim 4,rim 13,rim 9,rim 14]⟩,
⟨[157,173],[rim 0,rim 1,rim 9,rim 13,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[157,346],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 10,tipNode 5 10,rim 5]⟩,
⟨[157,362],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 10,tipNode 6 10,rim 6]⟩,
⟨[157,379],[rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 4,rim 13,rim 9]⟩,
⟨[157,380],[rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 4,rim 13,rim 9]⟩,
⟨[157,174,414],[rim 2,rim 3,rim 4,rim 13,rim 9,tipNode 9 14,rim 14,rim 10]⟩,
⟨[126,157,414],[rim 0,rim 1,rim 7,rim 14,tipNode 9 14,rim 9,rim 13,rim 4]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb14 : bankOK marks b14 = true := by decide
private def b12 : Bank := .fork 161 b13 b14
private theorem okb12 : bankOK marks b12 = true := Bool.and_eq_true_iff.mpr ⟨okb13,okb14⟩
private def b8 : Bank := .fork 138 b9 b12
private theorem okb8 : bankOK marks b8 = true := Bool.and_eq_true_iff.mpr ⟨okb9,okb12⟩
private def b0 : Bank := .fork 92 b1 b8
private theorem okb0 : bankOK marks b0 = true := Bool.and_eq_true_iff.mpr ⟨okb1,okb8⟩
private def t13 : Plan := (.split 86 (.split 124 (.leaf [⟨[188,379],[49]⟩,⟨[222,413],[50]⟩,⟨[346],[]⟩,⟨[362],[]⟩,⟨[380],[]⟩,⟨[414],[]⟩] []) (.split 188 (.leaf [⟨[222],[]⟩,⟨[346],[]⟩,⟨[362],[]⟩,⟨[379],[]⟩,⟨[380],[]⟩,⟨[124],[]⟩] [(413,51),(414,52)]) (.leaf [⟨[222],[]⟩,⟨[346],[]⟩,⟨[362],[]⟩,⟨[124],[]⟩,⟨[188],[]⟩] [(379,49),(380,53),(413,51),(414,52)]))) (.split 124 (.leaf [⟨[188,379],[49]⟩,⟨[222,413],[50]⟩,⟨[380],[]⟩,⟨[414],[]⟩,⟨[86],[]⟩] [(346,54),(362,55)]) (.split 188 (.leaf [⟨[222],[]⟩,⟨[379],[]⟩,⟨[380],[]⟩,⟨[86],[]⟩,⟨[124],[]⟩] [(346,54),(362,55),(413,51),(414,52)]) (.leaf [⟨[222],[]⟩,⟨[86],[]⟩,⟨[124],[]⟩,⟨[188],[]⟩] [(346,54),(362,55),(379,49),(380,53),(413,51),(414,52)]))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt13 : planOK domain (clauses b0) (limit marks) t13 [] [123,106,92,107,90,108,91,174,173,125,158,126,157] = true := by decide
private def t14 : Plan := (.split 86 (.split 188 (.leaf [⟨[222],[]⟩,⟨[346],[]⟩,⟨[362],[]⟩,⟨[379],[]⟩,⟨[380],[]⟩,⟨[123],[]⟩] [(124,56),(413,57),(414,58)]) (.leaf [⟨[222],[]⟩,⟨[346],[]⟩,⟨[362],[]⟩,⟨[123],[]⟩,⟨[188],[]⟩] [(124,56),(379,49),(380,53),(413,57),(414,58)])) (.split 188 (.leaf [⟨[222],[]⟩,⟨[379],[]⟩,⟨[380],[]⟩,⟨[86],[]⟩,⟨[123],[]⟩] [(124,56),(346,54),(362,55),(413,57),(414,58)]) (.leaf [⟨[222],[]⟩,⟨[86],[]⟩,⟨[123],[]⟩,⟨[188],[]⟩] [(124,56),(346,54),(362,55),(379,49),(380,53),(413,57),(414,58)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt14 : planOK domain (clauses b0) (limit marks) t14 [123] [106,92,107,90,108,91,174,173,125,158,126,157] = true := by decide
private def t12 : Plan := .split 123 t13 t14
private theorem okt12 : planOK domain (clauses b0) (limit marks) t12 [] [106,92,107,90,108,91,174,173,125,158,126,157] = true := Bool.and_eq_true_iff.mpr ⟨okt13,okt14⟩
private def t15 : Plan := (.split 86 (.split 188 (.leaf [⟨[222],[]⟩,⟨[346],[]⟩,⟨[362],[]⟩,⟨[379],[]⟩,⟨[380],[]⟩,⟨[106],[]⟩] [(123,59),(124,60),(413,61),(414,62)]) (.leaf [⟨[222],[]⟩,⟨[346],[]⟩,⟨[362],[]⟩,⟨[106],[]⟩,⟨[188],[]⟩] [(123,59),(124,60),(379,49),(380,53),(413,61),(414,62)])) (.split 188 (.leaf [⟨[222],[]⟩,⟨[379],[]⟩,⟨[380],[]⟩,⟨[86],[]⟩,⟨[106],[]⟩] [(123,59),(124,60),(346,54),(362,55),(413,61),(414,62)]) (.leaf [⟨[222],[]⟩,⟨[86],[]⟩,⟨[106],[]⟩,⟨[188],[]⟩] [(123,59),(124,60),(346,54),(362,55),(379,49),(380,53),(413,61),(414,62)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt15 : planOK domain (clauses b0) (limit marks) t15 [106] [92,107,90,108,91,174,173,125,158,126,157] = true := by decide
private def t11 : Plan := .split 106 t12 t15
private theorem okt11 : planOK domain (clauses b0) (limit marks) t11 [] [92,107,90,108,91,174,173,125,158,126,157] = true := Bool.and_eq_true_iff.mpr ⟨okt12,okt15⟩
private def t16 : Plan := (.leaf [⟨[222,414],[68]⟩,⟨[106,123,413],[59,61,57]⟩,⟨[380,346],[69]⟩,⟨[92],[]⟩] [(86,63),(124,64),(188,65),(362,66),(379,67)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt16 : planOK domain (clauses b0) (limit marks) t16 [92] [107,90,108,91,174,173,125,158,126,157] = true := by decide
private def t10 : Plan := .split 92 t11 t16
private theorem okt10 : planOK domain (clauses b0) (limit marks) t10 [] [107,90,108,91,174,173,125,158,126,157] = true := Bool.and_eq_true_iff.mpr ⟨okt11,okt16⟩
private def t17 : Plan := (.leaf [⟨[222,413],[50]⟩,⟨[92,124,379],[64,67,76]⟩,⟨[362],[]⟩,⟨[414],[]⟩,⟨[107],[]⟩] [(86,70),(106,71),(123,72),(188,73),(346,74),(380,75)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt17 : planOK domain (clauses b0) (limit marks) t17 [107] [90,108,91,174,173,125,158,126,157] = true := by decide
private def t9 : Plan := .split 107 t10 t17
private theorem okt9 : planOK domain (clauses b0) (limit marks) t9 [] [90,108,91,174,173,125,158,126,157] = true := Bool.and_eq_true_iff.mpr ⟨okt10,okt17⟩
private def t18 : Plan := (.split 107 (.split 86 (.split 188 (.leaf [⟨[222],[]⟩,⟨[346],[]⟩,⟨[362],[]⟩,⟨[379],[]⟩,⟨[380],[]⟩,⟨[90],[]⟩] [(92,77),(106,78),(123,79),(124,80),(413,81),(414,82)]) (.leaf [⟨[222],[]⟩,⟨[346],[]⟩,⟨[362],[]⟩,⟨[90],[]⟩,⟨[188],[]⟩] [(92,65),(106,78),(123,79),(124,80),(379,49),(380,53),(413,81),(414,82)])) (.split 188 (.leaf [⟨[222],[]⟩,⟨[379],[]⟩,⟨[380],[]⟩,⟨[86],[]⟩,⟨[90],[]⟩] [(92,63),(106,78),(123,79),(124,80),(346,54),(362,55),(413,81),(414,82)]) (.leaf [⟨[222],[]⟩,⟨[86],[]⟩,⟨[90],[]⟩,⟨[188],[]⟩] [(92,63),(106,78),(123,79),(124,80),(346,54),(362,55),(379,49),(380,53),(413,81),(414,82)]))) (.leaf [⟨[222],[]⟩,⟨[379],[]⟩,⟨[90],[]⟩,⟨[107],[]⟩] [(86,70),(92,77),(106,71),(123,72),(124,80),(188,73),(346,74),(362,83),(380,75),(413,81),(414,82)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt18 : planOK domain (clauses b0) (limit marks) t18 [90] [108,91,174,173,125,158,126,157] = true := by decide
private def t8 : Plan := .split 90 t9 t18
private theorem okt8 : planOK domain (clauses b0) (limit marks) t8 [] [108,91,174,173,125,158,126,157] = true := Bool.and_eq_true_iff.mpr ⟨okt9,okt18⟩
private def t19 : Plan := (.leaf [⟨[222,414],[68]⟩,⟨[90,123,413],[79,81,57]⟩,⟨[380,362],[92]⟩,⟨[108],[]⟩] [(86,84),(92,85),(106,86),(107,87),(124,88),(188,89),(346,90),(379,91)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt19 : planOK domain (clauses b0) (limit marks) t19 [108] [91,174,173,125,158,126,157] = true := by decide
private def t7 : Plan := .split 108 t8 t19
private theorem okt7 : planOK domain (clauses b0) (limit marks) t7 [] [91,174,173,125,158,126,157] = true := Bool.and_eq_true_iff.mpr ⟨okt8,okt19⟩
private def t20 : Plan := (.leaf [⟨[222,413],[50]⟩,⟨[108,106,124],[86,88,60]⟩,⟨[346,379],[101]⟩,⟨[414],[]⟩,⟨[91],[]⟩] [(86,93),(90,94),(92,95),(107,96),(123,97),(188,98),(362,99),(380,100)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt20 : planOK domain (clauses b0) (limit marks) t20 [91] [174,173,125,158,126,157] = true := by decide
private def t6 : Plan := .split 91 t7 t20
private theorem okt6 : planOK domain (clauses b0) (limit marks) t6 [] [174,173,125,158,126,157] = true := Bool.and_eq_true_iff.mpr ⟨okt7,okt20⟩
private def t21 : Plan := (.leaf [⟨[86,346],[54]⟩,⟨[188,379],[49]⟩,⟨[414,362],[112]⟩,⟨[380],[]⟩,⟨[174],[]⟩] [(90,102),(91,103),(92,104),(106,105),(107,106),(108,107),(123,108),(124,109),(222,110),(413,111)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt21 : planOK domain (clauses b0) (limit marks) t21 [174] [173,125,158,126,157] = true := by decide
private def t5 : Plan := .split 174 t6 t21
private theorem okt5 : planOK domain (clauses b0) (limit marks) t5 [] [173,125,158,126,157] = true := Bool.and_eq_true_iff.mpr ⟨okt6,okt21⟩
private def t22 : Plan := (.leaf [⟨[86,346],[54]⟩,⟨[188,379],[49]⟩,⟨[413,362],[124]⟩,⟨[380],[]⟩,⟨[173],[]⟩] [(90,113),(91,114),(92,115),(106,116),(107,117),(108,118),(123,119),(124,120),(174,121),(222,122),(414,123)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt22 : planOK domain (clauses b0) (limit marks) t22 [173] [125,158,126,157] = true := by decide
private def t4 : Plan := .split 173 t5 t22
private theorem okt4 : planOK domain (clauses b0) (limit marks) t4 [] [125,158,126,157] = true := Bool.and_eq_true_iff.mpr ⟨okt5,okt22⟩
private def t23 : Plan := (.leaf [⟨[86,346],[54]⟩,⟨[188,379],[49]⟩,⟨[413,380],[137]⟩,⟨[362],[]⟩,⟨[125],[]⟩] [(90,125),(91,126),(92,127),(106,128),(107,129),(108,130),(123,131),(124,132),(173,133),(174,134),(222,135),(414,136)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt23 : planOK domain (clauses b0) (limit marks) t23 [125] [158,126,157] = true := by decide
private def t3 : Plan := .split 125 t4 t23
private theorem okt3 : planOK domain (clauses b0) (limit marks) t3 [] [158,126,157] = true := Bool.and_eq_true_iff.mpr ⟨okt4,okt23⟩
private def t24 : Plan := (.split 125 (.split 173 (.split 222 (.leaf [⟨[86],[]⟩,⟨[188],[]⟩,⟨[413],[]⟩,⟨[414],[]⟩,⟨[158],[]⟩] [(90,138),(91,139),(92,140),(106,141),(107,142),(108,143),(123,144),(124,145),(174,146),(346,147),(362,148),(379,149),(380,150)]) (.leaf [⟨[86],[]⟩,⟨[188],[]⟩,⟨[158],[]⟩,⟨[222],[]⟩] [(90,138),(91,139),(92,140),(106,141),(107,142),(108,143),(123,144),(124,145),(174,110),(346,147),(362,148),(379,149),(380,150),(413,50),(414,68)])) (.leaf [⟨[86],[]⟩,⟨[188],[]⟩,⟨[158],[]⟩,⟨[173],[]⟩] [(90,113),(91,114),(92,115),(106,116),(107,117),(108,118),(123,119),(124,120),(174,121),(222,122),(346,147),(362,148),(379,149),(380,150),(413,151),(414,123)])) (.leaf [⟨[86],[]⟩,⟨[188],[]⟩,⟨[125],[]⟩,⟨[158],[]⟩] [(90,125),(91,126),(92,127),(106,128),(107,129),(108,130),(123,131),(124,132),(173,133),(174,134),(222,135),(346,147),(362,148),(379,149),(380,150),(413,152),(414,136)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt24 : planOK domain (clauses b0) (limit marks) t24 [158] [126,157] = true := by decide
private def t2 : Plan := .split 158 t3 t24
private theorem okt2 : planOK domain (clauses b0) (limit marks) t2 [] [126,157] = true := Bool.and_eq_true_iff.mpr ⟨okt3,okt24⟩
private def t25 : Plan := (.leaf [⟨[86,346],[54]⟩,⟨[188,379],[49]⟩,⟨[414,380],[167]⟩,⟨[362],[]⟩,⟨[126],[]⟩] [(90,153),(91,154),(92,155),(106,156),(107,157),(108,158),(123,159),(124,160),(125,161),(158,162),(173,163),(174,164),(222,165),(413,166)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt25 : planOK domain (clauses b0) (limit marks) t25 [126] [157] = true := by decide
private def t1 : Plan := .split 126 t2 t25
private theorem okt1 : planOK domain (clauses b0) (limit marks) t1 [] [157] = true := Bool.and_eq_true_iff.mpr ⟨okt2,okt25⟩
private def t26 : Plan := (.split 126 (.split 174 (.split 222 (.leaf [⟨[86],[]⟩,⟨[188],[]⟩,⟨[413],[]⟩,⟨[414],[]⟩,⟨[157],[]⟩] [(90,168),(91,169),(92,170),(106,171),(107,172),(108,173),(123,174),(124,175),(125,176),(158,177),(173,178),(346,179),(362,180),(379,181),(380,182)]) (.leaf [⟨[86],[]⟩,⟨[188],[]⟩,⟨[157],[]⟩,⟨[222],[]⟩] [(90,168),(91,169),(92,170),(106,171),(107,172),(108,173),(123,174),(124,175),(125,135),(158,177),(173,122),(346,179),(362,180),(379,181),(380,182),(413,50),(414,68)])) (.leaf [⟨[86],[]⟩,⟨[188],[]⟩,⟨[157],[]⟩,⟨[174],[]⟩] [(90,102),(91,103),(92,104),(106,105),(107,106),(108,107),(123,108),(124,109),(125,134),(158,146),(173,121),(222,110),(346,179),(362,180),(379,181),(380,182),(413,111),(414,183)])) (.leaf [⟨[86],[]⟩,⟨[188],[]⟩,⟨[126],[]⟩,⟨[157],[]⟩] [(90,153),(91,154),(92,155),(106,156),(107,157),(108,158),(123,159),(124,160),(125,161),(158,162),(173,163),(174,164),(222,165),(346,179),(362,180),(379,181),(380,182),(413,166),(414,184)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt26 : planOK domain (clauses b0) (limit marks) t26 [157] [] = true := by decide
private def t0 : Plan := .split 157 t1 t26
private theorem okt0 : planOK domain (clauses b0) (limit marks) t0 [] [] = true := Bool.and_eq_true_iff.mpr ⟨okt1,okt26⟩
def data : Deck := ⟨domain,b0,[(87,0),(89,1),(93,2),(94,3),(103,4),(105,5),(109,6),(110,7),(121,8),(122,9),(154,10),(155,11),(156,12),(171,13),(172,14),(189,15),(190,16),(205,17),(206,18),(342,19),(343,20),(345,21),(347,22),(348,23),(349,24),(350,25),(359,26),(361,27),(363,28),(364,29),(365,30),(366,31),(377,32),(378,33),(381,34),(382,35),(410,36),(411,37),(412,38),(427,39),(428,40),(429,41),(430,42),(444,43),(445,44),(446,45),(461,46),(462,47),(478,48)],t0⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ok : accepts marks data = true := by
  unfold accepts
  simp only [Bool.and_eq_true]
  exact ⟨⟨okb0,by decide⟩,okt0⟩
end Deck2
end Pentagon64Finite.Weighted
namespace Pentagon64Finite.Weighted
namespace Deck4
private def marks : Fin 5 → Bool := ![false,false,true,false,false]
private def domain : List Nat := [86,89,91,92,105,107,108,120,124,125,126,140,141,142,157,158,222,347,363,380,396,413,414]
private def b3 : Bank := .block 0 [
⟨[87],[rim 0,rim 1,rim 7,rim 5]⟩,
⟨[88],[rim 0,rim 1,rim 8,rim 5]⟩,
⟨[93],[rim 0,rim 1,rim 2,rim 11,rim 3,rim 4,rim 13,rim 5]⟩,
⟨[94],[rim 0,rim 1,rim 2,rim 11,rim 3,rim 4,rim 14,rim 5]⟩,
⟨[103],[rim 0,rim 1,rim 7,rim 6]⟩,
⟨[104],[rim 0,rim 1,rim 8,rim 6]⟩,
⟨[109],[rim 0,rim 1,rim 2,rim 11,rim 3,rim 4,rim 13,rim 6]⟩,
⟨[110],[rim 0,rim 1,rim 2,rim 11,rim 3,rim 4,rim 14,rim 6]⟩,
⟨[121],[rim 0,rim 1,rim 7,rim 9,rim 2,rim 11,rim 3,rim 4]⟩,
⟨[123],[rim 1,rim 2,rim 11,rim 7]⟩,
⟨[137],[rim 0,rim 1,rim 8,rim 9,rim 2,rim 11,rim 3,rim 4]⟩,
⟨[139],[rim 1,rim 2,rim 11,rim 8]⟩,
⟨[155],[rim 2,rim 3,rim 11,rim 9]⟩,
⟨[156],[rim 2,rim 3,rim 12,rim 9]⟩,
⟨[188],[rim 2,rim 3,rim 12,rim 11]⟩,
⟨[189],[rim 3,rim 4,rim 13,rim 11]⟩,
⟨[190],[rim 3,rim 4,rim 14,rim 11]⟩,
⟨[205],[rim 0,rim 1,rim 2,rim 11,rim 3,rim 12,rim 13,rim 4]⟩,
⟨[206],[rim 0,rim 1,rim 2,rim 11,rim 3,rim 12,rim 14,rim 4]⟩,
⟨[342],[rim 0,rim 5,tipNode 5 6,rim 6]⟩,
⟨[343],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,tipNode 5 7,rim 5]⟩,
⟨[344],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,tipNode 5 8,rim 5]⟩,
⟨[345],[rim 0,rim 4,rim 3,rim 11,rim 2,rim 9,tipNode 5 9,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb3 : bankOK marks b3 = true := by decide
private def b4 : Bank := .block 23 [
⟨[348],[rim 0,rim 1,rim 2,rim 11,rim 3,rim 12,tipNode 5 12,rim 5]⟩,
⟨[349],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 5 13,rim 5]⟩,
⟨[350],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,tipNode 5 14,rim 5]⟩,
⟨[359],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,tipNode 6 7,rim 6]⟩,
⟨[360],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,tipNode 6 8,rim 6]⟩,
⟨[361],[rim 0,rim 4,rim 3,rim 11,rim 2,rim 9,tipNode 6 9,rim 6]⟩,
⟨[364],[rim 0,rim 1,rim 2,rim 11,rim 3,rim 12,tipNode 6 12,rim 6]⟩,
⟨[365],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 6 13,rim 6]⟩,
⟨[366],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,tipNode 6 14,rim 6]⟩,
⟨[376],[rim 1,rim 7,tipNode 7 8,rim 8]⟩,
⟨[377],[rim 0,rim 1,rim 7,tipNode 7 9,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[379],[rim 0,rim 1,rim 7,tipNode 7 11,rim 11,rim 2,rim 3,rim 4]⟩,
⟨[381],[rim 1,rim 2,rim 11,rim 3,rim 4,rim 13,tipNode 7 13,rim 7]⟩,
⟨[382],[rim 1,rim 2,rim 11,rim 3,rim 4,rim 14,tipNode 7 14,rim 7]⟩,
⟨[393],[rim 0,rim 1,rim 8,tipNode 8 9,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[395],[rim 0,rim 1,rim 8,tipNode 8 11,rim 11,rim 2,rim 3,rim 4]⟩,
⟨[397],[rim 1,rim 2,rim 11,rim 3,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[398],[rim 1,rim 2,rim 11,rim 3,rim 4,rim 14,tipNode 8 14,rim 8]⟩,
⟨[411],[rim 0,rim 1,rim 2,rim 9,tipNode 9 11,rim 11,rim 3,rim 4]⟩,
⟨[412],[rim 0,rim 1,rim 2,rim 9,tipNode 9 12,rim 12,rim 3,rim 4]⟩,
⟨[444],[rim 0,rim 1,rim 2,rim 11,tipNode 11 12,rim 12,rim 3,rim 4]⟩,
⟨[445],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 11 13,rim 13,rim 4]⟩,
⟨[446],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 11 14,rim 14,rim 4]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb4 : bankOK marks b4 = true := by decide
private def b2 : Bank := .fork 23 b3 b4
private theorem okb2 : bankOK marks b2 = true := Bool.and_eq_true_iff.mpr ⟨okb3,okb4⟩
private def b6 : Bank := .block 46 [
⟨[461],[rim 0,rim 1,rim 2,rim 3,rim 12,tipNode 12 13,rim 13,rim 4]⟩,
⟨[462],[rim 0,rim 1,rim 2,rim 3,rim 12,tipNode 12 14,rim 14,rim 4]⟩,
⟨[478],[rim 4,rim 13,tipNode 13 14,rim 14]⟩,
⟨[158,347],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 11,tipNode 5 11,rim 5]⟩,
⟨[222,413],[rim 0,rim 1,rim 2,rim 9,tipNode 9 13,rim 13,rim 14,rim 4]⟩,
⟨[120,380],[rim 0,rim 1,rim 8,rim 7,tipNode 7 12,rim 12,rim 3,rim 4]⟩,
⟨[120,396],[rim 0,rim 1,rim 7,rim 8,tipNode 8 12,rim 12,rim 3,rim 4]⟩,
⟨[86,347],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 5 11,rim 5,rim 6]⟩,
⟨[86,363],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 6 11,rim 6,rim 5]⟩,
⟨[222,414],[rim 0,rim 1,rim 2,rim 9,tipNode 9 14,rim 14,rim 13,rim 4]⟩,
⟨[157,158],[rim 4,rim 13,rim 9,rim 14]⟩,
⟨[157,347],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 11,tipNode 5 11,rim 5]⟩,
⟨[157,363],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 11,tipNode 6 11,rim 6]⟩,
⟨[140,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[140,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[140,347],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 11,tipNode 5 11,rim 5]⟩,
⟨[140,363],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[120,126],[rim 1,rim 2,rim 11,rim 3,rim 4,rim 14,rim 7,rim 8]⟩,
⟨[126,158],[rim 0,rim 1,rim 7,rim 14,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[126,222],[rim 1,rim 2,rim 11,rim 3,rim 4,rim 13,rim 14,rim 7]⟩,
⟨[126,396],[rim 1,rim 7,rim 14,rim 4,rim 3,rim 12,tipNode 8 12,rim 8]⟩,
⟨[126,413],[rim 1,rim 2,rim 9,tipNode 9 13,rim 13,rim 4,rim 14,rim 7]⟩,
⟨[126,380,414],[rim 2,rim 3,rim 12,tipNode 7 12,rim 7,rim 14,tipNode 9 14,rim 9]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb6 : bankOK marks b6 = true := by decide
private def b7 : Bank := .block 69 [
⟨[120,141],[rim 1,rim 2,rim 11,rim 3,rim 4,rim 13,rim 8,rim 7]⟩,
⟨[140,141],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 8,rim 13,rim 4]⟩,
⟨[141,157],[rim 0,rim 1,rim 8,rim 13,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[141,222],[rim 1,rim 2,rim 11,rim 3,rim 4,rim 14,rim 13,rim 8]⟩,
⟨[141,380],[rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 4,rim 13,rim 8]⟩,
⟨[141,414],[rim 1,rim 2,rim 9,tipNode 9 14,rim 14,rim 4,rim 13,rim 8]⟩,
⟨[141,158,413],[rim 0,rim 1,rim 8,rim 13,tipNode 9 13,rim 9,rim 14,rim 4]⟩,
⟨[124,126],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 7,rim 14,rim 4]⟩,
⟨[124,140],[rim 1,rim 7,rim 12,rim 8]⟩,
⟨[124,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[124,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[124,347],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 11,tipNode 5 11,rim 5]⟩,
⟨[124,363],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[124,141,396],[rim 0,rim 1,rim 7,rim 12,tipNode 8 12,rim 8,rim 13,rim 4]⟩,
⟨[120,142],[rim 1,rim 2,rim 11,rim 3,rim 4,rim 14,rim 8,rim 7]⟩,
⟨[126,142],[rim 1,rim 7,rim 14,rim 8]⟩,
⟨[140,142],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 8,rim 14,rim 4]⟩,
⟨[141,142],[rim 4,rim 13,rim 8,rim 14]⟩,
⟨[142,158],[rim 0,rim 1,rim 8,rim 14,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[142,222],[rim 1,rim 2,rim 11,rim 3,rim 4,rim 13,rim 14,rim 8]⟩,
⟨[142,380],[rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 4,rim 14,rim 8]⟩,
⟨[142,413],[rim 1,rim 2,rim 9,tipNode 9 13,rim 13,rim 4,rim 14,rim 8]⟩,
⟨[142,396,414],[rim 2,rim 3,rim 12,tipNode 8 12,rim 8,rim 14,tipNode 9 14,rim 9]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb7 : bankOK marks b7 = true := by decide
private def b5 : Bank := .fork 69 b6 b7
private theorem okb5 : bankOK marks b5 = true := Bool.and_eq_true_iff.mpr ⟨okb6,okb7⟩
private def b1 : Bank := .fork 46 b2 b5
private theorem okb1 : bankOK marks b1 = true := Bool.and_eq_true_iff.mpr ⟨okb2,okb5⟩
private def b10 : Bank := .block 92 [
⟨[120,125],[rim 1,rim 2,rim 11,rim 3,rim 4,rim 13,rim 7,rim 8]⟩,
⟨[124,125],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 7,rim 13,rim 4]⟩,
⟨[125,126],[rim 4,rim 13,rim 7,rim 14]⟩,
⟨[125,141],[rim 1,rim 7,rim 13,rim 8]⟩,
⟨[125,157],[rim 0,rim 1,rim 7,rim 13,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[125,222],[rim 1,rim 2,rim 11,rim 3,rim 4,rim 14,rim 13,rim 7]⟩,
⟨[125,396],[rim 1,rim 7,rim 13,rim 4,rim 3,rim 12,tipNode 8 12,rim 8]⟩,
⟨[125,414],[rim 1,rim 2,rim 9,tipNode 9 14,rim 14,rim 4,rim 13,rim 7]⟩,
⟨[125,380,413],[rim 2,rim 3,rim 12,tipNode 7 12,rim 7,rim 13,tipNode 9 13,rim 9]⟩,
⟨[86,108],[rim 0,rim 1,rim 2,rim 11,rim 3,rim 12,rim 6,rim 5]⟩,
⟨[108,124],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 12,rim 6]⟩,
⟨[108,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[108,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[108,140],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 12,rim 6]⟩,
⟨[108,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[108,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[108,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[108,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[108,347],[rim 0,rim 5,tipNode 5 11,rim 11,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[108,363,396],[rim 1,rim 2,rim 11,tipNode 6 11,rim 6,rim 12,tipNode 8 12,rim 8]⟩,
⟨[86,92],[rim 0,rim 1,rim 2,rim 11,rim 3,rim 12,rim 5,rim 6]⟩,
⟨[92,108],[rim 0,rim 5,rim 12,rim 6]⟩,
⟨[92,124],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 12,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb10 : bankOK marks b10 = true := by decide
private def b11 : Bank := .block 115 [
⟨[92,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 12,rim 5]⟩,
⟨[92,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 12,rim 5]⟩,
⟨[92,140],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 12,rim 5]⟩,
⟨[92,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 12,rim 5]⟩,
⟨[92,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 12,rim 5]⟩,
⟨[92,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 12,rim 5]⟩,
⟨[92,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 12,rim 5]⟩,
⟨[92,363],[rim 0,rim 5,rim 12,rim 3,rim 2,rim 11,tipNode 6 11,rim 6]⟩,
⟨[92,347,396],[rim 1,rim 2,rim 11,tipNode 5 11,rim 5,rim 12,tipNode 8 12,rim 8]⟩,
⟨[86,89],[rim 0,rim 4,rim 3,rim 11,rim 2,rim 9,rim 5,rim 6]⟩,
⟨[89,92],[rim 0,rim 1,rim 2,rim 9,rim 5,rim 12,rim 3,rim 4]⟩,
⟨[89,108],[rim 0,rim 5,rim 9,rim 2,rim 11,rim 3,rim 12,rim 6]⟩,
⟨[89,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[89,125],[rim 0,rim 4,rim 13,rim 7,rim 1,rim 2,rim 9,rim 5]⟩,
⟨[89,126],[rim 0,rim 4,rim 14,rim 7,rim 1,rim 2,rim 9,rim 5]⟩,
⟨[89,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[89,141],[rim 0,rim 4,rim 13,rim 8,rim 1,rim 2,rim 9,rim 5]⟩,
⟨[89,142],[rim 0,rim 4,rim 14,rim 8,rim 1,rim 2,rim 9,rim 5]⟩,
⟨[89,157],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 9,rim 5]⟩,
⟨[89,158],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 9,rim 5]⟩,
⟨[89,363],[rim 0,rim 5,rim 9,rim 2,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[89,347,414],[rim 3,rim 4,rim 14,tipNode 9 14,rim 9,rim 5,tipNode 5 11,rim 11]⟩,
⟨[107,108],[rim 0,rim 1,rim 2,rim 11,rim 6,rim 12,rim 3,rim 4]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb11 : bankOK marks b11 = true := by decide
private def b9 : Bank := .fork 115 b10 b11
private theorem okb9 : bankOK marks b9 = true := Bool.and_eq_true_iff.mpr ⟨okb10,okb11⟩
private def b13 : Bank := .block 138 [
⟨[107,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 11,rim 6]⟩,
⟨[107,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[107,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[107,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 11,rim 6]⟩,
⟨[107,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[107,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[107,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[107,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[107,380],[rim 0,rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 11,rim 6]⟩,
⟨[107,396],[rim 0,rim 1,rim 8,tipNode 8 12,rim 12,rim 3,rim 11,rim 6]⟩,
⟨[107,413],[rim 0,rim 4,rim 13,tipNode 9 13,rim 9,rim 2,rim 11,rim 6]⟩,
⟨[107,414],[rim 0,rim 4,rim 14,tipNode 9 14,rim 9,rim 2,rim 11,rim 6]⟩,
⟨[92,107,347],[rim 0,rim 4,rim 3,rim 12,rim 5,tipNode 5 11,rim 11,rim 6]⟩,
⟨[89,107,347],[rim 0,rim 1,rim 2,rim 9,rim 5,tipNode 5 11,rim 11,rim 6]⟩,
⟨[86,105],[rim 0,rim 4,rim 3,rim 11,rim 2,rim 9,rim 6,rim 5]⟩,
⟨[89,105],[rim 0,rim 5,rim 9,rim 6]⟩,
⟨[92,105],[rim 0,rim 5,rim 12,rim 3,rim 11,rim 2,rim 9,rim 6]⟩,
⟨[105,107],[rim 0,rim 1,rim 2,rim 9,rim 6,rim 11,rim 3,rim 4]⟩,
⟨[105,108],[rim 0,rim 1,rim 2,rim 9,rim 6,rim 12,rim 3,rim 4]⟩,
⟨[105,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[105,125],[rim 0,rim 4,rim 13,rim 7,rim 1,rim 2,rim 9,rim 6]⟩,
⟨[105,126],[rim 0,rim 4,rim 14,rim 7,rim 1,rim 2,rim 9,rim 6]⟩,
⟨[105,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 9,rim 6]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb13 : bankOK marks b13 = true := by decide
private def b14 : Bank := .block 161 [
⟨[105,141],[rim 0,rim 4,rim 13,rim 8,rim 1,rim 2,rim 9,rim 6]⟩,
⟨[105,142],[rim 0,rim 4,rim 14,rim 8,rim 1,rim 2,rim 9,rim 6]⟩,
⟨[105,157],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 9,rim 6]⟩,
⟨[105,158],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 9,rim 6]⟩,
⟨[105,347],[rim 0,rim 5,tipNode 5 11,rim 11,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[105,363,414],[rim 3,rim 4,rim 14,tipNode 9 14,rim 9,rim 6,tipNode 6 11,rim 11]⟩,
⟨[89,91],[rim 0,rim 1,rim 2,rim 9,rim 5,rim 11,rim 3,rim 4]⟩,
⟨[91,92],[rim 0,rim 1,rim 2,rim 11,rim 5,rim 12,rim 3,rim 4]⟩,
⟨[91,107],[rim 0,rim 5,rim 11,rim 6]⟩,
⟨[91,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 11,rim 5]⟩,
⟨[91,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[91,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[91,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 11,rim 5]⟩,
⟨[91,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[91,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[91,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 11,rim 5]⟩,
⟨[91,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 11,rim 5]⟩,
⟨[91,380],[rim 0,rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 11,rim 5]⟩,
⟨[91,396],[rim 0,rim 1,rim 8,tipNode 8 12,rim 12,rim 3,rim 11,rim 5]⟩,
⟨[91,413],[rim 0,rim 4,rim 13,tipNode 9 13,rim 9,rim 2,rim 11,rim 5]⟩,
⟨[91,414],[rim 0,rim 4,rim 14,tipNode 9 14,rim 9,rim 2,rim 11,rim 5]⟩,
⟨[91,108,363],[rim 0,rim 4,rim 3,rim 12,rim 6,tipNode 6 11,rim 11,rim 5]⟩,
⟨[91,105,363],[rim 0,rim 1,rim 2,rim 9,rim 6,tipNode 6 11,rim 11,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb14 : bankOK marks b14 = true := by decide
private def b12 : Bank := .fork 161 b13 b14
private theorem okb12 : bankOK marks b12 = true := Bool.and_eq_true_iff.mpr ⟨okb13,okb14⟩
private def b8 : Bank := .fork 138 b9 b12
private theorem okb8 : bankOK marks b8 = true := Bool.and_eq_true_iff.mpr ⟨okb9,okb12⟩
private def b0 : Bank := .fork 92 b1 b8
private theorem okb0 : bankOK marks b0 = true := Bool.and_eq_true_iff.mpr ⟨okb1,okb8⟩
private def t13 : Plan := (.split 86 (.split 120 (.leaf [⟨[158,347],[49]⟩,⟨[222,413],[50]⟩,⟨[380],[]⟩,⟨[396],[]⟩,⟨[363],[]⟩,⟨[414],[]⟩] []) (.leaf [⟨[158,347],[49]⟩,⟨[222,413],[50]⟩,⟨[363],[]⟩,⟨[414],[]⟩,⟨[120],[]⟩] [(380,51),(396,52)])) (.split 120 (.split 222 (.leaf [⟨[158],[]⟩,⟨[380],[]⟩,⟨[396],[]⟩,⟨[413],[]⟩,⟨[414],[]⟩,⟨[86],[]⟩] [(347,53),(363,54)]) (.leaf [⟨[158],[]⟩,⟨[380],[]⟩,⟨[396],[]⟩,⟨[86],[]⟩,⟨[222],[]⟩] [(347,53),(363,54),(413,50),(414,55)])) (.split 222 (.leaf [⟨[158],[]⟩,⟨[413],[]⟩,⟨[414],[]⟩,⟨[86],[]⟩,⟨[120],[]⟩] [(347,53),(363,54),(380,51),(396,52)]) (.leaf [⟨[158],[]⟩,⟨[86],[]⟩,⟨[120],[]⟩,⟨[222],[]⟩] [(347,53),(363,54),(380,51),(396,52),(413,50),(414,55)]))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt13 : planOK domain (clauses b0) (limit marks) t13 [] [157,140,126,141,124,142,125,108,92,89,107,105,91] = true := by decide
private def t14 : Plan := (.split 120 (.split 222 (.leaf [⟨[86],[]⟩,⟨[380],[]⟩,⟨[396],[]⟩,⟨[413],[]⟩,⟨[414],[]⟩,⟨[157],[]⟩] [(158,56),(347,57),(363,58)]) (.leaf [⟨[86],[]⟩,⟨[380],[]⟩,⟨[396],[]⟩,⟨[157],[]⟩,⟨[222],[]⟩] [(158,56),(347,57),(363,58),(413,50),(414,55)])) (.split 222 (.leaf [⟨[86],[]⟩,⟨[413],[]⟩,⟨[414],[]⟩,⟨[120],[]⟩,⟨[157],[]⟩] [(158,56),(347,57),(363,58),(380,51),(396,52)]) (.leaf [⟨[86],[]⟩,⟨[120],[]⟩,⟨[157],[]⟩,⟨[222],[]⟩] [(158,56),(347,57),(363,58),(380,51),(396,52),(413,50),(414,55)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt14 : planOK domain (clauses b0) (limit marks) t14 [157] [140,126,141,124,142,125,108,92,89,107,105,91] = true := by decide
private def t12 : Plan := .split 157 t13 t14
private theorem okt12 : planOK domain (clauses b0) (limit marks) t12 [] [140,126,141,124,142,125,108,92,89,107,105,91] = true := Bool.and_eq_true_iff.mpr ⟨okt13,okt14⟩
private def t15 : Plan := (.split 120 (.split 222 (.leaf [⟨[86],[]⟩,⟨[380],[]⟩,⟨[396],[]⟩,⟨[413],[]⟩,⟨[414],[]⟩,⟨[140],[]⟩] [(157,59),(158,60),(347,61),(363,62)]) (.leaf [⟨[86],[]⟩,⟨[380],[]⟩,⟨[396],[]⟩,⟨[140],[]⟩,⟨[222],[]⟩] [(157,59),(158,60),(347,61),(363,62),(413,50),(414,55)])) (.split 222 (.leaf [⟨[86],[]⟩,⟨[413],[]⟩,⟨[414],[]⟩,⟨[120],[]⟩,⟨[140],[]⟩] [(157,59),(158,60),(347,61),(363,62),(380,51),(396,52)]) (.leaf [⟨[86],[]⟩,⟨[120],[]⟩,⟨[140],[]⟩,⟨[222],[]⟩] [(157,59),(158,60),(347,61),(363,62),(380,51),(396,52),(413,50),(414,55)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt15 : planOK domain (clauses b0) (limit marks) t15 [140] [126,141,124,142,125,108,92,89,107,105,91] = true := by decide
private def t11 : Plan := .split 140 t12 t15
private theorem okt11 : planOK domain (clauses b0) (limit marks) t11 [] [126,141,124,142,125,108,92,89,107,105,91] = true := Bool.and_eq_true_iff.mpr ⟨okt12,okt15⟩
private def t16 : Plan := (.leaf [⟨[86,363],[54]⟩,⟨[140,157,347],[59,61,57]⟩,⟨[414,380],[68]⟩,⟨[126],[]⟩] [(120,63),(158,64),(222,65),(396,66),(413,67)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt16 : planOK domain (clauses b0) (limit marks) t16 [126] [141,124,142,125,108,92,89,107,105,91] = true := by decide
private def t10 : Plan := .split 126 t11 t16
private theorem okt10 : planOK domain (clauses b0) (limit marks) t10 [] [141,124,142,125,108,92,89,107,105,91] = true := Bool.and_eq_true_iff.mpr ⟨okt11,okt16⟩
private def t17 : Plan := (.leaf [⟨[86,347],[53]⟩,⟨[126,158,413],[64,67,75]⟩,⟨[396],[]⟩,⟨[363],[]⟩,⟨[141],[]⟩] [(120,69),(140,70),(157,71),(222,72),(380,73),(414,74)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt17 : planOK domain (clauses b0) (limit marks) t17 [141] [124,142,125,108,92,89,107,105,91] = true := by decide
private def t9 : Plan := .split 141 t10 t17
private theorem okt9 : planOK domain (clauses b0) (limit marks) t9 [] [124,142,125,108,92,89,107,105,91] = true := Bool.and_eq_true_iff.mpr ⟨okt10,okt17⟩
private def t18 : Plan := (.split 141 (.split 120 (.split 222 (.leaf [⟨[86],[]⟩,⟨[380],[]⟩,⟨[396],[]⟩,⟨[413],[]⟩,⟨[414],[]⟩,⟨[124],[]⟩] [(126,76),(140,77),(157,78),(158,79),(347,80),(363,81)]) (.leaf [⟨[86],[]⟩,⟨[380],[]⟩,⟨[396],[]⟩,⟨[124],[]⟩,⟨[222],[]⟩] [(126,65),(140,77),(157,78),(158,79),(347,80),(363,81),(413,50),(414,55)])) (.split 222 (.leaf [⟨[86],[]⟩,⟨[413],[]⟩,⟨[414],[]⟩,⟨[120],[]⟩,⟨[124],[]⟩] [(126,63),(140,77),(157,78),(158,79),(347,80),(363,81),(380,51),(396,52)]) (.leaf [⟨[86],[]⟩,⟨[120],[]⟩,⟨[124],[]⟩,⟨[222],[]⟩] [(126,63),(140,77),(157,78),(158,79),(347,80),(363,81),(380,51),(396,52),(413,50),(414,55)]))) (.leaf [⟨[86],[]⟩,⟨[413],[]⟩,⟨[124],[]⟩,⟨[141],[]⟩] [(120,69),(126,76),(140,70),(157,71),(158,79),(222,72),(347,80),(363,81),(380,73),(396,82),(414,74)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt18 : planOK domain (clauses b0) (limit marks) t18 [124] [142,125,108,92,89,107,105,91] = true := by decide
private def t8 : Plan := .split 124 t9 t18
private theorem okt8 : planOK domain (clauses b0) (limit marks) t8 [] [142,125,108,92,89,107,105,91] = true := Bool.and_eq_true_iff.mpr ⟨okt9,okt18⟩
private def t19 : Plan := (.leaf [⟨[86,363],[54]⟩,⟨[124,157,347],[78,80,57]⟩,⟨[414,396],[91]⟩,⟨[142],[]⟩] [(120,83),(126,84),(140,85),(141,86),(158,87),(222,88),(380,89),(413,90)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt19 : planOK domain (clauses b0) (limit marks) t19 [142] [125,108,92,89,107,105,91] = true := by decide
private def t7 : Plan := .split 142 t8 t19
private theorem okt7 : planOK domain (clauses b0) (limit marks) t7 [] [125,108,92,89,107,105,91] = true := Bool.and_eq_true_iff.mpr ⟨okt8,okt19⟩
private def t20 : Plan := (.leaf [⟨[86,347],[53]⟩,⟨[142,140,158],[85,87,60]⟩,⟨[380,413],[100]⟩,⟨[363],[]⟩,⟨[125],[]⟩] [(120,92),(124,93),(126,94),(141,95),(157,96),(222,97),(396,98),(414,99)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt20 : planOK domain (clauses b0) (limit marks) t20 [125] [108,92,89,107,105,91] = true := by decide
private def t6 : Plan := .split 125 t7 t20
private theorem okt6 : planOK domain (clauses b0) (limit marks) t6 [] [108,92,89,107,105,91] = true := Bool.and_eq_true_iff.mpr ⟨okt7,okt20⟩
private def t21 : Plan := (.leaf [⟨[120,380],[51]⟩,⟨[222,413],[50]⟩,⟨[363,396],[111]⟩,⟨[414],[]⟩,⟨[108],[]⟩] [(86,101),(124,102),(125,103),(126,104),(140,105),(141,106),(142,107),(157,108),(158,109),(347,110)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt21 : planOK domain (clauses b0) (limit marks) t21 [108] [92,89,107,105,91] = true := by decide
private def t5 : Plan := .split 108 t6 t21
private theorem okt5 : planOK domain (clauses b0) (limit marks) t5 [] [92,89,107,105,91] = true := Bool.and_eq_true_iff.mpr ⟨okt6,okt21⟩
private def t22 : Plan := (.leaf [⟨[120,380],[51]⟩,⟨[222,413],[50]⟩,⟨[347,396],[123]⟩,⟨[414],[]⟩,⟨[92],[]⟩] [(86,112),(108,113),(124,114),(125,115),(126,116),(140,117),(141,118),(142,119),(157,120),(158,121),(363,122)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt22 : planOK domain (clauses b0) (limit marks) t22 [92] [89,107,105,91] = true := by decide
private def t4 : Plan := .split 92 t5 t22
private theorem okt4 : planOK domain (clauses b0) (limit marks) t4 [] [89,107,105,91] = true := Bool.and_eq_true_iff.mpr ⟨okt5,okt22⟩
private def t23 : Plan := (.leaf [⟨[120,380],[51]⟩,⟨[222,413],[50]⟩,⟨[347,414],[136]⟩,⟨[396],[]⟩,⟨[89],[]⟩] [(86,124),(92,125),(108,126),(124,127),(125,128),(126,129),(140,130),(141,131),(142,132),(157,133),(158,134),(363,135)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt23 : planOK domain (clauses b0) (limit marks) t23 [89] [107,105,91] = true := by decide
private def t3 : Plan := .split 89 t4 t23
private theorem okt3 : planOK domain (clauses b0) (limit marks) t3 [] [107,105,91] = true := Bool.and_eq_true_iff.mpr ⟨okt4,okt23⟩
private def t24 : Plan := (.split 86 (.split 89 (.split 92 (.leaf [⟨[222],[]⟩,⟨[120],[]⟩,⟨[347],[]⟩,⟨[363],[]⟩,⟨[107],[]⟩] [(108,137),(124,138),(125,139),(126,140),(140,141),(141,142),(142,143),(157,144),(158,145),(380,146),(396,147),(413,148),(414,149)]) (.leaf [⟨[222],[]⟩,⟨[120],[]⟩,⟨[92],[]⟩,⟨[107],[]⟩] [(108,113),(124,114),(125,115),(126,116),(140,117),(141,118),(142,119),(157,120),(158,121),(347,150),(363,122),(380,146),(396,147),(413,148),(414,149)])) (.leaf [⟨[222],[]⟩,⟨[120],[]⟩,⟨[89],[]⟩,⟨[107],[]⟩] [(92,125),(108,126),(124,127),(125,128),(126,129),(140,130),(141,131),(142,132),(157,133),(158,134),(347,151),(363,135),(380,146),(396,147),(413,148),(414,149)])) (.leaf [⟨[222],[]⟩,⟨[120],[]⟩,⟨[86],[]⟩,⟨[107],[]⟩] [(89,124),(92,112),(108,101),(124,138),(125,139),(126,140),(140,141),(141,142),(142,143),(157,144),(158,145),(347,53),(363,54),(380,146),(396,147),(413,148),(414,149)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt24 : planOK domain (clauses b0) (limit marks) t24 [107] [105,91] = true := by decide
private def t2 : Plan := .split 107 t3 t24
private theorem okt2 : planOK domain (clauses b0) (limit marks) t2 [] [105,91] = true := Bool.and_eq_true_iff.mpr ⟨okt3,okt24⟩
private def t25 : Plan := (.leaf [⟨[120,380],[51]⟩,⟨[222,413],[50]⟩,⟨[363,414],[166]⟩,⟨[396],[]⟩,⟨[105],[]⟩] [(86,152),(89,153),(92,154),(107,155),(108,156),(124,157),(125,158),(126,159),(140,160),(141,161),(142,162),(157,163),(158,164),(347,165)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt25 : planOK domain (clauses b0) (limit marks) t25 [105] [91] = true := by decide
private def t1 : Plan := .split 105 t2 t25
private theorem okt1 : planOK domain (clauses b0) (limit marks) t1 [] [91] = true := Bool.and_eq_true_iff.mpr ⟨okt2,okt25⟩
private def t26 : Plan := (.split 86 (.split 105 (.split 108 (.leaf [⟨[222],[]⟩,⟨[120],[]⟩,⟨[347],[]⟩,⟨[363],[]⟩,⟨[91],[]⟩] [(89,167),(92,168),(107,169),(124,170),(125,171),(126,172),(140,173),(141,174),(142,175),(157,176),(158,177),(380,178),(396,179),(413,180),(414,181)]) (.leaf [⟨[222],[]⟩,⟨[120],[]⟩,⟨[91],[]⟩,⟨[108],[]⟩] [(89,126),(92,113),(107,137),(124,102),(125,103),(126,104),(140,105),(141,106),(142,107),(157,108),(158,109),(347,110),(363,182),(380,178),(396,179),(413,180),(414,181)])) (.leaf [⟨[222],[]⟩,⟨[120],[]⟩,⟨[91],[]⟩,⟨[105],[]⟩] [(89,153),(92,154),(107,155),(108,156),(124,157),(125,158),(126,159),(140,160),(141,161),(142,162),(157,163),(158,164),(347,165),(363,183),(380,178),(396,179),(413,180),(414,181)])) (.leaf [⟨[222],[]⟩,⟨[120],[]⟩,⟨[86],[]⟩,⟨[91],[]⟩] [(89,124),(92,112),(105,152),(107,169),(108,101),(124,170),(125,171),(126,172),(140,173),(141,174),(142,175),(157,176),(158,177),(347,53),(363,54),(380,178),(396,179),(413,180),(414,181)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt26 : planOK domain (clauses b0) (limit marks) t26 [91] [] = true := by decide
private def t0 : Plan := .split 91 t1 t26
private theorem okt0 : planOK domain (clauses b0) (limit marks) t0 [] [] = true := Bool.and_eq_true_iff.mpr ⟨okt1,okt26⟩
def data : Deck := ⟨domain,b0,[(87,0),(88,1),(93,2),(94,3),(103,4),(104,5),(109,6),(110,7),(121,8),(123,9),(137,10),(139,11),(155,12),(156,13),(188,14),(189,15),(190,16),(205,17),(206,18),(342,19),(343,20),(344,21),(345,22),(348,23),(349,24),(350,25),(359,26),(360,27),(361,28),(364,29),(365,30),(366,31),(376,32),(377,33),(379,34),(381,35),(382,36),(393,37),(395,38),(397,39),(398,40),(411,41),(412,42),(444,43),(445,44),(446,45),(461,46),(462,47),(478,48)],t0⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ok : accepts marks data = true := by
  unfold accepts
  simp only [Bool.and_eq_true]
  exact ⟨⟨okb0,by decide⟩,okt0⟩
end Deck4
end Pentagon64Finite.Weighted
namespace Pentagon64Finite.Weighted
namespace Deck8
private def marks : Fin 5 → Bool := ![false,false,false,true,false]
private def domain : List Nat := [86,89,90,91,105,106,107,120,123,125,126,139,141,142,154,158,174,347,363,381,397,414,430]
private def b3 : Bank := .block 0 [
⟨[87],[rim 0,rim 1,rim 7,rim 5]⟩,
⟨[88],[rim 0,rim 1,rim 8,rim 5]⟩,
⟨[93],[rim 0,rim 4,rim 13,rim 5]⟩,
⟨[94],[rim 0,rim 1,rim 2,rim 3,rim 13,rim 4,rim 14,rim 5]⟩,
⟨[103],[rim 0,rim 1,rim 7,rim 6]⟩,
⟨[104],[rim 0,rim 1,rim 8,rim 6]⟩,
⟨[109],[rim 0,rim 4,rim 13,rim 6]⟩,
⟨[110],[rim 0,rim 1,rim 2,rim 3,rim 13,rim 4,rim 14,rim 6]⟩,
⟨[121],[rim 0,rim 1,rim 7,rim 9,rim 2,rim 3,rim 13,rim 4]⟩,
⟨[122],[rim 0,rim 1,rim 7,rim 10,rim 2,rim 3,rim 13,rim 4]⟩,
⟨[137],[rim 0,rim 1,rim 8,rim 9,rim 2,rim 3,rim 13,rim 4]⟩,
⟨[138],[rim 0,rim 1,rim 8,rim 10,rim 2,rim 3,rim 13,rim 4]⟩,
⟨[155],[rim 0,rim 1,rim 2,rim 9,rim 11,rim 3,rim 13,rim 4]⟩,
⟨[157],[rim 2,rim 3,rim 13,rim 9]⟩,
⟨[171],[rim 0,rim 1,rim 2,rim 10,rim 11,rim 3,rim 13,rim 4]⟩,
⟨[173],[rim 2,rim 3,rim 13,rim 10]⟩,
⟨[189],[rim 3,rim 4,rim 13,rim 11]⟩,
⟨[190],[rim 3,rim 4,rim 14,rim 11]⟩,
⟨[222],[rim 3,rim 4,rim 14,rim 13]⟩,
⟨[342],[rim 0,rim 5,tipNode 5 6,rim 6]⟩,
⟨[343],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,tipNode 5 7,rim 5]⟩,
⟨[344],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,tipNode 5 8,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb3 : bankOK marks b3 = true := by decide
private def b4 : Bank := .block 22 [
⟨[345],[rim 0,rim 4,rim 13,rim 3,rim 2,rim 9,tipNode 5 9,rim 5]⟩,
⟨[346],[rim 0,rim 4,rim 13,rim 3,rim 2,rim 10,tipNode 5 10,rim 5]⟩,
⟨[349],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 5 13,rim 5]⟩,
⟨[350],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,tipNode 5 14,rim 5]⟩,
⟨[359],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,tipNode 6 7,rim 6]⟩,
⟨[360],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,tipNode 6 8,rim 6]⟩,
⟨[361],[rim 0,rim 4,rim 13,rim 3,rim 2,rim 9,tipNode 6 9,rim 6]⟩,
⟨[362],[rim 0,rim 4,rim 13,rim 3,rim 2,rim 10,tipNode 6 10,rim 6]⟩,
⟨[365],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 6 13,rim 6]⟩,
⟨[366],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,tipNode 6 14,rim 6]⟩,
⟨[376],[rim 1,rim 7,tipNode 7 8,rim 8]⟩,
⟨[377],[rim 0,rim 1,rim 7,tipNode 7 9,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[378],[rim 0,rim 1,rim 7,tipNode 7 10,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[379],[rim 0,rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 13,rim 4]⟩,
⟨[382],[rim 1,rim 2,rim 3,rim 13,rim 4,rim 14,tipNode 7 14,rim 7]⟩,
⟨[393],[rim 0,rim 1,rim 8,tipNode 8 9,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[394],[rim 0,rim 1,rim 8,tipNode 8 10,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[395],[rim 0,rim 1,rim 8,tipNode 8 11,rim 11,rim 3,rim 13,rim 4]⟩,
⟨[398],[rim 1,rim 2,rim 3,rim 13,rim 4,rim 14,tipNode 8 14,rim 8]⟩,
⟨[410],[rim 2,rim 9,tipNode 9 10,rim 10]⟩,
⟨[411],[rim 0,rim 1,rim 2,rim 9,tipNode 9 11,rim 11,rim 3,rim 4]⟩,
⟨[413],[rim 0,rim 1,rim 2,rim 9,tipNode 9 13,rim 13,rim 3,rim 4]⟩,
⟨[427],[rim 0,rim 1,rim 2,rim 10,tipNode 10 11,rim 11,rim 3,rim 4]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb4 : bankOK marks b4 = true := by decide
private def b2 : Bank := .fork 22 b3 b4
private theorem okb2 : bankOK marks b2 = true := Bool.and_eq_true_iff.mpr ⟨okb3,okb4⟩
private def b6 : Bank := .block 45 [
⟨[429],[rim 0,rim 1,rim 2,rim 10,tipNode 10 13,rim 13,rim 3,rim 4]⟩,
⟨[445],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 11 13,rim 13,rim 4]⟩,
⟨[446],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 11 14,rim 14,rim 4]⟩,
⟨[478],[rim 0,rim 1,rim 2,rim 3,rim 13,tipNode 13 14,rim 14,rim 4]⟩,
⟨[154,414],[rim 0,rim 1,rim 2,rim 10,rim 9,tipNode 9 14,rim 14,rim 4]⟩,
⟨[174,381],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 13,tipNode 7 13,rim 7]⟩,
⟨[120,381],[rim 0,rim 1,rim 8,rim 7,tipNode 7 13,rim 13,rim 3,rim 4]⟩,
⟨[120,397],[rim 0,rim 1,rim 7,rim 8,tipNode 8 13,rim 13,rim 3,rim 4]⟩,
⟨[154,430],[rim 0,rim 1,rim 2,rim 9,rim 10,tipNode 10 14,rim 14,rim 4]⟩,
⟨[86,347],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 5 11,rim 5,rim 6]⟩,
⟨[86,363],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 6 11,rim 6,rim 5]⟩,
⟨[158,174],[rim 2,rim 9,rim 14,rim 10]⟩,
⟨[158,381],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 13,tipNode 7 13,rim 7]⟩,
⟨[158,397],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[107,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[107,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[107,381],[rim 0,rim 1,rim 7,tipNode 7 13,rim 13,rim 3,rim 11,rim 6]⟩,
⟨[107,397],[rim 0,rim 1,rim 8,tipNode 8 13,rim 13,rim 3,rim 11,rim 6]⟩,
⟨[91,107],[rim 0,rim 5,rim 11,rim 6]⟩,
⟨[91,158],[rim 0,rim 4,rim 14,rim 9,rim 2,rim 3,rim 11,rim 5]⟩,
⟨[91,174],[rim 0,rim 4,rim 14,rim 10,rim 2,rim 3,rim 11,rim 5]⟩,
⟨[91,381],[rim 0,rim 1,rim 7,tipNode 7 13,rim 13,rim 3,rim 11,rim 5]⟩,
⟨[91,397],[rim 0,rim 1,rim 8,tipNode 8 13,rim 13,rim 3,rim 11,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb6 : bankOK marks b6 = true := by decide
private def b7 : Bank := .block 68 [
⟨[86,105],[rim 0,rim 4,rim 13,rim 3,rim 2,rim 9,rim 6,rim 5]⟩,
⟨[105,107],[rim 0,rim 1,rim 2,rim 9,rim 6,rim 11,rim 3,rim 4]⟩,
⟨[105,154],[rim 0,rim 4,rim 13,rim 3,rim 2,rim 10,rim 9,rim 6]⟩,
⟨[105,158],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 9,rim 6]⟩,
⟨[105,347],[rim 0,rim 5,tipNode 5 11,rim 11,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[105,430],[rim 0,rim 4,rim 14,tipNode 10 14,rim 10,rim 2,rim 9,rim 6]⟩,
⟨[105,363,414],[rim 3,rim 4,rim 14,tipNode 9 14,rim 9,rim 6,tipNode 6 11,rim 11]⟩,
⟨[86,90],[rim 0,rim 4,rim 13,rim 3,rim 2,rim 10,rim 5,rim 6]⟩,
⟨[90,91],[rim 0,rim 1,rim 2,rim 10,rim 5,rim 11,rim 3,rim 4]⟩,
⟨[90,154],[rim 0,rim 4,rim 13,rim 3,rim 2,rim 9,rim 10,rim 5]⟩,
⟨[90,174],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 10,rim 5]⟩,
⟨[90,363],[rim 0,rim 5,rim 10,rim 2,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[90,414],[rim 0,rim 4,rim 14,tipNode 9 14,rim 9,rim 2,rim 10,rim 5]⟩,
⟨[90,347,430],[rim 3,rim 4,rim 14,tipNode 10 14,rim 10,rim 5,tipNode 5 11,rim 11]⟩,
⟨[86,106],[rim 0,rim 4,rim 13,rim 3,rim 2,rim 10,rim 6,rim 5]⟩,
⟨[90,106],[rim 0,rim 5,rim 10,rim 6]⟩,
⟨[105,106],[rim 2,rim 9,rim 6,rim 10]⟩,
⟨[106,107],[rim 0,rim 1,rim 2,rim 10,rim 6,rim 11,rim 3,rim 4]⟩,
⟨[106,154],[rim 0,rim 4,rim 13,rim 3,rim 2,rim 9,rim 10,rim 6]⟩,
⟨[106,174],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 10,rim 6]⟩,
⟨[106,347],[rim 0,rim 5,tipNode 5 11,rim 11,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[106,414],[rim 0,rim 4,rim 14,tipNode 9 14,rim 9,rim 2,rim 10,rim 6]⟩,
⟨[106,363,430],[rim 3,rim 4,rim 14,tipNode 10 14,rim 10,rim 6,tipNode 6 11,rim 11]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb7 : bankOK marks b7 = true := by decide
private def b5 : Bank := .fork 68 b6 b7
private theorem okb5 : bankOK marks b5 = true := Bool.and_eq_true_iff.mpr ⟨okb6,okb7⟩
private def b1 : Bank := .fork 45 b2 b5
private theorem okb1 : bankOK marks b1 = true := Bool.and_eq_true_iff.mpr ⟨okb2,okb5⟩
private def b10 : Bank := .block 91 [
⟨[86,89],[rim 0,rim 4,rim 13,rim 3,rim 2,rim 9,rim 5,rim 6]⟩,
⟨[89,90],[rim 2,rim 9,rim 5,rim 10]⟩,
⟨[89,91],[rim 0,rim 1,rim 2,rim 9,rim 5,rim 11,rim 3,rim 4]⟩,
⟨[89,105],[rim 0,rim 5,rim 9,rim 6]⟩,
⟨[89,154],[rim 0,rim 4,rim 13,rim 3,rim 2,rim 10,rim 9,rim 5]⟩,
⟨[89,158],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 14,rim 9,rim 5]⟩,
⟨[89,363],[rim 0,rim 5,rim 9,rim 2,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[89,430],[rim 0,rim 4,rim 14,tipNode 10 14,rim 10,rim 2,rim 9,rim 5]⟩,
⟨[89,347,414],[rim 3,rim 4,rim 14,tipNode 9 14,rim 9,rim 5,tipNode 5 11,rim 11]⟩,
⟨[89,142],[rim 0,rim 4,rim 14,rim 8,rim 1,rim 2,rim 9,rim 5]⟩,
⟨[90,142],[rim 0,rim 4,rim 14,rim 8,rim 1,rim 2,rim 10,rim 5]⟩,
⟨[91,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[105,142],[rim 0,rim 4,rim 14,rim 8,rim 1,rim 2,rim 9,rim 6]⟩,
⟨[106,142],[rim 0,rim 4,rim 14,rim 8,rim 1,rim 2,rim 10,rim 6]⟩,
⟨[107,142],[rim 0,rim 1,rim 8,rim 14,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[120,142],[rim 1,rim 2,rim 3,rim 13,rim 4,rim 14,rim 8,rim 7]⟩,
⟨[142,158],[rim 0,rim 1,rim 8,rim 14,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[142,174],[rim 0,rim 1,rim 8,rim 14,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[142,381],[rim 1,rim 7,tipNode 7 13,rim 13,rim 3,rim 4,rim 14,rim 8]⟩,
⟨[142,397,430],[rim 2,rim 3,rim 13,tipNode 8 13,rim 8,rim 14,tipNode 10 14,rim 10]⟩,
⟨[89,126],[rim 0,rim 4,rim 14,rim 7,rim 1,rim 2,rim 9,rim 5]⟩,
⟨[90,126],[rim 0,rim 4,rim 14,rim 7,rim 1,rim 2,rim 10,rim 5]⟩,
⟨[91,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 11,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb10 : bankOK marks b10 = true := by decide
private def b11 : Bank := .block 114 [
⟨[105,126],[rim 0,rim 4,rim 14,rim 7,rim 1,rim 2,rim 9,rim 6]⟩,
⟨[106,126],[rim 0,rim 4,rim 14,rim 7,rim 1,rim 2,rim 10,rim 6]⟩,
⟨[107,126],[rim 0,rim 1,rim 7,rim 14,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[120,126],[rim 1,rim 2,rim 3,rim 13,rim 4,rim 14,rim 7,rim 8]⟩,
⟨[126,142],[rim 1,rim 7,rim 14,rim 8]⟩,
⟨[126,158],[rim 0,rim 1,rim 7,rim 14,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[126,174],[rim 0,rim 1,rim 7,rim 14,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[126,397],[rim 1,rim 7,rim 14,rim 4,rim 3,rim 13,tipNode 8 13,rim 8]⟩,
⟨[126,381,430],[rim 2,rim 3,rim 13,tipNode 7 13,rim 7,rim 14,tipNode 10 14,rim 10]⟩,
⟨[89,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[90,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[91,123],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 11,rim 5]⟩,
⟨[105,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[106,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[107,123],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 11,rim 6]⟩,
⟨[120,123],[rim 0,rim 1,rim 8,rim 7,rim 11,rim 3,rim 13,rim 4]⟩,
⟨[123,126],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 7,rim 14,rim 4]⟩,
⟨[123,142],[rim 1,rim 7,rim 11,rim 3,rim 13,rim 4,rim 14,rim 8]⟩,
⟨[123,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[123,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[123,397],[rim 1,rim 7,rim 11,rim 3,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[123,363,381],[rim 0,rim 4,rim 13,tipNode 7 13,rim 7,rim 11,tipNode 6 11,rim 6]⟩,
⟨[89,141],[rim 0,rim 1,rim 8,rim 13,rim 3,rim 2,rim 9,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb11 : bankOK marks b11 = true := by decide
private def b9 : Bank := .fork 114 b10 b11
private theorem okb9 : bankOK marks b9 = true := Bool.and_eq_true_iff.mpr ⟨okb10,okb11⟩
private def b13 : Bank := .block 137 [
⟨[90,141],[rim 0,rim 1,rim 8,rim 13,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[91,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[105,141],[rim 0,rim 1,rim 8,rim 13,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[106,141],[rim 0,rim 1,rim 8,rim 13,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[107,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[141,142],[rim 0,rim 1,rim 2,rim 3,rim 13,rim 8,rim 14,rim 4]⟩,
⟨[141,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 13,rim 8]⟩,
⟨[141,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 3,rim 13,rim 8]⟩,
⟨[141,347],[rim 0,rim 1,rim 8,rim 13,rim 3,rim 11,tipNode 5 11,rim 5]⟩,
⟨[141,363],[rim 0,rim 1,rim 8,rim 13,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[141,414],[rim 1,rim 2,rim 9,tipNode 9 14,rim 14,rim 4,rim 13,rim 8]⟩,
⟨[141,430],[rim 1,rim 2,rim 10,tipNode 10 14,rim 14,rim 4,rim 13,rim 8]⟩,
⟨[126,141,381],[rim 0,rim 1,rim 8,rim 13,tipNode 7 13,rim 7,rim 14,rim 4]⟩,
⟨[123,141,381],[rim 1,rim 2,rim 3,rim 11,rim 7,tipNode 7 13,rim 13,rim 8]⟩,
⟨[89,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[90,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[91,139],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 11,rim 5]⟩,
⟨[105,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[106,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[107,139],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 11,rim 6]⟩,
⟨[120,139],[rim 0,rim 1,rim 7,rim 8,rim 11,rim 3,rim 13,rim 4]⟩,
⟨[123,139],[rim 1,rim 7,rim 11,rim 8]⟩,
⟨[126,139],[rim 1,rim 7,rim 14,rim 4,rim 13,rim 3,rim 11,rim 8]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb13 : bankOK marks b13 = true := by decide
private def b14 : Bank := .block 160 [
⟨[139,141],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 8,rim 13,rim 4]⟩,
⟨[139,142],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 8,rim 14,rim 4]⟩,
⟨[139,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[139,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[139,381],[rim 1,rim 7,tipNode 7 13,rim 13,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[139,363,397],[rim 0,rim 4,rim 13,tipNode 8 13,rim 8,rim 11,tipNode 6 11,rim 6]⟩,
⟨[89,125],[rim 0,rim 1,rim 7,rim 13,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[90,125],[rim 0,rim 1,rim 7,rim 13,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[91,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 11,rim 5]⟩,
⟨[105,125],[rim 0,rim 1,rim 7,rim 13,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[106,125],[rim 0,rim 1,rim 7,rim 13,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[107,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[123,125],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 7,rim 13,rim 4]⟩,
⟨[125,126],[rim 0,rim 1,rim 2,rim 3,rim 13,rim 7,rim 14,rim 4]⟩,
⟨[125,141],[rim 1,rim 7,rim 13,rim 8]⟩,
⟨[125,158],[rim 1,rim 2,rim 9,rim 14,rim 4,rim 3,rim 13,rim 7]⟩,
⟨[125,174],[rim 1,rim 2,rim 10,rim 14,rim 4,rim 3,rim 13,rim 7]⟩,
⟨[125,347],[rim 0,rim 1,rim 7,rim 13,rim 3,rim 11,tipNode 5 11,rim 5]⟩,
⟨[125,363],[rim 0,rim 1,rim 7,rim 13,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[125,414],[rim 1,rim 2,rim 9,tipNode 9 14,rim 14,rim 4,rim 13,rim 7]⟩,
⟨[125,430],[rim 1,rim 2,rim 10,tipNode 10 14,rim 14,rim 4,rim 13,rim 7]⟩,
⟨[125,142,397],[rim 0,rim 1,rim 7,rim 13,tipNode 8 13,rim 8,rim 14,rim 4]⟩,
⟨[125,139,397],[rim 1,rim 2,rim 3,rim 11,rim 8,tipNode 8 13,rim 13,rim 7]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb14 : bankOK marks b14 = true := by decide
private def b12 : Bank := .fork 160 b13 b14
private theorem okb12 : bankOK marks b12 = true := Bool.and_eq_true_iff.mpr ⟨okb13,okb14⟩
private def b8 : Bank := .fork 137 b9 b12
private theorem okb8 : bankOK marks b8 = true := Bool.and_eq_true_iff.mpr ⟨okb9,okb12⟩
private def b0 : Bank := .fork 91 b1 b8
private theorem okb0 : bankOK marks b0 = true := Bool.and_eq_true_iff.mpr ⟨okb1,okb8⟩
private def t13 : Plan := (.split 86 (.split 120 (.leaf [⟨[154,414],[49]⟩,⟨[174,381],[50]⟩,⟨[347],[]⟩,⟨[363],[]⟩,⟨[397],[]⟩,⟨[430],[]⟩] []) (.split 154 (.leaf [⟨[174],[]⟩,⟨[347],[]⟩,⟨[363],[]⟩,⟨[414],[]⟩,⟨[430],[]⟩,⟨[120],[]⟩] [(381,51),(397,52)]) (.leaf [⟨[174],[]⟩,⟨[347],[]⟩,⟨[363],[]⟩,⟨[120],[]⟩,⟨[154],[]⟩] [(381,51),(397,52),(414,49),(430,53)]))) (.split 120 (.leaf [⟨[154,414],[49]⟩,⟨[174,381],[50]⟩,⟨[397],[]⟩,⟨[430],[]⟩,⟨[86],[]⟩] [(347,54),(363,55)]) (.split 154 (.leaf [⟨[174],[]⟩,⟨[414],[]⟩,⟨[430],[]⟩,⟨[86],[]⟩,⟨[120],[]⟩] [(347,54),(363,55),(381,51),(397,52)]) (.leaf [⟨[174],[]⟩,⟨[86],[]⟩,⟨[120],[]⟩,⟨[154],[]⟩] [(347,54),(363,55),(381,51),(397,52),(414,49),(430,53)]))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt13 : planOK domain (clauses b0) (limit marks) t13 [] [158,107,91,105,90,106,89,142,126,123,141,139,125] = true := by decide
private def t14 : Plan := (.split 86 (.split 154 (.leaf [⟨[120],[]⟩,⟨[347],[]⟩,⟨[363],[]⟩,⟨[414],[]⟩,⟨[430],[]⟩,⟨[158],[]⟩] [(174,56),(381,57),(397,58)]) (.leaf [⟨[120],[]⟩,⟨[347],[]⟩,⟨[363],[]⟩,⟨[154],[]⟩,⟨[158],[]⟩] [(174,56),(381,57),(397,58),(414,49),(430,53)])) (.split 154 (.leaf [⟨[120],[]⟩,⟨[414],[]⟩,⟨[430],[]⟩,⟨[86],[]⟩,⟨[158],[]⟩] [(174,56),(347,54),(363,55),(381,57),(397,58)]) (.leaf [⟨[120],[]⟩,⟨[86],[]⟩,⟨[154],[]⟩,⟨[158],[]⟩] [(174,56),(347,54),(363,55),(381,57),(397,58),(414,49),(430,53)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt14 : planOK domain (clauses b0) (limit marks) t14 [158] [107,91,105,90,106,89,142,126,123,141,139,125] = true := by decide
private def t12 : Plan := .split 158 t13 t14
private theorem okt12 : planOK domain (clauses b0) (limit marks) t12 [] [107,91,105,90,106,89,142,126,123,141,139,125] = true := Bool.and_eq_true_iff.mpr ⟨okt13,okt14⟩
private def t15 : Plan := (.split 86 (.split 154 (.leaf [⟨[120],[]⟩,⟨[347],[]⟩,⟨[363],[]⟩,⟨[414],[]⟩,⟨[430],[]⟩,⟨[107],[]⟩] [(158,59),(174,60),(381,61),(397,62)]) (.leaf [⟨[120],[]⟩,⟨[347],[]⟩,⟨[363],[]⟩,⟨[107],[]⟩,⟨[154],[]⟩] [(158,59),(174,60),(381,61),(397,62),(414,49),(430,53)])) (.split 154 (.leaf [⟨[120],[]⟩,⟨[414],[]⟩,⟨[430],[]⟩,⟨[86],[]⟩,⟨[107],[]⟩] [(158,59),(174,60),(347,54),(363,55),(381,61),(397,62)]) (.leaf [⟨[120],[]⟩,⟨[86],[]⟩,⟨[107],[]⟩,⟨[154],[]⟩] [(158,59),(174,60),(347,54),(363,55),(381,61),(397,62),(414,49),(430,53)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt15 : planOK domain (clauses b0) (limit marks) t15 [107] [91,105,90,106,89,142,126,123,141,139,125] = true := by decide
private def t11 : Plan := .split 107 t12 t15
private theorem okt11 : planOK domain (clauses b0) (limit marks) t11 [] [91,105,90,106,89,142,126,123,141,139,125] = true := Bool.and_eq_true_iff.mpr ⟨okt12,okt15⟩
private def t16 : Plan := (.split 86 (.split 154 (.leaf [⟨[120],[]⟩,⟨[347],[]⟩,⟨[363],[]⟩,⟨[414],[]⟩,⟨[430],[]⟩,⟨[91],[]⟩] [(107,63),(158,64),(174,65),(381,66),(397,67)]) (.leaf [⟨[120],[]⟩,⟨[347],[]⟩,⟨[363],[]⟩,⟨[91],[]⟩,⟨[154],[]⟩] [(107,63),(158,64),(174,65),(381,66),(397,67),(414,49),(430,53)])) (.split 154 (.leaf [⟨[120],[]⟩,⟨[414],[]⟩,⟨[430],[]⟩,⟨[86],[]⟩,⟨[91],[]⟩] [(107,63),(158,64),(174,65),(347,54),(363,55),(381,66),(397,67)]) (.leaf [⟨[120],[]⟩,⟨[86],[]⟩,⟨[91],[]⟩,⟨[154],[]⟩] [(107,63),(158,64),(174,65),(347,54),(363,55),(381,66),(397,67),(414,49),(430,53)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt16 : planOK domain (clauses b0) (limit marks) t16 [91] [105,90,106,89,142,126,123,141,139,125] = true := by decide
private def t10 : Plan := .split 91 t11 t16
private theorem okt10 : planOK domain (clauses b0) (limit marks) t10 [] [105,90,106,89,142,126,123,141,139,125] = true := Bool.and_eq_true_iff.mpr ⟨okt11,okt16⟩
private def t17 : Plan := (.leaf [⟨[120,397],[52]⟩,⟨[91,174,381],[65,66,50]⟩,⟨[414,363],[74]⟩,⟨[105],[]⟩] [(86,68),(107,69),(154,70),(158,71),(347,72),(430,73)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt17 : planOK domain (clauses b0) (limit marks) t17 [105] [90,106,89,142,126,123,141,139,125] = true := by decide
private def t9 : Plan := .split 105 t10 t17
private theorem okt9 : planOK domain (clauses b0) (limit marks) t9 [] [90,106,89,142,126,123,141,139,125] = true := Bool.and_eq_true_iff.mpr ⟨okt10,okt17⟩
private def t18 : Plan := (.leaf [⟨[120,381],[51]⟩,⟨[105,107,158],[69,71,59]⟩,⟨[347,430],[81]⟩,⟨[397],[]⟩,⟨[90],[]⟩] [(86,75),(91,76),(154,77),(174,78),(363,79),(414,80)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt18 : planOK domain (clauses b0) (limit marks) t18 [90] [106,89,142,126,123,141,139,125] = true := by decide
private def t8 : Plan := .split 90 t9 t18
private theorem okt8 : planOK domain (clauses b0) (limit marks) t8 [] [106,89,142,126,123,141,139,125] = true := Bool.and_eq_true_iff.mpr ⟨okt9,okt18⟩
private def t19 : Plan := (.leaf [⟨[120,397],[52]⟩,⟨[91,158,381],[64,66,57]⟩,⟨[430,363],[90]⟩,⟨[106],[]⟩] [(86,82),(90,83),(105,84),(107,85),(154,86),(174,87),(347,88),(414,89)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt19 : planOK domain (clauses b0) (limit marks) t19 [106] [89,142,126,123,141,139,125] = true := by decide
private def t7 : Plan := .split 106 t8 t19
private theorem okt7 : planOK domain (clauses b0) (limit marks) t7 [] [89,142,126,123,141,139,125] = true := Bool.and_eq_true_iff.mpr ⟨okt8,okt19⟩
private def t20 : Plan := (.leaf [⟨[120,381],[51]⟩,⟨[106,107,174],[85,87,60]⟩,⟨[347,414],[99]⟩,⟨[397],[]⟩,⟨[89],[]⟩] [(86,91),(90,92),(91,93),(105,94),(154,95),(158,96),(363,97),(430,98)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt20 : planOK domain (clauses b0) (limit marks) t20 [89] [142,126,123,141,139,125] = true := by decide
private def t6 : Plan := .split 89 t7 t20
private theorem okt6 : planOK domain (clauses b0) (limit marks) t6 [] [142,126,123,141,139,125] = true := Bool.and_eq_true_iff.mpr ⟨okt7,okt20⟩
private def t21 : Plan := (.leaf [⟨[86,347],[54]⟩,⟨[154,414],[49]⟩,⟨[397,430],[110]⟩,⟨[363],[]⟩,⟨[142],[]⟩] [(89,100),(90,101),(91,102),(105,103),(106,104),(107,105),(120,106),(158,107),(174,108),(381,109)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt21 : planOK domain (clauses b0) (limit marks) t21 [142] [126,123,141,139,125] = true := by decide
private def t5 : Plan := .split 142 t6 t21
private theorem okt5 : planOK domain (clauses b0) (limit marks) t5 [] [126,123,141,139,125] = true := Bool.and_eq_true_iff.mpr ⟨okt6,okt21⟩
private def t22 : Plan := (.leaf [⟨[86,347],[54]⟩,⟨[154,414],[49]⟩,⟨[381,430],[122]⟩,⟨[363],[]⟩,⟨[126],[]⟩] [(89,111),(90,112),(91,113),(105,114),(106,115),(107,116),(120,117),(142,118),(158,119),(174,120),(397,121)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt22 : planOK domain (clauses b0) (limit marks) t22 [126] [123,141,139,125] = true := by decide
private def t4 : Plan := .split 126 t5 t22
private theorem okt4 : planOK domain (clauses b0) (limit marks) t4 [] [123,141,139,125] = true := Bool.and_eq_true_iff.mpr ⟨okt5,okt22⟩
private def t23 : Plan := (.leaf [⟨[86,347],[54]⟩,⟨[154,414],[49]⟩,⟨[381,363],[135]⟩,⟨[430],[]⟩,⟨[123],[]⟩] [(89,123),(90,124),(91,125),(105,126),(106,127),(107,128),(120,129),(126,130),(142,131),(158,132),(174,133),(397,134)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt23 : planOK domain (clauses b0) (limit marks) t23 [123] [141,139,125] = true := by decide
private def t3 : Plan := .split 123 t4 t23
private theorem okt3 : planOK domain (clauses b0) (limit marks) t3 [] [141,139,125] = true := Bool.and_eq_true_iff.mpr ⟨okt4,okt23⟩
private def t24 : Plan := (.split 120 (.split 123 (.split 126 (.leaf [⟨[86],[]⟩,⟨[154],[]⟩,⟨[381],[]⟩,⟨[397],[]⟩,⟨[141],[]⟩] [(89,136),(90,137),(91,138),(105,139),(106,140),(107,141),(142,142),(158,143),(174,144),(347,145),(363,146),(414,147),(430,148)]) (.leaf [⟨[86],[]⟩,⟨[154],[]⟩,⟨[126],[]⟩,⟨[141],[]⟩] [(89,111),(90,112),(91,113),(105,114),(106,115),(107,116),(142,118),(158,119),(174,120),(347,145),(363,146),(381,149),(397,121),(414,147),(430,148)])) (.leaf [⟨[86],[]⟩,⟨[154],[]⟩,⟨[123],[]⟩,⟨[141],[]⟩] [(89,123),(90,124),(91,125),(105,126),(106,127),(107,128),(126,130),(142,131),(158,132),(174,133),(347,145),(363,146),(381,150),(397,134),(414,147),(430,148)])) (.leaf [⟨[86],[]⟩,⟨[154],[]⟩,⟨[120],[]⟩,⟨[141],[]⟩] [(89,136),(90,137),(91,138),(105,139),(106,140),(107,141),(123,129),(126,117),(142,106),(158,143),(174,144),(347,145),(363,146),(381,51),(397,52),(414,147),(430,148)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt24 : planOK domain (clauses b0) (limit marks) t24 [141] [139,125] = true := by decide
private def t2 : Plan := .split 141 t3 t24
private theorem okt2 : planOK domain (clauses b0) (limit marks) t2 [] [139,125] = true := Bool.and_eq_true_iff.mpr ⟨okt3,okt24⟩
private def t25 : Plan := (.leaf [⟨[86,347],[54]⟩,⟨[154,414],[49]⟩,⟨[397,363],[165]⟩,⟨[430],[]⟩,⟨[139],[]⟩] [(89,151),(90,152),(91,153),(105,154),(106,155),(107,156),(120,157),(123,158),(126,159),(141,160),(142,161),(158,162),(174,163),(381,164)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt25 : planOK domain (clauses b0) (limit marks) t25 [139] [125] = true := by decide
private def t1 : Plan := .split 139 t2 t25
private theorem okt1 : planOK domain (clauses b0) (limit marks) t1 [] [125] = true := Bool.and_eq_true_iff.mpr ⟨okt2,okt25⟩
private def t26 : Plan := (.split 120 (.split 139 (.split 142 (.leaf [⟨[86],[]⟩,⟨[154],[]⟩,⟨[381],[]⟩,⟨[397],[]⟩,⟨[125],[]⟩] [(89,166),(90,167),(91,168),(105,169),(106,170),(107,171),(123,172),(126,173),(141,174),(158,175),(174,176),(347,177),(363,178),(414,179),(430,180)]) (.leaf [⟨[86],[]⟩,⟨[154],[]⟩,⟨[125],[]⟩,⟨[142],[]⟩] [(89,100),(90,101),(91,102),(105,103),(106,104),(107,105),(123,131),(126,118),(141,142),(158,107),(174,108),(347,177),(363,178),(381,109),(397,181),(414,179),(430,180)])) (.leaf [⟨[86],[]⟩,⟨[154],[]⟩,⟨[125],[]⟩,⟨[139],[]⟩] [(89,151),(90,152),(91,153),(105,154),(106,155),(107,156),(123,158),(126,159),(141,160),(142,161),(158,162),(174,163),(347,177),(363,178),(381,164),(397,182),(414,179),(430,180)])) (.leaf [⟨[86],[]⟩,⟨[154],[]⟩,⟨[120],[]⟩,⟨[125],[]⟩] [(89,166),(90,167),(91,168),(105,169),(106,170),(107,171),(123,129),(126,117),(139,157),(141,174),(142,106),(158,175),(174,176),(347,177),(363,178),(381,51),(397,52),(414,179),(430,180)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt26 : planOK domain (clauses b0) (limit marks) t26 [125] [] = true := by decide
private def t0 : Plan := .split 125 t1 t26
private theorem okt0 : planOK domain (clauses b0) (limit marks) t0 [] [] = true := Bool.and_eq_true_iff.mpr ⟨okt1,okt26⟩
def data : Deck := ⟨domain,b0,[(87,0),(88,1),(93,2),(94,3),(103,4),(104,5),(109,6),(110,7),(121,8),(122,9),(137,10),(138,11),(155,12),(157,13),(171,14),(173,15),(189,16),(190,17),(222,18),(342,19),(343,20),(344,21),(345,22),(346,23),(349,24),(350,25),(359,26),(360,27),(361,28),(362,29),(365,30),(366,31),(376,32),(377,33),(378,34),(379,35),(382,36),(393,37),(394,38),(395,39),(398,40),(410,41),(411,42),(413,43),(427,44),(429,45),(445,46),(446,47),(478,48)],t0⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ok : accepts marks data = true := by
  unfold accepts
  simp only [Bool.and_eq_true]
  exact ⟨⟨okb0,by decide⟩,okt0⟩
end Deck8
end Pentagon64Finite.Weighted
namespace Pentagon64Finite.Weighted
namespace Deck16
private def marks : Fin 5 → Bool := ![false,false,false,false,true]
private def domain : List Nat := [89,90,105,106,107,108,120,123,124,125,139,140,141,154,157,173,188,345,346,363,364,381,397]
private def b3 : Bank := .block 0 [
⟨[86],[rim 0,rim 4,rim 5,rim 6]⟩,
⟨[87],[rim 0,rim 1,rim 7,rim 5]⟩,
⟨[88],[rim 0,rim 1,rim 8,rim 5]⟩,
⟨[91],[rim 3,rim 4,rim 5,rim 11]⟩,
⟨[92],[rim 3,rim 4,rim 5,rim 12]⟩,
⟨[93],[rim 0,rim 4,rim 13,rim 5]⟩,
⟨[103],[rim 0,rim 1,rim 7,rim 6]⟩,
⟨[104],[rim 0,rim 1,rim 8,rim 6]⟩,
⟨[109],[rim 0,rim 4,rim 13,rim 6]⟩,
⟨[121],[rim 0,rim 1,rim 7,rim 9,rim 2,rim 3,rim 4,rim 5]⟩,
⟨[122],[rim 0,rim 1,rim 7,rim 10,rim 2,rim 3,rim 4,rim 5]⟩,
⟨[137],[rim 0,rim 1,rim 8,rim 9,rim 2,rim 3,rim 4,rim 5]⟩,
⟨[138],[rim 0,rim 1,rim 8,rim 10,rim 2,rim 3,rim 4,rim 5]⟩,
⟨[155],[rim 0,rim 1,rim 2,rim 9,rim 11,rim 3,rim 4,rim 5]⟩,
⟨[156],[rim 0,rim 1,rim 2,rim 9,rim 12,rim 3,rim 4,rim 5]⟩,
⟨[171],[rim 0,rim 1,rim 2,rim 10,rim 11,rim 3,rim 4,rim 5]⟩,
⟨[172],[rim 0,rim 1,rim 2,rim 10,rim 12,rim 3,rim 4,rim 5]⟩,
⟨[189],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 13,rim 4,rim 5]⟩,
⟨[205],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 13,rim 4,rim 5]⟩,
⟨[342],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 5,tipNode 5 6,rim 6]⟩,
⟨[343],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,tipNode 5 7,rim 5]⟩,
⟨[344],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,tipNode 5 8,rim 5]⟩,
⟨[347],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 5 11,rim 5,rim 4]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb3 : bankOK marks b3 = true := by decide
private def b4 : Bank := .block 23 [
⟨[348],[rim 0,rim 1,rim 2,rim 3,rim 12,tipNode 5 12,rim 5,rim 4]⟩,
⟨[349],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 5 13,rim 5]⟩,
⟨[359],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,tipNode 6 7,rim 6]⟩,
⟨[360],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,tipNode 6 8,rim 6]⟩,
⟨[361],[rim 0,rim 5,rim 4,rim 3,rim 2,rim 9,tipNode 6 9,rim 6]⟩,
⟨[362],[rim 0,rim 5,rim 4,rim 3,rim 2,rim 10,tipNode 6 10,rim 6]⟩,
⟨[365],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,tipNode 6 13,rim 6]⟩,
⟨[376],[rim 1,rim 7,tipNode 7 8,rim 8]⟩,
⟨[377],[rim 0,rim 1,rim 7,tipNode 7 9,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[378],[rim 0,rim 1,rim 7,tipNode 7 10,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[379],[rim 0,rim 1,rim 7,tipNode 7 11,rim 11,rim 3,rim 4,rim 5]⟩,
⟨[380],[rim 0,rim 1,rim 7,tipNode 7 12,rim 12,rim 3,rim 4,rim 5]⟩,
⟨[393],[rim 0,rim 1,rim 8,tipNode 8 9,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[394],[rim 0,rim 1,rim 8,tipNode 8 10,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[395],[rim 0,rim 1,rim 8,tipNode 8 11,rim 11,rim 3,rim 4,rim 5]⟩,
⟨[396],[rim 0,rim 1,rim 8,tipNode 8 12,rim 12,rim 3,rim 4,rim 5]⟩,
⟨[410],[rim 2,rim 9,tipNode 9 10,rim 10]⟩,
⟨[411],[rim 0,rim 1,rim 2,rim 9,tipNode 9 11,rim 11,rim 3,rim 4]⟩,
⟨[412],[rim 0,rim 1,rim 2,rim 9,tipNode 9 12,rim 12,rim 3,rim 4]⟩,
⟨[413],[rim 0,rim 1,rim 2,rim 9,tipNode 9 13,rim 13,rim 4,rim 5]⟩,
⟨[427],[rim 0,rim 1,rim 2,rim 10,tipNode 10 11,rim 11,rim 3,rim 4]⟩,
⟨[428],[rim 0,rim 1,rim 2,rim 10,tipNode 10 12,rim 12,rim 3,rim 4]⟩,
⟨[429],[rim 0,rim 1,rim 2,rim 10,tipNode 10 13,rim 13,rim 4,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb4 : bankOK marks b4 = true := by decide
private def b2 : Bank := .fork 23 b3 b4
private theorem okb2 : bankOK marks b2 = true := Bool.and_eq_true_iff.mpr ⟨okb3,okb4⟩
private def b6 : Bank := .block 46 [
⟨[444],[rim 3,rim 11,tipNode 11 12,rim 12]⟩,
⟨[445],[rim 0,rim 1,rim 2,rim 3,rim 11,tipNode 11 13,rim 13,rim 4]⟩,
⟨[461],[rim 0,rim 1,rim 2,rim 3,rim 12,tipNode 12 13,rim 13,rim 4]⟩,
⟨[154,345],[rim 0,rim 1,rim 2,rim 10,rim 9,tipNode 5 9,rim 5,rim 4]⟩,
⟨[188,363],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 11,tipNode 6 11,rim 6]⟩,
⟨[141,345],[rim 1,rim 2,rim 9,tipNode 5 9,rim 5,rim 4,rim 13,rim 8]⟩,
⟨[141,346],[rim 1,rim 2,rim 10,tipNode 5 10,rim 5,rim 4,rim 13,rim 8]⟩,
⟨[188,364],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 12,tipNode 6 12,rim 6]⟩,
⟨[120,381],[rim 0,rim 1,rim 8,rim 7,tipNode 7 13,rim 13,rim 4,rim 5]⟩,
⟨[120,397],[rim 0,rim 1,rim 7,rim 8,tipNode 8 13,rim 13,rim 4,rim 5]⟩,
⟨[125,141],[rim 1,rim 7,rim 13,rim 8]⟩,
⟨[125,345],[rim 1,rim 2,rim 9,tipNode 5 9,rim 5,rim 4,rim 13,rim 7]⟩,
⟨[125,346],[rim 1,rim 2,rim 10,tipNode 5 10,rim 5,rim 4,rim 13,rim 7]⟩,
⟨[108,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[108,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 12,rim 6]⟩,
⟨[108,345],[rim 0,rim 5,tipNode 5 9,rim 9,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[108,346],[rim 0,rim 5,tipNode 5 10,rim 10,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[120,139],[rim 0,rim 1,rim 7,rim 8,rim 11,rim 3,rim 4,rim 5]⟩,
⟨[139,141],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 8,rim 13,rim 4]⟩,
⟨[139,188],[rim 0,rim 1,rim 8,rim 11,rim 12,rim 3,rim 4,rim 5]⟩,
⟨[139,364],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 12,tipNode 6 12,rim 6]⟩,
⟨[139,381],[rim 1,rim 7,tipNode 7 13,rim 13,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[154,346],[rim 0,rim 1,rim 2,rim 9,rim 10,tipNode 5 10,rim 5,rim 4]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb6 : bankOK marks b6 = true := by decide
private def b7 : Bank := .block 69 [
⟨[139,363,397],[rim 0,rim 4,rim 13,tipNode 8 13,rim 8,rim 11,tipNode 6 11,rim 6]⟩,
⟨[108,124],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 12,rim 6]⟩,
⟨[120,124],[rim 0,rim 1,rim 8,rim 7,rim 12,rim 3,rim 4,rim 5]⟩,
⟨[124,125],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 7,rim 13,rim 4]⟩,
⟨[124,188],[rim 0,rim 1,rim 7,rim 12,rim 11,rim 3,rim 4,rim 5]⟩,
⟨[124,363],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[124,397],[rim 1,rim 7,rim 12,rim 3,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[124,141,381],[rim 1,rim 2,rim 3,rim 12,rim 7,tipNode 7 13,rim 13,rim 8]⟩,
⟨[107,108],[rim 3,rim 11,rim 6,rim 12]⟩,
⟨[107,125],[rim 0,rim 1,rim 7,rim 13,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[107,139],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 11,rim 6]⟩,
⟨[107,141],[rim 0,rim 1,rim 8,rim 13,rim 4,rim 3,rim 11,rim 6]⟩,
⟨[107,345],[rim 0,rim 5,tipNode 5 9,rim 9,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[107,346],[rim 0,rim 5,tipNode 5 10,rim 10,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[107,124,364],[rim 1,rim 2,rim 3,rim 11,rim 6,tipNode 6 12,rim 12,rim 7]⟩,
⟨[108,140],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 8,rim 12,rim 6]⟩,
⟨[120,140],[rim 0,rim 1,rim 7,rim 8,rim 12,rim 3,rim 4,rim 5]⟩,
⟨[124,140],[rim 1,rim 7,rim 12,rim 8]⟩,
⟨[139,140],[rim 3,rim 11,rim 8,rim 12]⟩,
⟨[140,141],[rim 0,rim 1,rim 2,rim 3,rim 12,rim 8,rim 13,rim 4]⟩,
⟨[140,188],[rim 0,rim 1,rim 8,rim 12,rim 11,rim 3,rim 4,rim 5]⟩,
⟨[140,363],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[140,381],[rim 1,rim 7,tipNode 7 13,rim 13,rim 4,rim 3,rim 12,rim 8]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb7 : bankOK marks b7 = true := by decide
private def b5 : Bank := .fork 69 b6 b7
private theorem okb5 : bankOK marks b5 = true := Bool.and_eq_true_iff.mpr ⟨okb6,okb7⟩
private def b1 : Bank := .fork 46 b2 b5
private theorem okb1 : bankOK marks b1 = true := Bool.and_eq_true_iff.mpr ⟨okb2,okb5⟩
private def b10 : Bank := .block 92 [
⟨[140,364,397],[rim 0,rim 4,rim 13,tipNode 8 13,rim 8,rim 12,tipNode 6 12,rim 6]⟩,
⟨[107,123],[rim 0,rim 4,rim 3,rim 2,rim 1,rim 7,rim 11,rim 6]⟩,
⟨[120,123],[rim 0,rim 1,rim 8,rim 7,rim 11,rim 3,rim 4,rim 5]⟩,
⟨[123,124],[rim 3,rim 11,rim 7,rim 12]⟩,
⟨[123,125],[rim 0,rim 1,rim 2,rim 3,rim 11,rim 7,rim 13,rim 4]⟩,
⟨[123,139],[rim 1,rim 7,rim 11,rim 8]⟩,
⟨[123,188],[rim 0,rim 1,rim 7,rim 11,rim 12,rim 3,rim 4,rim 5]⟩,
⟨[123,364],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 12,tipNode 6 12,rim 6]⟩,
⟨[123,397],[rim 1,rim 7,rim 11,rim 3,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[123,363,381],[rim 0,rim 4,rim 13,tipNode 7 13,rim 7,rim 11,tipNode 6 11,rim 6]⟩,
⟨[107,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[108,173],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[123,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[124,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[125,173],[rim 0,rim 1,rim 7,rim 13,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[139,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[140,173],[rim 1,rim 2,rim 10,rim 13,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[141,173],[rim 0,rim 1,rim 8,rim 13,rim 10,rim 2,rim 3,rim 4]⟩,
⟨[154,173],[rim 0,rim 1,rim 2,rim 9,rim 10,rim 13,rim 4,rim 5]⟩,
⟨[173,345],[rim 0,rim 4,rim 13,rim 10,rim 2,rim 9,tipNode 5 9,rim 5]⟩,
⟨[173,346,397],[rim 0,rim 1,rim 8,tipNode 8 13,rim 13,rim 10,tipNode 5 10,rim 5]⟩,
⟨[107,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[108,157],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 3,rim 12,rim 6]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb10 : bankOK marks b10 = true := by decide
private def b11 : Bank := .block 115 [
⟨[123,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 11,rim 7]⟩,
⟨[124,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 12,rim 7]⟩,
⟨[125,157],[rim 0,rim 1,rim 7,rim 13,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[139,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 11,rim 8]⟩,
⟨[140,157],[rim 1,rim 2,rim 9,rim 13,rim 4,rim 3,rim 12,rim 8]⟩,
⟨[141,157],[rim 0,rim 1,rim 8,rim 13,rim 9,rim 2,rim 3,rim 4]⟩,
⟨[154,157],[rim 0,rim 1,rim 2,rim 10,rim 9,rim 13,rim 4,rim 5]⟩,
⟨[157,173],[rim 2,rim 9,rim 13,rim 10]⟩,
⟨[157,346],[rim 0,rim 4,rim 13,rim 9,rim 2,rim 10,tipNode 5 10,rim 5]⟩,
⟨[157,345,397],[rim 0,rim 1,rim 8,tipNode 8 13,rim 13,rim 9,tipNode 5 9,rim 5]⟩,
⟨[106,107],[rim 0,rim 1,rim 2,rim 10,rim 6,rim 11,rim 3,rim 4]⟩,
⟨[106,108],[rim 0,rim 1,rim 2,rim 10,rim 6,rim 12,rim 3,rim 4]⟩,
⟨[106,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[106,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[106,125],[rim 0,rim 4,rim 13,rim 7,rim 1,rim 2,rim 10,rim 6]⟩,
⟨[106,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[106,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 10,rim 6]⟩,
⟨[106,141],[rim 0,rim 4,rim 13,rim 8,rim 1,rim 2,rim 10,rim 6]⟩,
⟨[106,154],[rim 0,rim 5,rim 4,rim 3,rim 2,rim 9,rim 10,rim 6]⟩,
⟨[106,157],[rim 0,rim 5,rim 4,rim 13,rim 9,rim 2,rim 10,rim 6]⟩,
⟨[106,173],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 10,rim 6]⟩,
⟨[106,345],[rim 0,rim 4,rim 5,tipNode 5 9,rim 9,rim 2,rim 10,rim 6]⟩,
⟨[106,346,364],[rim 3,rim 4,rim 5,tipNode 5 10,rim 10,rim 6,tipNode 6 12,rim 12]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb11 : bankOK marks b11 = true := by decide
private def b9 : Bank := .fork 115 b10 b11
private theorem okb9 : bankOK marks b9 = true := Bool.and_eq_true_iff.mpr ⟨okb10,okb11⟩
private def b13 : Bank := .block 138 [
⟨[105,106],[rim 2,rim 9,rim 6,rim 10]⟩,
⟨[105,107],[rim 0,rim 1,rim 2,rim 9,rim 6,rim 11,rim 3,rim 4]⟩,
⟨[105,108],[rim 0,rim 1,rim 2,rim 9,rim 6,rim 12,rim 3,rim 4]⟩,
⟨[105,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[105,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[105,125],[rim 0,rim 4,rim 13,rim 7,rim 1,rim 2,rim 9,rim 6]⟩,
⟨[105,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[105,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 9,rim 6]⟩,
⟨[105,141],[rim 0,rim 4,rim 13,rim 8,rim 1,rim 2,rim 9,rim 6]⟩,
⟨[105,154],[rim 0,rim 5,rim 4,rim 3,rim 2,rim 10,rim 9,rim 6]⟩,
⟨[105,157],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 9,rim 6]⟩,
⟨[105,173],[rim 0,rim 5,rim 4,rim 13,rim 10,rim 2,rim 9,rim 6]⟩,
⟨[105,346],[rim 0,rim 4,rim 5,tipNode 5 10,rim 10,rim 2,rim 9,rim 6]⟩,
⟨[105,345,364],[rim 3,rim 4,rim 5,tipNode 5 9,rim 9,rim 6,tipNode 6 12,rim 12]⟩,
⟨[90,106],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 5,rim 10,rim 6]⟩,
⟨[90,107],[rim 0,rim 4,rim 5,rim 10,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[90,108],[rim 0,rim 4,rim 5,rim 10,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[90,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[90,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[90,125],[rim 0,rim 4,rim 13,rim 7,rim 1,rim 2,rim 10,rim 5]⟩,
⟨[90,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[90,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 10,rim 5]⟩,
⟨[90,141],[rim 0,rim 4,rim 13,rim 8,rim 1,rim 2,rim 10,rim 5]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb13 : bankOK marks b13 = true := by decide
private def b14 : Bank := .block 161 [
⟨[90,173],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 10,rim 5]⟩,
⟨[90,363],[rim 0,rim 5,rim 10,rim 2,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[90,364],[rim 0,rim 5,rim 10,rim 2,rim 3,rim 12,tipNode 6 12,rim 6]⟩,
⟨[90,381],[rim 1,rim 2,rim 10,rim 5,rim 4,rim 13,tipNode 7 13,rim 7]⟩,
⟨[90,397],[rim 1,rim 2,rim 10,rim 5,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[90,157,345],[rim 2,rim 3,rim 4,rim 13,rim 9,tipNode 5 9,rim 5,rim 10]⟩,
⟨[90,105,345],[rim 0,rim 1,rim 2,rim 10,rim 5,tipNode 5 9,rim 9,rim 6]⟩,
⟨[89,90],[rim 2,rim 9,rim 5,rim 10]⟩,
⟨[89,105],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 5,rim 9,rim 6]⟩,
⟨[89,107],[rim 0,rim 4,rim 5,rim 9,rim 2,rim 3,rim 11,rim 6]⟩,
⟨[89,108],[rim 0,rim 4,rim 5,rim 9,rim 2,rim 3,rim 12,rim 6]⟩,
⟨[89,123],[rim 0,rim 1,rim 7,rim 11,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[89,124],[rim 0,rim 1,rim 7,rim 12,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[89,125],[rim 0,rim 4,rim 13,rim 7,rim 1,rim 2,rim 9,rim 5]⟩,
⟨[89,139],[rim 0,rim 1,rim 8,rim 11,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[89,140],[rim 0,rim 1,rim 8,rim 12,rim 3,rim 2,rim 9,rim 5]⟩,
⟨[89,141],[rim 0,rim 4,rim 13,rim 8,rim 1,rim 2,rim 9,rim 5]⟩,
⟨[89,157],[rim 0,rim 1,rim 2,rim 3,rim 4,rim 13,rim 9,rim 5]⟩,
⟨[89,363],[rim 0,rim 5,rim 9,rim 2,rim 3,rim 11,tipNode 6 11,rim 6]⟩,
⟨[89,364],[rim 0,rim 5,rim 9,rim 2,rim 3,rim 12,tipNode 6 12,rim 6]⟩,
⟨[89,381],[rim 1,rim 2,rim 9,rim 5,rim 4,rim 13,tipNode 7 13,rim 7]⟩,
⟨[89,397],[rim 1,rim 2,rim 9,rim 5,rim 4,rim 13,tipNode 8 13,rim 8]⟩,
⟨[89,173,346],[rim 2,rim 3,rim 4,rim 13,rim 10,tipNode 5 10,rim 5,rim 9]⟩,
⟨[89,106,346],[rim 0,rim 1,rim 2,rim 9,rim 5,tipNode 5 10,rim 10,rim 6]⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okb14 : bankOK marks b14 = true := by decide
private def b12 : Bank := .fork 161 b13 b14
private theorem okb12 : bankOK marks b12 = true := Bool.and_eq_true_iff.mpr ⟨okb13,okb14⟩
private def b8 : Bank := .fork 138 b9 b12
private theorem okb8 : bankOK marks b8 = true := Bool.and_eq_true_iff.mpr ⟨okb9,okb12⟩
private def b0 : Bank := .fork 92 b1 b8
private theorem okb0 : bankOK marks b0 = true := Bool.and_eq_true_iff.mpr ⟨okb1,okb8⟩
private def t13 : Plan := (.split 120 (.split 141 (.leaf [⟨[154,345],[49]⟩,⟨[188,363],[50]⟩,⟨[381],[]⟩,⟨[397],[]⟩,⟨[346],[]⟩,⟨[364],[]⟩] []) (.split 188 (.leaf [⟨[154],[]⟩,⟨[363],[]⟩,⟨[364],[]⟩,⟨[381],[]⟩,⟨[397],[]⟩,⟨[141],[]⟩] [(345,51),(346,52)]) (.leaf [⟨[154],[]⟩,⟨[381],[]⟩,⟨[397],[]⟩,⟨[141],[]⟩,⟨[188],[]⟩] [(345,51),(346,52),(363,50),(364,53)]))) (.split 141 (.leaf [⟨[154,345],[49]⟩,⟨[188,363],[50]⟩,⟨[346],[]⟩,⟨[364],[]⟩,⟨[120],[]⟩] [(381,54),(397,55)]) (.split 188 (.leaf [⟨[154],[]⟩,⟨[363],[]⟩,⟨[364],[]⟩,⟨[120],[]⟩,⟨[141],[]⟩] [(345,51),(346,52),(381,54),(397,55)]) (.leaf [⟨[154],[]⟩,⟨[120],[]⟩,⟨[141],[]⟩,⟨[188],[]⟩] [(345,51),(346,52),(363,50),(364,53),(381,54),(397,55)]))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt13 : planOK domain (clauses b0) (limit marks) t13 [] [125,108,139,124,107,140,123,173,157,106,105,90,89] = true := by decide
private def t14 : Plan := (.split 120 (.split 188 (.leaf [⟨[154],[]⟩,⟨[363],[]⟩,⟨[364],[]⟩,⟨[381],[]⟩,⟨[397],[]⟩,⟨[125],[]⟩] [(141,56),(345,57),(346,58)]) (.leaf [⟨[154],[]⟩,⟨[381],[]⟩,⟨[397],[]⟩,⟨[125],[]⟩,⟨[188],[]⟩] [(141,56),(345,57),(346,58),(363,50),(364,53)])) (.split 188 (.leaf [⟨[154],[]⟩,⟨[363],[]⟩,⟨[364],[]⟩,⟨[120],[]⟩,⟨[125],[]⟩] [(141,56),(345,57),(346,58),(381,54),(397,55)]) (.leaf [⟨[154],[]⟩,⟨[120],[]⟩,⟨[125],[]⟩,⟨[188],[]⟩] [(141,56),(345,57),(346,58),(363,50),(364,53),(381,54),(397,55)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt14 : planOK domain (clauses b0) (limit marks) t14 [125] [108,139,124,107,140,123,173,157,106,105,90,89] = true := by decide
private def t12 : Plan := .split 125 t13 t14
private theorem okt12 : planOK domain (clauses b0) (limit marks) t12 [] [108,139,124,107,140,123,173,157,106,105,90,89] = true := Bool.and_eq_true_iff.mpr ⟨okt13,okt14⟩
private def t15 : Plan := (.split 120 (.split 188 (.leaf [⟨[154],[]⟩,⟨[363],[]⟩,⟨[364],[]⟩,⟨[381],[]⟩,⟨[397],[]⟩,⟨[108],[]⟩] [(125,59),(141,60),(345,61),(346,62)]) (.leaf [⟨[154],[]⟩,⟨[381],[]⟩,⟨[397],[]⟩,⟨[108],[]⟩,⟨[188],[]⟩] [(125,59),(141,60),(345,61),(346,62),(363,50),(364,53)])) (.split 188 (.leaf [⟨[154],[]⟩,⟨[363],[]⟩,⟨[364],[]⟩,⟨[108],[]⟩,⟨[120],[]⟩] [(125,59),(141,60),(345,61),(346,62),(381,54),(397,55)]) (.leaf [⟨[154],[]⟩,⟨[108],[]⟩,⟨[120],[]⟩,⟨[188],[]⟩] [(125,59),(141,60),(345,61),(346,62),(363,50),(364,53),(381,54),(397,55)])))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt15 : planOK domain (clauses b0) (limit marks) t15 [108] [139,124,107,140,123,173,157,106,105,90,89] = true := by decide
private def t11 : Plan := .split 108 t12 t15
private theorem okt11 : planOK domain (clauses b0) (limit marks) t11 [] [139,124,107,140,123,173,157,106,105,90,89] = true := Bool.and_eq_true_iff.mpr ⟨okt12,okt15⟩
private def t16 : Plan := (.leaf [⟨[154,346],[68]⟩,⟨[108,125,345],[59,61,57]⟩,⟨[397,363],[69]⟩,⟨[139],[]⟩] [(120,63),(141,64),(188,65),(364,66),(381,67)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt16 : planOK domain (clauses b0) (limit marks) t16 [139] [124,107,140,123,173,157,106,105,90,89] = true := by decide
private def t10 : Plan := .split 139 t11 t16
private theorem okt10 : planOK domain (clauses b0) (limit marks) t10 [] [124,107,140,123,173,157,106,105,90,89] = true := Bool.and_eq_true_iff.mpr ⟨okt11,okt16⟩
private def t17 : Plan := (.leaf [⟨[154,345],[49]⟩,⟨[139,141,381],[64,67,76]⟩,⟨[364],[]⟩,⟨[346],[]⟩,⟨[124],[]⟩] [(108,70),(120,71),(125,72),(188,73),(363,74),(397,75)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt17 : planOK domain (clauses b0) (limit marks) t17 [124] [107,140,123,173,157,106,105,90,89] = true := by decide
private def t9 : Plan := .split 124 t10 t17
private theorem okt9 : planOK domain (clauses b0) (limit marks) t9 [] [107,140,123,173,157,106,105,90,89] = true := Bool.and_eq_true_iff.mpr ⟨okt10,okt17⟩
private def t18 : Plan := (.split 124 (.split 120 (.split 188 (.leaf [⟨[154],[]⟩,⟨[363],[]⟩,⟨[364],[]⟩,⟨[381],[]⟩,⟨[397],[]⟩,⟨[107],[]⟩] [(108,77),(125,78),(139,79),(141,80),(345,81),(346,82)]) (.leaf [⟨[154],[]⟩,⟨[381],[]⟩,⟨[397],[]⟩,⟨[107],[]⟩,⟨[188],[]⟩] [(108,77),(125,78),(139,65),(141,80),(345,81),(346,82),(363,50),(364,53)])) (.split 188 (.leaf [⟨[154],[]⟩,⟨[363],[]⟩,⟨[364],[]⟩,⟨[107],[]⟩,⟨[120],[]⟩] [(108,77),(125,78),(139,63),(141,80),(345,81),(346,82),(381,54),(397,55)]) (.leaf [⟨[154],[]⟩,⟨[107],[]⟩,⟨[120],[]⟩,⟨[188],[]⟩] [(108,77),(125,78),(139,63),(141,80),(345,81),(346,82),(363,50),(364,53),(381,54),(397,55)]))) (.leaf [⟨[154],[]⟩,⟨[381],[]⟩,⟨[107],[]⟩,⟨[124],[]⟩] [(108,70),(120,71),(125,72),(139,79),(141,80),(188,73),(345,81),(346,82),(363,74),(364,83),(397,75)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt18 : planOK domain (clauses b0) (limit marks) t18 [107] [140,123,173,157,106,105,90,89] = true := by decide
private def t8 : Plan := .split 107 t9 t18
private theorem okt8 : planOK domain (clauses b0) (limit marks) t8 [] [140,123,173,157,106,105,90,89] = true := Bool.and_eq_true_iff.mpr ⟨okt9,okt18⟩
private def t19 : Plan := (.leaf [⟨[154,346],[68]⟩,⟨[107,125,345],[78,81,57]⟩,⟨[397,364],[92]⟩,⟨[140],[]⟩] [(108,84),(120,85),(124,86),(139,87),(141,88),(188,89),(363,90),(381,91)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt19 : planOK domain (clauses b0) (limit marks) t19 [140] [123,173,157,106,105,90,89] = true := by decide
private def t7 : Plan := .split 140 t8 t19
private theorem okt7 : planOK domain (clauses b0) (limit marks) t7 [] [123,173,157,106,105,90,89] = true := Bool.and_eq_true_iff.mpr ⟨okt8,okt19⟩
private def t20 : Plan := (.leaf [⟨[154,345],[49]⟩,⟨[140,108,141],[84,88,60]⟩,⟨[363,381],[101]⟩,⟨[346],[]⟩,⟨[123],[]⟩] [(107,93),(120,94),(124,95),(125,96),(139,97),(188,98),(364,99),(397,100)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt20 : planOK domain (clauses b0) (limit marks) t20 [123] [173,157,106,105,90,89] = true := by decide
private def t6 : Plan := .split 123 t7 t20
private theorem okt6 : planOK domain (clauses b0) (limit marks) t6 [] [173,157,106,105,90,89] = true := Bool.and_eq_true_iff.mpr ⟨okt7,okt20⟩
private def t21 : Plan := (.leaf [⟨[120,381],[54]⟩,⟨[188,363],[50]⟩,⟨[346,397],[112]⟩,⟨[364],[]⟩,⟨[173],[]⟩] [(107,102),(108,103),(123,104),(124,105),(125,106),(139,107),(140,108),(141,109),(154,110),(345,111)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt21 : planOK domain (clauses b0) (limit marks) t21 [173] [157,106,105,90,89] = true := by decide
private def t5 : Plan := .split 173 t6 t21
private theorem okt5 : planOK domain (clauses b0) (limit marks) t5 [] [157,106,105,90,89] = true := Bool.and_eq_true_iff.mpr ⟨okt6,okt21⟩
private def t22 : Plan := (.leaf [⟨[120,381],[54]⟩,⟨[188,363],[50]⟩,⟨[345,397],[124]⟩,⟨[364],[]⟩,⟨[157],[]⟩] [(107,113),(108,114),(123,115),(124,116),(125,117),(139,118),(140,119),(141,120),(154,121),(173,122),(346,123)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt22 : planOK domain (clauses b0) (limit marks) t22 [157] [106,105,90,89] = true := by decide
private def t4 : Plan := .split 157 t5 t22
private theorem okt4 : planOK domain (clauses b0) (limit marks) t4 [] [106,105,90,89] = true := Bool.and_eq_true_iff.mpr ⟨okt5,okt22⟩
private def t23 : Plan := (.leaf [⟨[120,381],[54]⟩,⟨[188,363],[50]⟩,⟨[346,364],[137]⟩,⟨[397],[]⟩,⟨[106],[]⟩] [(107,125),(108,126),(123,127),(124,128),(125,129),(139,130),(140,131),(141,132),(154,133),(157,134),(173,135),(345,136)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt23 : planOK domain (clauses b0) (limit marks) t23 [106] [105,90,89] = true := by decide
private def t3 : Plan := .split 106 t4 t23
private theorem okt3 : planOK domain (clauses b0) (limit marks) t3 [] [105,90,89] = true := Bool.and_eq_true_iff.mpr ⟨okt4,okt23⟩
private def t24 : Plan := (.leaf [⟨[120,381],[54]⟩,⟨[188,363],[50]⟩,⟨[345,364],[151]⟩,⟨[397],[]⟩,⟨[105],[]⟩] [(106,138),(107,139),(108,140),(123,141),(124,142),(125,143),(139,144),(140,145),(141,146),(154,147),(157,148),(173,149),(346,150)])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt24 : planOK domain (clauses b0) (limit marks) t24 [105] [90,89] = true := by decide
private def t2 : Plan := .split 105 t3 t24
private theorem okt2 : planOK domain (clauses b0) (limit marks) t2 [] [90,89] = true := Bool.and_eq_true_iff.mpr ⟨okt3,okt24⟩
private def t25 : Plan := (.split 105 (.split 154 (.split 157 (.leaf [⟨[188],[]⟩,⟨[120],[]⟩,⟨[345],[]⟩,⟨[346],[]⟩,⟨[90],[]⟩] [(106,152),(107,153),(108,154),(123,155),(124,156),(125,157),(139,158),(140,159),(141,160),(173,161),(363,162),(364,163),(381,164),(397,165)]) (.leaf [⟨[188],[]⟩,⟨[120],[]⟩,⟨[90],[]⟩,⟨[157],[]⟩] [(106,134),(107,113),(108,114),(123,115),(124,116),(125,117),(139,118),(140,119),(141,120),(173,122),(345,166),(346,123),(363,162),(364,163),(381,164),(397,165)])) (.leaf [⟨[188],[]⟩,⟨[120],[]⟩,⟨[90],[]⟩,⟨[154],[]⟩] [(106,133),(107,153),(108,154),(123,155),(124,156),(125,157),(139,158),(140,159),(141,160),(157,121),(173,110),(345,49),(346,68),(363,162),(364,163),(381,164),(397,165)])) (.leaf [⟨[188],[]⟩,⟨[120],[]⟩,⟨[90],[]⟩,⟨[105],[]⟩] [(106,138),(107,139),(108,140),(123,141),(124,142),(125,143),(139,144),(140,145),(141,146),(154,147),(157,148),(173,149),(345,167),(346,150),(363,162),(364,163),(381,164),(397,165)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt25 : planOK domain (clauses b0) (limit marks) t25 [90] [89] = true := by decide
private def t1 : Plan := .split 90 t2 t25
private theorem okt1 : planOK domain (clauses b0) (limit marks) t1 [] [89] = true := Bool.and_eq_true_iff.mpr ⟨okt2,okt25⟩
private def t26 : Plan := (.split 106 (.split 154 (.split 173 (.leaf [⟨[188],[]⟩,⟨[120],[]⟩,⟨[345],[]⟩,⟨[346],[]⟩,⟨[89],[]⟩] [(90,168),(105,169),(107,170),(108,171),(123,172),(124,173),(125,174),(139,175),(140,176),(141,177),(157,178),(363,179),(364,180),(381,181),(397,182)]) (.leaf [⟨[188],[]⟩,⟨[120],[]⟩,⟨[89],[]⟩,⟨[173],[]⟩] [(90,161),(105,149),(107,102),(108,103),(123,104),(124,105),(125,106),(139,107),(140,108),(141,109),(157,122),(345,111),(346,183),(363,179),(364,180),(381,181),(397,182)])) (.leaf [⟨[188],[]⟩,⟨[120],[]⟩,⟨[89],[]⟩,⟨[154],[]⟩] [(90,168),(105,147),(107,170),(108,171),(123,172),(124,173),(125,174),(139,175),(140,176),(141,177),(157,121),(173,110),(345,49),(346,68),(363,179),(364,180),(381,181),(397,182)])) (.leaf [⟨[188],[]⟩,⟨[120],[]⟩,⟨[89],[]⟩,⟨[106],[]⟩] [(90,152),(105,138),(107,125),(108,126),(123,127),(124,128),(125,129),(139,130),(140,131),(141,132),(154,133),(157,134),(173,135),(345,136),(346,184),(363,179),(364,180),(381,181),(397,182)]))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem okt26 : planOK domain (clauses b0) (limit marks) t26 [89] [] = true := by decide
private def t0 : Plan := .split 89 t1 t26
private theorem okt0 : planOK domain (clauses b0) (limit marks) t0 [] [] = true := Bool.and_eq_true_iff.mpr ⟨okt1,okt26⟩
def data : Deck := ⟨domain,b0,[(86,0),(87,1),(88,2),(91,3),(92,4),(93,5),(103,6),(104,7),(109,8),(121,9),(122,10),(137,11),(138,12),(155,13),(156,14),(171,15),(172,16),(189,17),(205,18),(342,19),(343,20),(344,21),(347,22),(348,23),(349,24),(359,25),(360,26),(361,27),(362,28),(365,29),(376,30),(377,31),(378,32),(379,33),(380,34),(393,35),(394,36),(395,37),(396,38),(410,39),(411,40),(412,41),(413,42),(427,43),(428,44),(429,45),(444,46),(445,47),(461,48)],t0⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ok : accepts marks data = true := by
  unfold accepts
  simp only [Bool.and_eq_true]
  exact ⟨⟨okb0,by decide⟩,okt0⟩
end Deck16
end Pentagon64Finite.Weighted
namespace Pentagon64Finite.Weighted
theorem smallDeck (m : Fin 5 → Bool) (hm : pentMarkCount m ≤ 1) :
    ∃ d : Deck, accepts m d = true := by
  obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e : Bool, m = ![a,b,c,d,e] :=
    ⟨m 0,m 1,m 2,m 3,m 4,by funext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · exact ⟨Deck0.data,Deck0.ok⟩
  · exact ⟨Deck16.data,Deck16.ok⟩
  · exact ⟨Deck8.data,Deck8.ok⟩
  · exact (absurd hm (by decide))
  · exact ⟨Deck4.data,Deck4.ok⟩
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact ⟨Deck2.data,Deck2.ok⟩
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact ⟨Deck1.data,Deck1.ok⟩
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
  · exact (absurd hm (by decide))
end Pentagon64Finite.Weighted
namespace Pentagon64Finite.Weighted
open SimpleGraph Finset

/-- Joint upper bound for direct port edges and distinct two-edge paths through
external vertices of a pentagon with at most one marked edge. -/
theorem joint_bound {V : Type*} {G : SimpleGraph V} (m : Fin 5 → Bool)
    (hm : pentMarkCount m ≤ 1) (f : Fin 15 → V)
    (inj : Set.InjOn f {i | pentActive m i = true})
    (base : ∀ i j, pentBase m i j = true → G.Adj (f i) (f j))
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    (E D : Finset Pair) (eSub : E ⊆ pentPairs m) (dSub : D ⊆ pentPairs m)
    (direct : ∀ p ∈ E, G.Adj (f p.1) (f p.2)) (tip : Pair → V)
    (separate : Set.InjOn tip (D : Set Pair))
    (outside : ∀ p ∈ D, ∀ i, pentActive m i = true → f i ≠ tip p)
    (double : ∀ p ∈ D, G.Adj (tip p) (f p.1) ∧ G.Adj (tip p) (f p.2)) :
    2*E.card+D.card ≤ if pentMarkCount m = 0 then 12 else 8 := by
  obtain ⟨d,ok⟩ := smallDeck m hm
  exact weighted_sound m d ok f inj base no4 no8 E D eSub dSub direct tip separate outside double

end Pentagon64Finite.Weighted

namespace Pentagon64Finite
open Finset SimpleGraph

/-- Transfer a bound on the direct and two-edge connections to the order of a
quartic graph. No upper bound on the ambient graph order is required. -/
theorem sharp_orders_of_weighted_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : (cycleGraph 5).Copy G) (S : Finset (Fin 5))
    (reg : ∀ v, G.degree v = 4) (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    (spec : ∀ i, i ∈ S ↔ ∃ z, G.Adj (c i) z ∧ G.Adj (c (i+1)) z)
    (weighted : ∀ (m : Fin 5 → Bool) (f : Fin 15 → V),
      pentMarkCount m ≤ 1 →
      (∀ i j, pentActive m i = true → pentActive m j = true → f i = f j → i=j) →
      (∀ i j, pentBase m i j = true → G.Adj (f i) (f j)) →
      ∀ E D : Finset (Fin 15 × Fin 15), ∀ tip : Fin 15 × Fin 15 → V,
        E ⊆ pentPairs m → D ⊆ pentPairs m →
        (∀ e ∈ E, G.Adj (f e.1) (f e.2)) → Set.InjOn tip D →
        (∀ d ∈ D, ∀ i, pentActive m i = true → tip d ≠ f i) →
        (∀ d ∈ D, G.Adj (f d.1) (tip d) ∧ G.Adj (f d.2) (tip d)) →
        2 * E.card + D.card ≤ if pentMarkCount m = 0 then 12 else 8) :
    32 ≤ Fintype.card V ∧ (S.card ≠ 1 → 33 ≤ Fintype.card V) := by
  classical
  let m := pentMarks c
  have marks (i) : m i = true ↔ i ∈ S := by simpa [m,pentMarks] using (spec i).symm
  have hsize : pentMarkCount m = S.card := by
    unfold pentMarkCount
    congr 1
    ext i
    simp [marks]
  have few : pentMarkCount m ≤ 2 := by
    rw [hsize]
    by_contra! many
    obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp many
    apply no8 (octagon_of_three_triangular_edges (fun _ _ _ _ => portSquare no4) c
      ⟨i,j,k,hij,hik,hjk,?_⟩)
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact (spec _).mp hi
    · exact (spec _).mp hj
    · exact (spec _).mp hk
  have sq := fun (a u b v : V) => @portSquare V G no4 a u b v
  obtain ⟨L⟩ := labels_of_pentagon sq c (fun i => reg (c i))
  obtain ⟨f,fc,inj,hbase,img⟩ := realize_pentagon_with_corners c L
  let P := pentPorts c
  let R := pentRim c
  let E := (pentPairs m).filter (fun e => G.Adj (f e.1) (f e.2))
  let Q := univ.filter (fun y => y ∉ R ∧ y ∉ P ∧ 2 ≤ (G.neighborFinset y ∩ P).card)
  have liveInj : Set.InjOn f (pentLivePorts m) :=
    fun _ hx _ hy => inj (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2
  have fInj : ∀ i j, pentActive m i = true → pentActive m j = true → f i = f j → i=j :=
    fun _ _ hx hy => inj hx hy
  have psize : P.card + pentMarkCount m = 10 := by
    have model : ∀ b : Fin 5 → Bool, (pentLivePorts b).card + pentMarkCount b = 10 := by decide
    change (pentPorts c).card + _ = _
    rw [← img, card_image_of_injOn liveInj]
    exact model m
  have rsize : R.card = 5 := by simp [R,pentRim,card_image_of_injective _ (show Function.Injective (⇑c) from c.injective)]
  have sumE : (∑ x ∈ P, (G.neighborFinset x ∩ P).card) = 2 * E.card := by
    simpa only [img, m, P, pentPairs, E] using count_labeled_edges G (pentLivePorts m) f liveInj
  have layers := port_layer_balance G R P reg (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact rim_neighbor_card sq c i) rfl (fun _ => port_capacity no4 no8 c) E.card sumE
  have mass : 5 * P.card ≤ 5 + Fintype.card V + 2 * E.card + Q.card := by
    have balance := layers.2
    rw [rsize] at balance
    change 5 * P.card + _ = 5 + Fintype.card V + 2 * E.card + Q.card at balance
    omega
  by_cases small : pentMarkCount m ≤ 1
  · obtain ⟨D,tip,sub,num,injTip,away,links⟩ := realize_shared_pairs c m f fc img no4
    have cost := weighted m f small fInj hbase E D tip (filter_subset ..) sub
      (fun _ he => (mem_filter.mp he).2) injTip away links
    change D.card = Q.card at num
    rw [num] at cost
    by_cases zero : pentMarkCount m = 0
    · rw [if_pos zero] at cost
      exact ⟨by omega,fun _ => by omega⟩
    · rw [if_neg zero] at cost
      exact ⟨by omega, fun _ => by omega⟩
  · have two : pentMarkCount m = 2 := by omega
    have ex := double_exterior_bound sq c (fun i => reg (c i)) no4 no8 (Or.inr two)
    change Q.card ≤ (if pentMarkCount m = 1 then 6 else 0) at ex
    rw [if_neg (by omega)] at ex
    have lim : E.card ≤ pentLimit m := port_edges_bound m few f fInj hbase no4 no8
    have possible : ∀ b : Fin 5 → Bool, pentMarkCount b = 2 → pentLimit b ≤ 3 ∧
        ((∀ i, b i = true → b (i+1) ≠ true) → pentLimit b ≤ 2) := by decide
    have lims := possible m two
    have cap : ∀ x ∉ R, x ∉ P → (G.neighborFinset x ∩ P).card ≤ 1 := by
      intro x hr hp
      by_contra! h
      have hx : x ∈ Q := mem_filter.mpr ⟨mem_univ _,hr,hp,h⟩
      have positive := card_pos.mpr ⟨x,hx⟩
      omega
    have full : 33 ≤ Fintype.card V := by
      by_cases adj : pentAdjacentMarks m = true
      · have far := adjacent_four_far_vertices sq c reg no4 no8 ⟨two,adj⟩ cap
        have balance := layers.2
        rw [rsize] at balance
        change 5 * P.card + _ = 5 + Fintype.card V + 2*E.card + Q.card at balance
        change 4 ≤ (univ.filter (fun y => y ∉ R ∧ y ∉ P ∧ ∀ t ∈ P, ¬G.Adj y t)).card at far
        have coarse := lim.trans lims.1
        omega
      · have edgeLim : E.card ≤ 2 := by
          simpa [pentLimit, two, adj] using lim
        by_cases he : E.card = 2
        · have inside : (∑ x ∈ pentPorts c, (G.neighborFinset x ∩ pentPorts c).card) = 4 := by
            simpa only [he] using sumE
          have far := separated_far_vertices sq c reg no4 no8 ⟨two,Bool.eq_false_iff.mpr adj⟩ inside cap
          change 2 ≤ (univ.filter (fun y => y ∉ R ∧ y ∉ P ∧ ∀ t ∈ P, ¬G.Adj y t)).card at far
          have balance := layers.2
          rw [rsize] at balance
          change 5 * P.card + _ = 5 + Fintype.card V + 2*E.card + Q.card at balance
          omega
        · omega
    exact ⟨by omega,fun _ => full⟩

end Pentagon64Finite
namespace Pentagon64Finite
open SimpleGraph Finset

/-- Every quartic graph with a pentagon, no square and no octagon has at least
32 vertices. If the distinguished pentagon has a number of triangular edges
different from one, the graph has at least 33 vertices. -/
theorem pentagon_order_by_triangle_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : (cycleGraph 5).Copy G) (S : Finset (Fin 5))
    (regular : ∀ x, G.degree x = 4) (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    (spec : ∀ i, i ∈ S ↔ ∃ z, G.Adj (c i) z ∧ G.Adj (c (i+1)) z) :
    32 ≤ Fintype.card V ∧ (S.card ≠ 1 → 33 ≤ Fintype.card V) := by
  classical
  apply sharp_orders_of_weighted_bound G c S regular no4 no8 spec
  intro m f small inj base E D tip eSub dSub direct separate away links
  apply Weighted.joint_bound m small f (fun i hi j hj => inj i j hi hj)
    base no4 no8 E D eSub dSub direct tip separate
  · exact fun d hd i hi => (away d hd i hi).symm
  · exact fun d hd => ⟨(links d hd).1.symm,(links d hd).2.symm⟩

end Pentagon64Finite

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro V G _ _ c S regular no4 no8 spec _
  obtain ⟨size,other⟩ := Pentagon64Finite.pentagon_order_by_triangle_edges G c S regular no4 no8 spec
  refine ⟨by omega, ?_, fun _ => size, fun _ => by omega⟩
  intro empty
  exact other (by simp [empty])
