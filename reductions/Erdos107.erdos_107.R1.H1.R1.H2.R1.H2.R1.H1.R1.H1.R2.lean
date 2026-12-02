import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Classify the central six labels up to reflection, then eliminate both
endpoints. A vertex of the graph is a signed fan comparison or a constant.
Each edge has a six-label witness. A realizable clean extension preserves
every implication. Only the forty-six central profiles enter the two
fourteen-label graph problems. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2

theorem normalize {I : Type*} [LinearOrder I] (h : I → I → I → Bool) (L R : I)
    (least : ∀ i, L ≤ i) (last : ∀ i, i ≤ R) :
    let Clean (h : I → I → I → Bool) : Prop :=
      (∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)) ∧
    ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = true ∧ h b c d = true ∧ h c d e = true) ∧
    ¬ (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∧
    ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∧
    ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
    Clean h → ∃ s : Bool, Clean (fun a b c => if a=L ∧ c=R then s else h a b c) := by
  intro Clean clean
  let replaceOuter (f : I → I → I → Bool) (a b : I) (z : Bool) (i j k : I) :=
    if i=a ∧ k=b then z else f i j k
  classical
  obtain ⟨pkt,up,down,mix,tip⟩ := clean
  let Pos := ∃ i j, L < i ∧ i < j ∧ j < R ∧ h L i j=true ∧ h i j R=true
  let s := decide Pos
  let g := replaceOuter h L R s
  have early {a b c d : I} (cd : c < d) : g a b c=h a b c := by
    have ne := (cd.trans_le (last d)).ne
    simp [g,replaceOuter,ne]
  have late {a b c d : I} (ab : a < b) : g b c d=h b c d := by
    have ne := ((least a).trans_lt ab).ne'
    simp [g,replaceOuter,ne]
  have noPair (hp : Pos) {u v} (lu : L < u) (uv : u < v) (vr : v < R)
      (a : h L u v=false) (b : h u v R=false) : False := by
    obtain ⟨x,y,lx,xy,yr,c,d⟩ := hp
    exact mix ⟨L,x,y,R,u,v,lx,xy,yr,lu,uv,vr,c,d,a,b⟩
  have collapse (a b c d : I) (ab : a < b) (bc : b < c) (cd : c < d)
      (i : h a b c=false) (j : h b c d=false) : h a b d=false ∧ h a c d=false := by
    rcases pkt _ _ _ _ ab bc cd with p | p | p <;> grind
  refine ⟨s,?_,?_,?_,?_,?_⟩
  · intro a b c d ab bc cd
    change (g a b c=g a b d ∧ g a b d=g a c d) ∨
      (g a b c=g a b d ∧ g a c d=g b c d) ∨ (g a b d=g a c d ∧ g a c d=g b c d)
    rw [early cd,late ab]
    by_cases outer : a=L ∧ d=R
    · obtain ⟨rfl,rfl⟩ := outer
      simp only [g,replaceOuter, and_self, if_true]
      suffices either : h a b c=s ∨ h b c d=s by
        rcases either with x | y
        · exact Or.inl ⟨x,True.intro⟩
        · exact Or.inr (Or.inr ⟨True.intro,y.symm⟩)
      by_cases pos : Pos
      · rw [show s=true from decide_eq_true pos]
        by_cases p : h a b c=true
        · exact Or.inl p
        · right
          cases q : h b c d
          · exact (noPair pos ab bc cd (Bool.eq_false_iff.mpr p) q).elim
          · rfl
      · rw [show s=false from decide_eq_false pos]
        by_cases p : h a b c=false
        · exact Or.inl p
        · right
          cases q : h b c d
          · rfl
          · exact (pos ⟨b,c,ab,bc,cd,Bool.eq_true_of_not_eq_false p,q⟩).elim
    · simpa only [g,replaceOuter,if_neg outer] using pkt a b c d ab bc cd
  · rintro ⟨a,b,c,d,e,ab,bc,cd,de,p,q,r⟩
    exact up ⟨a,b,c,d,e,ab,bc,cd,de,(early cd).symm.trans p,(late ab).symm.trans q,(late bc).symm.trans r⟩
  · rintro ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,p,q,r,t⟩
    exact down ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,(early cd).symm.trans p,(late ab).symm.trans q,
      (late bc).symm.trans r,(late cd).symm.trans t⟩
  · rintro ⟨a,x,y,b,u,v,ax,xy,yb,au,uv,vb,p,q,r,t⟩
    exact mix ⟨a,x,y,b,u,v,ax,xy,yb,au,uv,vb,(early yb).symm.trans p,(late ax).symm.trans q,
      (early vb).symm.trans r,(late au).symm.trans t⟩
  · rintro ⟨a,x,b,u,v,w,ax,xb,au,uv,vw,wb,p,q,r,t⟩
    have i := (early vw).symm.trans q
    have j := (late au).symm.trans r
    have k := (late uv).symm.trans t
    by_cases outer : a=L ∧ b=R
    · obtain ⟨rfl,rfl⟩ := outer
      have pos : Pos := of_decide_eq_true (by simpa [replaceOuter,s] using p)
      exact noPair pos au (uv.trans vw) wb (collapse _ _ _ _ au uv vw i j).1 (collapse _ _ _ _ uv vw wb j k).2
    · exact tip ⟨a,x,b,u,v,w,ax,xb,au,uv,vw,wb,by simpa [replaceOuter,outer] using p,i,j,k⟩

theorem clean_minor {m n : ℕ} (h : Fin n → Fin n → Fin n → Bool)
    (f : Fin m → Fin m → Fin m → Bool) (lift : Fin m → Fin n) (inc : StrictMono lift)
    (eq : ∀ a b c, a < b → b < c → f a b c = h (lift a) (lift b) (lift c))
    (clean : (∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)) ∧
    ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = true ∧ h b c d = true ∧ h c d e = true) ∧
    ¬ (∃ a b c d e z, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < z ∧ h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e z = false) ∧
    ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∧
    ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)) : (∀ a b c d, a < b → b < c → c < d →
    (f a b c = f a b d ∧ f a b d = f a c d) ∨
    (f a b c = f a b d ∧ f a c d = f b c d) ∨
    (f a b d = f a c d ∧ f a c d = f b c d)) ∧
    ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ f a b c = true ∧ f b c d = true ∧ f c d e = true) ∧
    ¬ (∃ a b c d e z, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < z ∧ f a b c = false ∧ f b c d = false ∧ f c d e = false ∧ f d e z = false) ∧
    ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ f a x y = true ∧ f x y b = true ∧ f a u v = false ∧ f u v b = false) ∧
    ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ f a x b = true ∧ f a u v = false ∧ f u v w = false ∧ f v w b = false) := by
  obtain ⟨packet,up,down,mix,tip⟩ := clean
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b c d ab bc cd
    rw [eq a b c ab bc, eq a b d ab (bc.trans cd), eq a c d (ab.trans bc) cd, eq b c d bc cd]
    exact packet _ _ _ _ (inc ab) (inc bc) (inc cd)
  · rintro ⟨a,b,c,d,e,ab,bc,cd,de,t0,t1,t2⟩
    exact up ⟨lift a, lift b, lift c, lift d, lift e, inc ab, inc bc, inc cd, inc de, (eq a b c ab bc).symm.trans t0, (eq b c d bc cd).symm.trans t1, (eq c d e cd de).symm.trans t2⟩
  · rintro ⟨a,b,c,d,e,z,ab,bc,cd,de,ez,t0,t1,t2,t3⟩
    exact down ⟨lift a, lift b, lift c, lift d, lift e, lift z, inc ab, inc bc, inc cd, inc de, inc ez, (eq a b c ab bc).symm.trans t0, (eq b c d bc cd).symm.trans t1, (eq c d e cd de).symm.trans t2, (eq d e z de ez).symm.trans t3⟩
  · rintro ⟨a,x,y,b,u,v,ax,xy,yb,au,uv,vb,t0,t1,t2,t3⟩
    exact mix ⟨lift a, lift x, lift y, lift b, lift u, lift v, inc ax, inc xy, inc yb, inc au, inc uv, inc vb, (eq a x y ax xy).symm.trans t0, (eq x y b xy yb).symm.trans t1, (eq a u v au uv).symm.trans t2, (eq u v b uv vb).symm.trans t3⟩
  · rintro ⟨a,x,b,u,v,w,ax,xb,au,uv,vw,wb,t0,t1,t2,t3⟩
    exact tip ⟨lift a, lift x, lift b, lift u, lift v, lift w, inc ax, inc xb, inc au, inc uv, inc vw, inc wb, (eq a x b ax xb).symm.trans t0, (eq a u v au uv).symm.trans t1, (eq u v w uv vw).symm.trans t2, (eq v w b vw wb).symm.trans t3⟩

/-- Every relation valid on a set of six labels holds for the corresponding
fan values in an actual clean extension. Implications compose along a path. -/
theorem path_forces {V : Type*} (E : V → V → Prop) (A : V → Prop)
    (closed : ∀ u v, E u v → A u → A v) {u v : V}
    (p : Relation.ReflTransGen E u v) (start : A u) : A v := by
  induction p with
  | refl => exact start
  | tail _ e ih => exact closed _ _ e ih

theorem clean_reflection (h : Fin 16 → Fin 16 → Fin 16 → Bool) (ch : (∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)) ∧
    ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = true ∧ h b c d = true ∧ h c d e = true) ∧
    ¬ (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∧
    ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∧
    ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)) :
    let h (a b c : Fin 16) := h c.rev b.rev a.rev
    (∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)) ∧
    ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = true ∧ h b c d = true ∧ h c d e = true) ∧
    ¬ (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∧
    ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∧
    ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false) := by
  intro f
  obtain ⟨pk,pos,neg,mix,tip⟩ := ch
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b c d ab bc cd
    rcases pk _ _ _ _ (Fin.rev_lt_rev.mpr cd) (Fin.rev_lt_rev.mpr bc) (Fin.rev_lt_rev.mpr ab) with z | z | z
    · exact Or.inr (Or.inr ⟨z.2.symm,z.1.symm⟩)
    · exact Or.inr (Or.inl ⟨z.2.symm,z.1.symm⟩)
    · exact Or.inl ⟨z.2.symm,z.1.symm⟩
  · rintro ⟨a,b,c,d,e,ab,bc,cd,de,x,y,z⟩
    exact pos ⟨e.rev,d.rev,c.rev,b.rev,a.rev,Fin.rev_lt_rev.mpr de,Fin.rev_lt_rev.mpr cd,Fin.rev_lt_rev.mpr bc,Fin.rev_lt_rev.mpr ab,z,y,x⟩
  · rintro ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,x,y,z,w⟩
    exact neg ⟨f.rev,e.rev,d.rev,c.rev,b.rev,a.rev,Fin.rev_lt_rev.mpr ef,Fin.rev_lt_rev.mpr de,Fin.rev_lt_rev.mpr cd,Fin.rev_lt_rev.mpr bc,Fin.rev_lt_rev.mpr ab,w,z,y,x⟩
  · rintro ⟨a,x,y,b,u,v,ax,xy,yb,au,uv,vb,i,j,k,l⟩
    exact mix ⟨b.rev,y.rev,x.rev,a.rev,v.rev,u.rev,Fin.rev_lt_rev.mpr yb,Fin.rev_lt_rev.mpr xy,Fin.rev_lt_rev.mpr ax,Fin.rev_lt_rev.mpr vb,Fin.rev_lt_rev.mpr uv,Fin.rev_lt_rev.mpr au,j,i,l,k⟩
  · rintro ⟨a,x,b,u,v,w,ax,xb,au,uv,vw,wb,i,j,k,l⟩
    exact tip ⟨b.rev,x.rev,a.rev,w.rev,v.rev,u.rev,Fin.rev_lt_rev.mpr xb,Fin.rev_lt_rev.mpr ax,Fin.rev_lt_rev.mpr wb,Fin.rev_lt_rev.mpr vw,Fin.rev_lt_rev.mpr uv,Fin.rev_lt_rev.mpr au,i,l,k,j⟩

/-- The six central labels have just forty-six possible signatures up to
reflection. Bits enumerate increasing triples in lexicographic order. -/
def H1 : Prop :=
  let code (h : Fin 6 → Fin 6 → Fin 6 → Bool) : Nat :=
    [h 0 1 2, h 0 1 3, h 0 1 4, h 0 1 5, h 0 2 3, h 0 2 4, h 0 2 5, h 0 3 4, h 0 3 5, h 0 4 5, h 1 2 3, h 1 2 4, h 1 2 5, h 1 3 4, h 1 3 5, h 1 4 5, h 2 3 4, h 2 3 5, h 2 4 5, h 3 4 5].foldr (fun b n => b.toNat + 2*n) 0
  let profiles : List Nat := [524289, 524291, 524295, 524303, 524307, 524311, 524319, 524343, 524351, 524415, 524927, 525183, 525311, 786435, 786439, 786447, 786451, 786455, 786463, 786959, 786975, 787039, 787071, 787295, 787327, 787455, 819219, 819731, 819739, 819743, 819803, 819807, 819839, 820059, 820063, 820095, 820223, 918367, 918399, 918527, 951135, 951167, 951295, 967551, 967679, 971775]
  ∀ h : Fin 6 → Fin 6 → Fin 6 → Bool,
  ((∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)) ∧
    ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = true ∧ h b c d = true ∧ h c d e = true) ∧
    ¬ (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∧
    ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∧
    ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)) → h 0 1 2=true → h 1 2 3=false →
  h 2 3 4=false → h 3 4 5=true →
  code h ∈ profiles ∨ code (fun i j k => h k.rev j.rev i.rev) ∈ profiles

def H2 : Prop :=
  let I := Fin 16
  let M := Fin 14
  let mid (i : M) : I := i.succ.castSucc
  let V := Bool ⊕ (Bool × M × M)
  let F := I → I → I → Bool
  let val (f : F) : V → Bool := Sum.elim id fun (t,i,j) =>
    if t then f 0 (mid i) (mid j) else !(f (mid i) (mid j) 15)
  let Good (h : Fin 6 → Fin 6 → Fin 6 → Bool) : Prop :=
    (∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)) ∧
    ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = true ∧ h b c d = true ∧ h c d e = true) ∧
    ¬ (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∧
    ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∧
    ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ g : M → M → M → Bool,
  ([g 4 5 6, g 4 5 7, g 4 5 8, g 4 5 9, g 4 6 7, g 4 6 8, g 4 6 9, g 4 7 8, g 4 7 9, g 4 8 9, g 5 6 7, g 5 6 8, g 5 6 9, g 5 7 8, g 5 7 9, g 5 8 9, g 6 7 8, g 6 7 9, g 6 8 9, g 7 8 9].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ ([524289, 524291, 524295, 524303, 524307, 524311, 524319, 524343, 524351, 524415, 524927, 525183, 525311, 786435, 786439, 786447, 786451, 786455, 786463, 786959, 786975, 787039, 787071, 787295, 787327, 787455, 819219, 819731, 819739, 819743, 819803, 819807, 819839, 820059, 820063, 820095, 820223, 918367, 918399, 918527, 951135, 951167, 951295, 967551, 967679, 971775] : List Nat) →
  let E (u v : V) : Prop := ∃ e : Fin 6 ↪o I, ∀ f : F,
    (∀ i j k, i<j → j<k → f (mid i) (mid j) (mid k)=g i j k) →
    (∀ i, f 0 (mid i) 15=true) →
    Good (fun i j k => f (e i) (e j) (e k)) →
    val f u=true → val f v=true
  Relation.ReflTransGen E (.inl true) (.inl false)

def H3 : Prop :=
  let I := Fin 16
  let M := Fin 14
  let mid (i : M) : I := i.succ.castSucc
  let V := Bool ⊕ (Bool × M × M)
  let F := I → I → I → Bool
  let val (f : F) : V → Bool := Sum.elim id fun (t,i,j) =>
    if t then f 0 (mid i) (mid j) else !(f (mid i) (mid j) 15)
  let Good (h : Fin 6 → Fin 6 → Fin 6 → Bool) : Prop :=
    (∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)) ∧
    ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = true ∧ h b c d = true ∧ h c d e = true) ∧
    ¬ (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∧
    ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∧
    ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ g : M → M → M → Bool,
  ([g 4 5 6, g 4 5 7, g 4 5 8, g 4 5 9, g 4 6 7, g 4 6 8, g 4 6 9, g 4 7 8, g 4 7 9, g 4 8 9, g 5 6 7, g 5 6 8, g 5 6 9, g 5 7 8, g 5 7 9, g 5 8 9, g 6 7 8, g 6 7 9, g 6 8 9, g 7 8 9].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ ([524289, 524291, 524295, 524303, 524307, 524311, 524319, 524343, 524351, 524415, 524927, 525183, 525311, 786435, 786439, 786447, 786451, 786455, 786463, 786959, 786975, 787039, 787071, 787295, 787327, 787455, 819219, 819731, 819739, 819743, 819803, 819807, 819839, 820059, 820063, 820095, 820223, 918367, 918399, 918527, 951135, 951167, 951295, 967551, 967679, 971775] : List Nat) →
  let E (u v : V) : Prop := ∃ e : Fin 6 ↪o I, ∀ f : F,
    (∀ i j k, i<j → j<k → f (mid i) (mid j) (mid k)=g i j k) →
    (∀ i, f 0 (mid i) 15=false) →
    Good (fun i j k => f (e i) (e j) (e k)) →
    val f u=true → val f v=true
  Relation.ReflTransGen E (.inl true) (.inl false)

theorem exclude_profile (yes : H2) (no : H3) (h : Fin 16 → Fin 16 → Fin 16 → Bool)
    (sig : ([h 5 6 7, h 5 6 8, h 5 6 9, h 5 6 10, h 5 7 8, h 5 7 9, h 5 7 10, h 5 8 9, h 5 8 10, h 5 9 10, h 6 7 8, h 6 7 9, h 6 7 10, h 6 8 9, h 6 8 10, h 6 9 10, h 7 8 9, h 7 8 10, h 7 9 10, h 8 9 10].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ ([524289, 524291, 524295, 524303, 524307, 524311, 524319, 524343, 524351, 524415, 524927, 525183, 525311, 786435, 786439, 786447, 786451, 786455, 786463, 786959, 786975, 787039, 787071, 787295, 787327, 787455, 819219, 819731, 819739, 819743, 819803, 819807, 819839, 820059, 820063, 820095, 820223, 918367, 918399, 918527, 951135, 951167, 951295, 967551, 967679, 971775] : List Nat)) (ch : (∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)) ∧
    ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = true ∧ h b c d = true ∧ h c d e = true) ∧
    ¬ (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∧
    ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∧
    ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)) : False := by
  let m (i : Fin 14) : Fin 16 := i.succ.castSucc
  have lo (i) : 0 < m i := by change 0 < i.val+1; omega
  let g (i j k : Fin 14) := h (m i) (m j) (m k)
  obtain ⟨s,good⟩ := normalize h 0 15 (fun i => Fin.zero_le _) (fun i => Fin.le_last i) ch
  let f (a b c : Fin 16) := if a=0 ∧ c=15 then s else h a b c
  have core (i j k : Fin 14) (_ : i<j) (_ : j<k) : f (m i) (m j) (m k)=g i j k := by
    simp [f,g,(lo i).ne']
  have chord (i : Fin 14) : f 0 (m i) 15=s := by simp [f]
  have restricted (e : Fin 6 ↪o Fin 16) := clean_minor f
    (fun a b c => f (e a) (e b) (e c)) e e.strictMono (fun _ _ _ _ _ => rfl) good
  let V := Bool ⊕ (Bool × Fin 14 × Fin 14)
  let value : V → Bool := Sum.elim id fun (t,i,j) =>
    if t then f 0 (m i) (m j) else !(f (m i) (m j) 15)
  cases s with
  | false =>
    have path := no g sig
    exact Bool.noConfusion (path_forces _ (fun v => value v=true)
      (fun _ _ ⟨e,valid⟩ => valid f core chord (restricted e)) path rfl)
  | true =>
    have path := yes g sig
    exact Bool.noConfusion (path_forces _ (fun v => value v=true)
      (fun _ _ ⟨e,valid⟩ => valid f core chord (restricted e)) path rfl)

theorem main : H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro catalogue yes no h pk e6 e7 e5 e8
  by_contra bad
  have hpos : ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = true ∧ h b c d = true ∧ h c d e = true) := fun w => bad (Or.inl w)
  have hneg : ¬ (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) := fun w => bad (Or.inr (Or.inl w))
  have hmix : ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) := by
    rintro ⟨a,x,y,b,u,v,rest⟩
    exact bad (Or.inr (Or.inr (Or.inl ⟨a,b,x,y,u,v,rest⟩)))
  have htip : ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false) := by
    rintro ⟨a,x,b,u,v,w,rest⟩
    exact bad (Or.inr (Or.inr (Or.inr ⟨a,b,x,u,v,w,rest⟩)))
  let m (i : Fin 6) : Fin 16 := ⟨i.val+5,by omega⟩
  let center (i j k : Fin 6) := h (m i) (m j) (m k)
  have inc : StrictMono m := fun _ _ ij => Nat.add_lt_add_right ij 5
  have ch := And.intro pk (And.intro hpos (And.intro hneg (And.intro hmix htip)))
  have cc := clean_minor h center m inc (fun _ _ _ _ _ => rfl) ch
  rcases catalogue center cc e5 e6 e7 e8 with sig | sig
  · exact exclude_profile yes no h sig ch
  · exact exclude_profile yes no (fun i j k => h k.rev j.rev i.rev) sig (clean_reflection h ch)

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2
