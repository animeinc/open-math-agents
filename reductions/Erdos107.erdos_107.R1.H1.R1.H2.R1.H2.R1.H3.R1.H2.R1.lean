import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-! Delete both extremes in the mixed central case. Each one-point extension
of the fourteen interior labels is encoded by its angular permutation.
A pair rising in both orders and a pair falling in both would form opposite
four-chains between the two extremes. A spanning negative five-chain already
contains a spanning negative four-chain, so the eliminated spanning turns
can even be chosen constant. -/
namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- On a common monotone subsequence of the two endpoint orders, the
two exterior vertices provide both end turns. Six increasing-agreement
labels or eleven decreasing-agreement labels already suffice. -/
def H1 : Prop := ∀ t : Bool,
  let I := Fin (if t then 6 else 11)
  ∀ g : I → I → I → Bool,
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ g a b c = true ∧ g b c d = true ∧ g c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false) ∨
  (t = true ∧ ∃ a b c, a < b ∧ b < c ∧ g a b c = true) ∨
  (t = false ∧ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ g a b c = false ∧ g b c d = false)

/-- Gluing the two clean fifteen-label minors. The only common
comparisons are increasing, with every such subsequence shorter than 6. -/
def H2 : Prop :=
  let I := Fin 14
  let J := Fin 15
  let low (i : J) : I := ⟨min (i.val-1) 13, by omega⟩
  let high (i : J) : I := ⟨min i.val 13, by omega⟩
  let Clean (f : J → J → J → Bool) : Prop :=
    (∀ a b c d, a < b → b < c → c < d →
    (f a b c = f a b d ∧ f a b d = f a c d) ∨
    (f a b c = f a b d ∧ f a c d = f b c d) ∨
    (f a b d = f a c d ∧ f a c d = f b c d)) ∧
    ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ f a b c = true ∧ f b c d = true ∧ f c d e = true) ∧
    ¬ (∃ a b c d e z, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < z ∧ f a b c = false ∧ f b c d = false ∧ f c d e = false ∧ f d e z = false) ∧
    ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ f a x y = true ∧ f x y b = true ∧ f a u v = false ∧ f u v b = false) ∧
    ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ f a x b = true ∧ f a u v = false ∧ f u v w = false ∧ f v w b = false)
  ∀ (g : I → I → I → Bool) (l r : Equiv.Perm I),
  let left (a b c : J) := if a = 0 then decide (l (low b) < l (low c))
    else g (low a) (low b) (low c)
  let right (a b c : J) := if c = 14 then decide (r (high a) < r (high b))
    else g (high a) (high b) (high c)
  Clean left → Clean right →
  g 5 6 7 = true → g 5 6 8 = true → g 6 7 8 = false → g 5 7 8 = true →
  (∀ i j k, i < j → j < k → l i < l j → g i j k = true → ¬ r j < r k) →
  (∀ i j k m, i < j → j < k → k < m → l j < l i →
    g i j k = false → g j k m = false → ¬ r m < r k) →
  (∀ i j, i < j → ¬ (l j < l i ∧ r j < r i)) →
  (∀ f : Fin 6 ↪o I, ¬ (StrictMono (l ∘ f) ∧ StrictMono (r ∘ f))) → False

/-- Gluing the two clean fifteen-label minors. The only common
comparisons are decreasing, with every such subsequence shorter than 11. -/
def H3 : Prop :=
  let I := Fin 14
  let J := Fin 15
  let low (i : J) : I := ⟨min (i.val-1) 13, by omega⟩
  let high (i : J) : I := ⟨min i.val 13, by omega⟩
  let Clean (f : J → J → J → Bool) : Prop :=
    (∀ a b c d, a < b → b < c → c < d →
    (f a b c = f a b d ∧ f a b d = f a c d) ∨
    (f a b c = f a b d ∧ f a c d = f b c d) ∨
    (f a b d = f a c d ∧ f a c d = f b c d)) ∧
    ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ f a b c = true ∧ f b c d = true ∧ f c d e = true) ∧
    ¬ (∃ a b c d e z, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < z ∧ f a b c = false ∧ f b c d = false ∧ f c d e = false ∧ f d e z = false) ∧
    ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ f a x y = true ∧ f x y b = true ∧ f a u v = false ∧ f u v b = false) ∧
    ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ f a x b = true ∧ f a u v = false ∧ f u v w = false ∧ f v w b = false)
  ∀ (g : I → I → I → Bool) (l r : Equiv.Perm I),
  let left (a b c : J) := if a = 0 then decide (l (low b) < l (low c))
    else g (low a) (low b) (low c)
  let right (a b c : J) := if c = 14 then decide (r (high a) < r (high b))
    else g (high a) (high b) (high c)
  Clean left → Clean right →
  g 5 6 7 = true → g 5 6 8 = true → g 6 7 8 = false → g 5 7 8 = true →
  (∀ i j k, i < j → j < k → l i < l j → g i j k = true → ¬ r j < r k) →
  (∀ i j k m, i < j → j < k → k < m → l j < l i →
    g i j k = false → g j k m = false → ¬ r m < r k) →
  (∀ i j, i < j → ¬ (l i < l j ∧ r i < r j)) →
  (∀ f : Fin 11 ↪o I, ¬ (StrictAnti (l ∘ f) ∧ StrictAnti (r ∘ f))) → False

theorem rank_fan {n : ℕ} (f : Fin n → Fin n → Bool)
    (between : ∀ i j k, i < j → j < k → f i j = f j k → f i k = f i j) :
    ∃ π : Equiv.Perm (Fin n), ∀ i j, i < j → (f i j = true ↔ π i < π j) := by
  classical
  let lt (i j : Fin n) := (i < j ∧ f i j = true) ∨ (j < i ∧ f j i = false)
  have irrefl (i) : ¬lt i i := by simp [lt]
  have total (i j) (ne : i ≠ j) : lt i j ∨ lt j i := by
    rcases lt_or_gt_of_ne ne with he | he
    · cases hf : f i j <;> simp [lt, he, hf]
    · cases hf : f j i <;> simp [lt, he, hf]
  have trans (i j k) (a : lt i j) (b : lt j k) : lt i k := by
    unfold lt at *
    rcases a with ⟨ij, a⟩ | ⟨ji, a⟩ <;> rcases b with ⟨jk, b⟩ | ⟨kj, b⟩
    · exact Or.inl ⟨ij.trans jk, (between _ _ _ ij jk (a.trans b.symm)).trans a⟩
    · rcases lt_trichotomy i k with ik | rfl | ki
      · left; refine ⟨ik, ?_⟩
        cases hh : f i k <;> grind
      · simp_all
      · right; refine ⟨ki, ?_⟩
        cases hh : f k i <;> grind
    · rcases lt_trichotomy i k with ik | rfl | ki
      · left; refine ⟨ik, ?_⟩
        cases hh : f i k <;> grind
      · simp_all
      · right; refine ⟨ki, ?_⟩
        cases hh : f k i <;> grind
    · exact Or.inr ⟨kj.trans ji, (between _ _ _ kj ji (b.trans a.symm)).trans b⟩
  let pred (i) := Finset.univ.filter fun j => lt j i
  have own (i) : i ∉ pred i := by simp [pred, irrefl]
  have sub (i) : pred i ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun e => own i (e ▸ Finset.mem_univ i))
  let rank (i) : Fin n := ⟨(pred i).card, by simpa using Finset.card_lt_card (sub i)⟩
  have inc {i j} (a : lt i j) : rank i < rank j := by
    change (pred i).card < (pred j).card
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro k hk
      simp only [pred,Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
      exact trans _ _ _ hk a
    · intro e
      have : i ∈ pred j := by simpa [pred] using a
      exact own i (e ▸ this)
  have inj : Function.Injective rank := by
    intro i j e
    by_contra ne
    rcases total i j ne with a | a
    · exact (inc a).ne e
    · exact (inc a).ne e.symm
  let π := Equiv.ofBijective rank ((Finite.injective_iff_bijective).mp inj)
  refine ⟨π, fun i j ij => ⟨fun e => inc (Or.inl ⟨ij,e⟩), ?_⟩⟩
  intro e
  cases v : f i j
  · exact False.elim ((inc (Or.inr ⟨ij,v⟩)).not_gt e)
  · rfl

private theorem clean_minor {m n : ℕ} (h : Fin n → Fin n → Fin n → Bool)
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

private theorem short_subsequence (th : H1) (h : Fin 16 → Fin 16 → Fin 16 → Bool)
    (up : ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = true ∧ h b c d = true ∧ h c d e = true))
    (down : ¬ (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false))
    (s : Bool) (v : Fin (if s then 6 else 11) → Fin 16) (inc : StrictMono v)
    (bottom : ∀ i, 0 < v i) (top : ∀ i, v i < 15)
    (left : ∀ i j, i < j → h 0 (v i) (v j) = s)
    (right : ∀ i j, i < j → h (v i) (v j) 15 = s) : False := by
  rcases th s (fun i j k => h (v i) (v j) (v k)) with hp | hn | ⟨hs,a,b,c,ab,bc,t⟩ | ⟨hs,a,b,c,d,ab,bc,cd,t,u⟩
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,t,u,w⟩ := hp
    exact up ⟨v a,v b,v c,v d,v e,inc ab,inc bc,inc cd,inc de,t,u,w⟩
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,t,u,w,x⟩ := hn
    exact down ⟨v a,v b,v c,v d,v e,v f,inc ab,inc bc,inc cd,inc de,inc ef,t,u,w,x⟩
  · exact up ⟨0,v a,v b,v c,15,bottom _,inc ab,inc bc,top _,(left _ _ ab).trans hs,t,(right _ _ bc).trans hs⟩
  · exact down ⟨0,v a,v b,v c,v d,15,bottom _,inc ab,inc bc,inc cd,top _,
      (left _ _ ab).trans hs,t,u,(right _ _ cd).trans hs⟩

/-- An obstruction on sixteen vertices would yield a clean fourteen-point
core with two angular permutations. Which comparisons the permutations
have in common determines which of the two gluing results applies. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro th rise fall h p3 p4 n4 n5 pc3 pc4 nc3 nc4 nc5 pk s0 s1 s2 s3
    tri pos neg cap avoid4 avoid5 _ _ _ _ _ _ _ up down
  classical
  let mid (i : Fin 14) : Fin 16 := ⟨i.val+1, by omega⟩
  have mono : StrictMono mid := fun _ _ ab => Nat.add_lt_add_right ab 1
  have bottom (i) : (0 : Fin 16) < mid i := by change 0 < i.val+1; omega
  have top (i) : mid i < (15 : Fin 16) := by change i.val+1 < 15; omega
  let g (i j k : Fin 14) := h (mid i) (mid j) (mid k)
  obtain ⟨l,leq⟩ := rank_fan (fun i j => h 0 (mid i) (mid j)) (by
    intro i j k ij jk e
    have p := pk 0 _ _ _ (bottom i) (mono ij) (mono jk)
    rcases p with p | p | p <;> grind)
  obtain ⟨r,req⟩ := rank_fan (fun i j => h (mid i) (mid j) 15) (by
    intro i j k ij jk e
    have p := pk _ _ _ 15 (mono ij) (mono jk) (top k)
    rcases p with p | p | p <;> grind)
  have ls (i j) (ij : i < j) : h 0 (mid i) (mid j) = decide (l i < l j) := by
    simpa using Bool.eq_iff_iff.mpr (show h 0 (mid i) (mid j) = true ↔ decide (l i < l j) = true by simpa using leq i j ij)
  have rs (i j) (ij : i < j) : h (mid i) (mid j) 15 = decide (r i < r j) := by
    simpa using Bool.eq_iff_iff.mpr (show h (mid i) (mid j) 15 = true ↔ decide (r i < r j) = true by simpa using req i j ij)
  let low (i : Fin 15) : Fin 14 := ⟨min (i.val-1) 13,by omega⟩
  let high (i : Fin 15) : Fin 14 := ⟨min i.val 13,by omega⟩
  let left (a b c : Fin 15) := if a = 0 then decide (l (low b) < l (low c))
    else g (low a) (low b) (low c)
  let right (a b c : Fin 15) := if c = 14 then decide (r (high a) < r (high b))
    else g (high a) (high b) (high c)
  have loweq (i : Fin 15) (nz : i≠0) : mid (low i) = i.castSucc := by
    apply Fin.ext; simp [mid,low]; omega
  have hieq (i : Fin 15) (lt : i < 14) : mid (high i) = i.succ := by
    apply Fin.ext; simp [mid,high]; change i.val < 14 at lt; omega
  have matchL (a b c : Fin 15) (ab : a < b) (bc : b < c) :
      left a b c = h a.castSucc b.castSucc c.castSucc := by
    have bn : b≠0 := by omega
    have cn : c≠0 := by omega
    have ord : low b < low c := mono.lt_iff_lt.mp (by rw [loweq _ bn,loweq _ cn]; exact bc)
    by_cases az : a = 0
    · subst a
      simpa only [left,if_pos rfl,loweq _ bn,loweq _ cn,show (0 : Fin 15).castSucc = (0 : Fin 16) by decide] using (ls _ _ ord).symm
    · simp [left,az,g,loweq _ az,loweq _ bn,loweq _ cn]
  have matchR (a b c : Fin 15) (ab : a < b) (bc : b < c) :
      right a b c = h a.succ b.succ c.succ := by
    have al : a < 14 := by omega
    have bl : b < 14 := by omega
    have ord : high a < high b := mono.lt_iff_lt.mp (by rw [hieq _ al,hieq _ bl]; exact Fin.succ_lt_succ_iff.mpr ab)
    by_cases cz : c = 14
    · subst c
      simpa only [right,if_pos rfl,hieq _ al,hieq _ bl,show (14 : Fin 15).succ = (15 : Fin 16) by decide] using (rs _ _ ord).symm
    · have cl : c < 14 := by omega
      simp [right,cz,g,hieq _ al,hieq _ bl,hieq _ cl]
  have noUp : ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = true ∧ h b c d = true ∧ h c d e = true) := by
    rintro ⟨a,b,c,d,e,i,j,k,m,x,y,z⟩
    exact up _ _ _ _ _ i j k m ⟨x,y,z⟩
  have noDown : ¬ (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) := by
    rintro ⟨a,b,c,d,e,f,i,j,k,m,n,x,y,z,w⟩
    exact down _ _ _ _ _ _ i j k m n ⟨x,y,z,w⟩
  have noMix : ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) := by
    rintro ⟨a,x,y,b,u,v,ax,xy,yb,au,uv,vb,i,j,k,m⟩
    exact avoid4 _ _ ⟨pos _ _ _ _ ax xy yb i j,neg _ _ _ _ au uv vb k m⟩
  have noTip : ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false) := by
    rintro ⟨a,x,b,u,v,w,ax,xb,au,uv,vw,wb,i,j,k,m⟩
    exact avoid5 _ _ ⟨tri _ _ _ ax xb i,cap _ _ _ _ _ au uv vw wb j k m⟩
  have cl := clean_minor h left Fin.castSucc (fun _ _ ab => ab) matchL ⟨pk,noUp,noDown,noMix,noTip⟩
  have cr := clean_minor h right Fin.succ (fun _ _ ab => Fin.succ_lt_succ_iff.mpr ab) matchR ⟨pk,noUp,noDown,noMix,noTip⟩
  have five (i j k) (ij : i < j) (jk : j < k) (li : l i < l j) (t : g i j k = true) (rk : r j < r k) : False :=
    noUp ⟨0,mid i,mid j,mid k,15,bottom _,mono ij,mono jk,top _,(leq _ _ ij).2 li,t,(req _ _ jk).2 rk⟩
  have six (i j k m) (ij : i < j) (jk : j < k) (km : k < m) (li : l j < l i)
      (t : g i j k = false) (u : g j k m = false) (rm : r m < r k) : False :=
    noDown ⟨0,mid i,mid j,mid k,mid m,15,bottom _,mono ij,mono jk,mono km,top _,
      (ls _ _ ij).trans (decide_eq_false li.not_gt),t,u,(rs _ _ km).trans (decide_eq_false rm.not_gt)⟩
  by_cases asc : ∃ i j, i < j ∧ l i < l j ∧ r i < r j
  · apply rise g l r cl cr s0 s1 s2 s3 five six
    · obtain ⟨a,b,ab,la,ra⟩ := asc
      rintro i j ij ⟨li,ri⟩
      exact noMix ⟨0,mid a,mid b,15,mid i,mid j,bottom _,mono ab,top _,bottom _,mono ij,top _,
        (leq _ _ ab).2 la,(req _ _ ab).2 ra,
        (ls _ _ ij).trans (decide_eq_false li.not_gt),(rs _ _ ij).trans (decide_eq_false ri.not_gt)⟩
    · rintro f ⟨lf,rf⟩
      apply short_subsequence th h noUp noDown true (mid ∘ f) (mono.comp f.strictMono)
        (fun i => bottom _) (fun i => top _)
      · exact fun _ _ ij => (leq _ _ (f.strictMono ij)).2 (lf ij)
      · exact fun _ _ ij => (req _ _ (f.strictMono ij)).2 (rf ij)
  · apply fall g l r cl cr s0 s1 s2 s3 five six
    · exact fun i j ij ⟨li,ri⟩ => asc ⟨i,j,ij,li,ri⟩
    · rintro f ⟨lf,rf⟩
      apply short_subsequence th h noUp noDown false (mid ∘ f) (mono.comp f.strictMono)
        (fun i => bottom _) (fun i => top _)
      · exact fun _ _ ij => (ls _ _ (f.strictMono ij)).trans (decide_eq_false (lf ij).not_gt)
      · exact fun _ _ ij => (rs _ _ (f.strictMono ij)).trans (decide_eq_false (rf ij).not_gt)

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
