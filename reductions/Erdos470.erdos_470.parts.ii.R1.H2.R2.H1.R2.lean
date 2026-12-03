import OMAReductions.R_Erdos470_erdos_470_parts_ii_R1_H2_R2
import Mathlib

/-!
A cube-root sieve for symmetric Goldbach offsets near a dyadic square.
The parent criterion for primitive weird numbers is due to @yiklin21.
For each prime up to the sieve cutoff the two forbidden residues coincide
exactly when the prime divides twice the center. V/W is the product of
the allowed local fractions. Every rough composite endpoint has only two
prime factors. Switching to the smaller factor puts the other prime in
a short interval. The only square in the full band is the center plus two, outside the offset range. The exact identity restores the count of double failures.
The two distribution estimates below are open.
-/

-- Credit: @animeinc
namespace OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R2_H1_R2
open Finset

/-- Cofinal lower bound for pairs surviving trial division on both sides. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ k ≥ B,
    let j := 3*k
    let N := 2^j
    let C := 2^(2*j+4)-2
    let z := 2^(2*k+2)+1
    let L := (range (z+1)).filter Nat.Prime
    let W := ∏ p ∈ L, p
    let V := ∏ p ∈ L, (p - (if p ∣ 2*C then 1 else 2))
    let R := (Icc 3 N).filter fun t => z < (C-t).minFac ∧ z < (C+t).minFac
    19*N*V ≤ 20*W*R.card

/-- Eventual upper bound for switched prime-cofactor counts with only
trial division on the complementary integer. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let j := 3*k
    let N := 2^j
    let C := 2^(2*j+4)-2
    let z := 2^(2*k+2)+1
    let L := (range (z+1)).filter Nat.Prime
    let W := ∏ p ∈ L, p
    let V := ∏ p ∈ L, (p - (if p ∣ 2*C then 1 else 2))
    let P := (Ioc z (C+N).sqrt).filter Nat.Prime
    let Q (p : ℕ) := (Ioc ((C-N-1)/p) ((C+N)/p)).filter fun q =>
      q.Prime ∧ p < q ∧ (p*q+3 ≤ C ∨ C+3 ≤ p*q) ∧ z < (2*C-p*q).minFac
    10*W*(∑ p ∈ P, (Q p).card) ≤ 9*N*V

lemma rough_trichotomy {n z : ℕ} (hn : 1 < n) (cap : n ≤ z^3)
    (rough : z < n.minFac) :
    n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ p ≤ q ∧ p*q = n := by
  by_cases prime : n.Prime
  · exact Or.inl prime
  right
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd n
  change n = p*q at hq
  have qbig : 1 < q := by
    by_contra! small
    interval_cases q <;> simp_all
  have qdvd : q ∣ n := ⟨p, by rw [hq, Nat.mul_comm]⟩
  have order : p ≤ q := Nat.minFac_le_of_dvd qbig qdvd
  refine ⟨p, q, hp, ?_, rough, order, hq.symm⟩
  by_contra composite
  have sq := Nat.minFac_sq_le_self (by omega : 0 < q) composite
  have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    ((Nat.minFac_dvd q).trans qdvd)
  have bound : p^3 ≤ n := by
    rw [hq, pow_succ, Nat.mul_comm (p^2) p]
    exact Nat.mul_le_mul_left p ((Nat.pow_le_pow_left hmin 2).trans sq)
  exact (Nat.pow_lt_pow_left rough (by decide : 3 ≠ 0)).not_ge (bound.trans cap)

lemma switch_witness {C N z n : ℕ} (left : 2 ≤ C-N) (lo : C-N ≤ n)
    (hi : n ≤ C+N) (cap : C+N ≤ z^3) (dist : n+3 ≤ C ∨ C+3 ≤ n)
    (rough : z < n.minFac) (other : z < (2*C-n).minFac) (bad : ¬ IsPrimePow n) :
    ∃ p ∈ (Ioc z (C+N).sqrt).filter Nat.Prime,
      ∃ q ∈ (Ioc ((C-N-1)/p) ((C+N)/p)).filter (fun q =>
        q.Prime ∧ p < q ∧ (p*q+3 ≤ C ∨ C+3 ≤ p*q) ∧ z < (2*C-p*q).minFac),
        p*q = n := by
  obtain hp | ⟨p,q,hp,hq,zp,pq,hprod⟩ :=
    rough_trichotomy (by omega : 1 < n) (hi.trans cap) rough
  · exact (bad hp.isPrimePow).elim
  have strict : p < q := by
    by_contra! h
    have e := le_antisymm pq h
    apply bad
    rw [← hprod, ← e, ← sq]
    exact hp.isPrimePow.pow (by decide : 2 ≠ 0)
  have small : p ≤ (C+N).sqrt :=
    Nat.le_sqrt.mpr ((Nat.mul_le_mul_left p pq).trans (hprod ▸ hi))
  refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨zp,small⟩,hp⟩,
    q, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩, hq, strict, hprod ▸ dist, hprod ▸ other⟩,hprod⟩
  · apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
    rw [Nat.mul_comm q p,hprod]
    omega
  · apply (Nat.le_div_iff_mul_le hp.pos).mpr
    rwa [Nat.mul_comm q p,hprod]

lemma semiprime_data {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (order : p < q) :
    (p*q).minFac = p ∧ ¬ IsPrimePow (p*q) := by
  let m := (p*q).minFac
  have hm : m.Prime := Nat.minFac_prime (by nlinarith [hp.two_le,hq.two_le])
  have low : m ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  have divs := hm.dvd_mul.mp (Nat.minFac_dvd (p*q))
  have eqp : m=p := by
    rcases divs with d|d
    · exact (Nat.prime_dvd_prime_iff_eq hm hp).mp d
    · have eq := (Nat.prime_dvd_prime_iff_eq hm hq).mp d
      omega
  refine ⟨eqp,?_⟩
  intro h
  obtain ⟨r,e,hr,_,he⟩ := (isPrimePow_nat_iff _).mp h
  have unique (s : ℕ) (hs : s.Prime) (hv : s ∣ p*q) : s=r := by
    rw [← he] at hv
    exact (Nat.prime_dvd_prime_iff_eq hs hr).mp (hs.dvd_of_dvd_pow hv)
  have := unique p hp (dvd_mul_right p q)
  have := unique q hq (dvd_mul_left q p)
  omega

lemma switched_exact (C N z : ℕ) (room : N+2 ≤ C) (cap : C+N ≤ z^3) :
    let P := (Ioc z (C+N).sqrt).filter Nat.Prime
    let Q (p : ℕ) := (Ioc ((C-N-1)/p) ((C+N)/p)).filter (fun q =>
      q.Prime ∧ p < q ∧ (p*q+3 ≤ C ∨ C+3 ≤ p*q) ∧ z < (2*C-p*q).minFac)
    let E := (Icc (C-N) (C+N)).filter (fun n =>
      (n+3 ≤ C ∨ C+3 ≤ n) ∧ z < n.minFac ∧ z < (2*C-n).minFac ∧ ¬ IsPrimePow n)
    (∑ p ∈ P, (Q p).card) = E.card := by
  classical
  intro P Q E
  rw [← card_sigma]
  have data {p q : ℕ} (h : (⟨p,q⟩ : Sigma (fun _ : ℕ => ℕ)) ∈ P.sigma Q) :
      p*q ∈ E ∧ (p*q).minFac=p := by
    obtain ⟨ph,qh⟩ := mem_sigma.mp h
    obtain ⟨pI,pp⟩ := mem_filter.mp ph
    obtain ⟨qI,qp,pq,gap,other⟩ := mem_filter.mp qh
    obtain ⟨qlo,qhi⟩ := mem_Ioc.mp qI
    have lo := (Nat.div_lt_iff_lt_mul pp.pos).mp qlo
    have hi := (Nat.le_div_iff_mul_le pp.pos).mp qhi
    rw [Nat.mul_comm q p] at lo hi
    obtain ⟨minimum,bad⟩ := semiprime_data pp qp pq
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hi⟩,gap,minimum ▸ (mem_Ioc.mp pI).1,other,bad⟩,minimum⟩
  apply card_bij (fun u _ => u.1*u.2)
  · intro ⟨p,q⟩ h
    exact (data h).1
  · rintro ⟨p,q⟩ h ⟨r,s⟩ h' equal
    change p*q = r*s at equal
    have m := (data h).2
    rw [equal,(data h').2] at m
    subst r
    have prime := (mem_filter.mp (mem_sigma.mp h).1).2
    have := Nat.eq_of_mul_eq_mul_left prime.pos equal
    subst s
    rfl
  · intro n hn
    obtain ⟨nI,gap,rough,other,bad⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp nI
    obtain ⟨p,hp,q,hq,eq⟩ := switch_witness (by omega) lo hi cap gap rough other bad
    exact ⟨⟨p,q⟩,mem_sigma.mpr ⟨hp,hq⟩,eq⟩

lemma only_square {N C n p : ℕ} (hN : 0 < N) (center : C+2 = (4*N)^2)
    (lo : C-N ≤ n) (hi : n ≤ C+N) (square : n=p^2) : n=C+2 := by
  have a : C ≤ N + n := by omega
  rcases lt_trichotomy p (4*N) with less|eq|more
  · have bound := Nat.pow_le_pow_left (show p+1 ≤ 4*N from less) 2
    have b : p ≤ 4*N-1 := by omega
    have e : 4*N-1+1=4*N := by omega
    have bound' := Nat.pow_le_pow_left b 2
    nlinarith [sq_nonneg (4*N-1), show (4*N-1+1)^2=(4*N)^2 by rw [e]]
  · rw [square,eq,← center]
  · have bound := Nat.pow_le_pow_left (show 4*N+1 ≤ p from more) 2
    nlinarith

lemma endpoint_count (C N z : ℕ) (room : N+2 ≤ C) :
    let R := (Icc 3 N).filter fun t => z < (C-t).minFac ∧ z < (C+t).minFac
    let E := (Icc (C-N) (C+N)).filter (fun n =>
      (n+3 ≤ C ∨ C+3 ≤ n) ∧ z < n.minFac ∧ z < (2*C-n).minFac ∧ ¬ IsPrimePow n)
    E.card = (R.filter (fun t => ¬ IsPrimePow (C-t))).card +
      (R.filter (fun t => ¬ IsPrimePow (C+t))).card := by
  classical
  intro R E
  let L := R.filter fun t => ¬ IsPrimePow (C-t)
  let U := R.filter fun t => ¬ IsPrimePow (C+t)
  change E.card = L.card + U.card
  rw [← card_disjSum]
  symm
  apply card_bij (fun v _ => Sum.elim (fun t => C-t) (fun t => C+t) v)
  · rintro (t|t) hv
    · change C-t ∈ E
      obtain ⟨hr,hbad⟩ := mem_filter.mp (inl_mem_disjSum.mp hv)
      obtain ⟨ht,hl,hp⟩ := mem_filter.mp hr
      obtain ⟨lo,hi⟩ := mem_Icc.mp ht
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,Or.inl (by omega),hl,
        by rwa [show 2*C-(C-t) = C+t by omega],hbad⟩
    · change C+t ∈ E
      obtain ⟨hr,hbad⟩ := mem_filter.mp (inr_mem_disjSum.mp hv)
      obtain ⟨ht,hl,hp⟩ := mem_filter.mp hr
      obtain ⟨lo,hi⟩ := mem_Icc.mp ht
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,Or.inr (by omega),hp,
        by rwa [show 2*C-(C+t) = C-t by omega],hbad⟩
  · rintro (a|a) ha (b|b) hb h
    all_goals simp only [inl_mem_disjSum,inr_mem_disjSum,L,U,R,mem_filter,mem_Icc,
      Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq] at *
    all_goals omega
  · intro n hn
    obtain ⟨hi,dist,r,o,bad⟩ := mem_filter.mp hn
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    rcases dist with l|h
    · have e : C-(C-n)=n := by omega
      refine ⟨Sum.inl (C-n), inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(by rwa [e]),by rwa [show C+(C-n)=2*C-n by omega]⟩,(by rwa [e])⟩),e⟩
    · have e : C+(n-C)=n := by omega
      refine ⟨Sum.inr (n-C), inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by rwa [show C-(n-C)=2*C-n by omega],(by rwa [e])⟩,(by rwa [e])⟩),e⟩

lemma rough_power_prime {C N z n : ℕ} (hN : 0 < N) (center : C+2=(4*N)^2)
    (room : N+2 ≤ C) (lo : C-N ≤ n) (hi : n ≤ C+N) (cap : C+N ≤ z^3)
    (gap : n+3 ≤ C ∨ C+3 ≤ n) (rough : z < n.minFac) :
    IsPrimePow n ↔ n.Prime := by
  refine ⟨fun power => ?_,Nat.Prime.isPrimePow⟩
  obtain prime|⟨p,q,hp,hq,_,order,prod⟩ :=
    rough_trichotomy (by omega : 1<n) (hi.trans cap) rough
  · exact prime
  · rcases order.eq_or_lt with eq|lt
    · have square : n=p^2 := by rw [←prod,←eq,sq]
      have := only_square hN center lo hi square
      omega
    · exact ((semiprime_data hp hq lt).2 (prod ▸ power)).elim

lemma binary_census (R : Finset ℕ) (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B] :
    R.card + (R.filter fun t => ¬ A t ∧ ¬ B t).card =
      (R.filter fun t => A t ∧ B t).card +
        ((R.filter fun t => ¬ A t).card + (R.filter fun t => ¬ B t).card) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert t R ht ih =>
    by_cases a : A t <;> by_cases b : B t <;> simp [filter_insert,a,b,ht] <;> omega

/-- The double-semiprime correction gives an exact identity for the count
of prime pairs among the surviving offsets of the symmetric window. -/
lemma sieve_identity (C N z : ℕ) (hn : 0<N) (hc : C+2=(4*N)^2) (room : N+2 ≤ C)
    (cap : C+N ≤ z^3) :
    let R := (Icc 3 N).filter fun t => z < (C-t).minFac ∧ z < (C+t).minFac
    let P := (Ioc z (C+N).sqrt).filter Nat.Prime
    let Q (p : ℕ) := (Ioc ((C-N-1)/p) ((C+N)/p)).filter (fun q =>
      q.Prime ∧ p < q ∧ (p*q+3 ≤ C ∨ C+3 ≤ p*q) ∧ z < (2*C-p*q).minFac)
    R.card + (R.filter fun t => ¬ (C-t).Prime ∧ ¬ (C+t).Prime).card =
      (R.filter fun t => (C-t).Prime ∧ (C+t).Prime).card + ∑ p ∈ P, (Q p).card := by
  classical
  intro R P Q
  have pw {t : ℕ} (r : t∈R) :
      (IsPrimePow (C-t) ↔ (C-t).Prime) ∧ (IsPrimePow (C+t) ↔ (C+t).Prime) := by
    obtain ⟨hI,left,right⟩ := mem_filter.mp r
    obtain ⟨lo,hi⟩ := mem_Icc.mp hI
    exact ⟨rough_power_prime hn hc room (by omega) (by omega) cap (Or.inl (by omega)) left,
      rough_power_prime hn hc room (by omega) (by omega) cap (Or.inr (by omega)) right⟩
  have left : (R.filter fun t => ¬ IsPrimePow (C-t)) = R.filter fun t => ¬ (C-t).Prime :=
    filter_congr fun _ ht => not_congr (pw ht).1
  have right : (R.filter fun t => ¬ IsPrimePow (C+t)) = R.filter fun t => ¬ (C+t).Prime :=
    filter_congr fun _ ht => not_congr (pw ht).2
  have eq := (switched_exact C N z room cap).trans (endpoint_count C N z room)
  change (∑ p ∈ P, (Q p).card) = (R.filter _).card+(R.filter _).card at eq
  rw [left,right] at eq
  rw [eq]
  exact binary_census R (fun t => (C-t).Prime) (fun t => (C+t).Prime)

lemma wheel_lower (m C : ℕ) :
    let P (r : ℕ) := (range (2*r+4)).filter Nat.Prime
    let v (p : ℕ) := p - (if p ∣ 2*C then 1 else 2)
    (∏ p ∈ P m, p) ≤ 2*(2*m+3)*(∏ p ∈ P m, v p) := by
  dsimp only
  let v (p : ℕ) := p - (if p ∣ 2*C then 1 else 2)
  change _ ≤ _ * (∏ p ∈ _, v p)
  induction m with
  | zero =>
    have h : (range 4).filter Nat.Prime = {2,3} := by decide
    change (∏ p ∈ (range 4).filter Nat.Prime, p) ≤ 6 * (∏ p ∈ (range 4).filter Nat.Prime, v p)
    rw [h]
    simp [v, show 2 ∣ 2*C from dvd_mul_right 2 C]
    split <;> decide
  | succ m ih =>
    let a := 2*m+4
    let b := a+1
    have ha : ¬ a.Prime := by
      apply Nat.not_prime_of_dvd_of_lt (m := 2)
      · exact ⟨m+2, by dsimp [a]; omega⟩
      · omega
      · dsimp [a]; omega
    have splitP : (range (2*(m+1)+4)).filter Nat.Prime =
        if b.Prime then insert b ((range a).filter Nat.Prime) else (range a).filter Nat.Prime := by
      rw [show 2*(m+1)+4 = a+1+1 by dsimp [a]; omega, range_add_one, range_add_one,
        filter_insert, filter_insert]
      simp [ha, b]
    have hb : b ∉ (range a).filter Nat.Prime := by simp [b]
    rw [splitP]
    split
    · rw [prod_insert hb, prod_insert hb]
      have hv : 2*m+3 ≤ v b := by dsimp [v,b,a]; split <;> omega
      calc
        b * _ ≤ b * (2*(2*m+3)*(∏ p ∈ (range a).filter Nat.Prime, v p)) :=
          Nat.mul_le_mul_left _ ih
        _ ≤ 2*(2*(m+1)+3)*(v b*(∏ p ∈ (range a).filter Nat.Prime, v p)) := by
          dsimp [b,a]; nlinarith only [Nat.mul_le_mul_right (2*(2*(m+1)+3)*(∏ p ∈ (range (2*m+4)).filter Nat.Prime, v p)) hv]
    · exact ih.trans (Nat.mul_le_mul_right _ (by omega))

lemma scale_margin {k : ℕ} (hk : 16 ≤ k) :
    40*(2^(2*k+2)+1)*(6*k+5) < 2^(3*k) := by
  have linear (i : ℕ) (hi : 16 ≤ i) : 200*(6*i+5) < 2^i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ]
      omega
  have h := Nat.mul_lt_mul_of_pos_left (linear k hk) (by positivity : 0 < 2^(2*k))
  rw [show 3*k = 2*k+k by omega, pow_add (2:ℕ) (2*k) k, pow_add (2:ℕ) (2*k) 2]
  have hpos : 0 < 2^(2*k) := by positivity
  nlinarith only [h, Nat.mul_le_mul_right (40*(6*k+5)) (show 1 ≤ 2^(2*k) from hpos)]

lemma scale_room (k : ℕ) :
    let j := 3*k
    let N := 2^j
    let C := 2^(2*j+4)-2
    let z := 2^(2*k+2)+1
    N+2 ≤ C ∧ C+N ≤ z^3 := by
  dsimp only
  let a : ℕ := 2^k
  have N : 2^(3*k) = a^3 := by rw [Nat.mul_comm 3 k,pow_mul]
  have C : 2^(2*(3*k)+4) = 16*(a^3)^2 := by
    rw [pow_add, Nat.mul_comm 2 (3*k), pow_mul,N]; ring
  have z : 2^(2*k+2) = 4*a^2 := by
    rw [pow_add, Nat.mul_comm 2 k,pow_mul]; ring
  rw [C,N,z]
  have apos : 1 ≤ a := by exact Nat.one_le_two_pow
  have apos3 : 1 ≤ a^3 := Nat.one_le_pow _ _ apos
  have ord : a^3 ≤ (a^3)^2 := by simpa [sq] using Nat.mul_le_mul_left (a^3) apos3
  have pos : 2 ≤ 16*(a^3)^2 := by nlinarith
  have sub := Nat.sub_add_cancel pos
  constructor
  · omega
  · nlinarith only [sub,ord,Nat.zero_le (a^2),Nat.zero_le (a^4)]

lemma positive_margin {N V W R S G z T : ℕ} (modpos : 0 < W)
    (wheel : W ≤ 2*z*V) (size : 40*z*T < N)
    (rough : 19*N*V ≤ 20*W*R) (switch : 10*W*S ≤ 9*N*V)
    (loss : R ≤ G+S) : T < G := by
  have vpos : 0 < V := by by_contra! h; simp_all
  by_contra! small
  have a := Nat.mul_le_mul_left (20*W) loss
  have b := Nat.mul_le_mul_left (20*W) small
  have c := Nat.mul_le_mul_right (20*T) wheel
  have d := Nat.mul_lt_mul_of_pos_right size vpos
  nlinarith only [rough,switch,a,b,c,d]

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R2.H1 := by
  intro h1 h2 B
  obtain ⟨K, upper⟩ := h2
  obtain ⟨k,hk,lower⟩ := h1 (max (max K B) 16)
  have kk : K ≤ k := by omega
  have kB : B ≤ k := by omega
  have k16 : 16 ≤ k := by omega
  let j := 3*k
  let N := 2^j
  let C := 2^(2*j+4)-2
  let z := 2^(2*k+2)+1
  let L := (range (z+1)).filter Nat.Prime
  let W := ∏ p ∈ L, p
  let V := ∏ p ∈ L, (p - (if p ∣ 2*C then 1 else 2))
  let R := (Icc 3 N).filter fun t => z < (C-t).minFac ∧ z < (C+t).minFac
  let P := (Ioc z (C+N).sqrt).filter Nat.Prime
  let Q (p : ℕ) := (Ioc ((C-N-1)/p) ((C+N)/p)).filter fun q =>
    q.Prime ∧ p < q ∧ (p*q+3 ≤ C ∨ C+3 ≤ p*q) ∧ z < (2*C-p*q).minFac
  let G := R.filter fun t => (C-t).Prime ∧ (C+t).Prime
  change 19*N*V ≤ 20*W*R.card at lower
  have up : 10*W*(∑ p ∈ P, (Q p).card) ≤ 9*N*V := upper k kk
  obtain ⟨room,cap⟩ := scale_room k
  have hn : 0 < N := by dsimp [N]; positivity
  have center : C+2=(4*N)^2 := by
    dsimp [C,N]
    rw [show 2*j+4 = j*2+4 by omega,pow_add,pow_mul]
    have pos : 1 ≤ (2^j)^2 := Nat.one_le_pow _ _ Nat.one_le_two_pow
    have cancel := Nat.sub_add_cancel (show 2 ≤ (2^j)^2*2^4 by omega)
    rw [cancel]; ring
  have iden := sieve_identity C N z hn center room cap
  have loss : R.card ≤ G.card + ∑ p ∈ P, (Q p).card :=
    (Nat.le_add_right _ _).trans_eq iden
  have wpos : 0 < W := Finset.prod_pos fun p hp => (mem_filter.mp hp).2.pos
  let m := 2^(2*k+1)-1
  have zz : z = 2*m+3 := by
    dsimp [z,m]
    rw [show 2*k+2 = (2*k+1)+1 by omega, pow_succ]
    have : 0 < 2^(2*k+1) := by positivity
    omega
  have wheel : W ≤ 2*z*V := by
    dsimp [W,V,L]
    rw [zz,show 2*m+3+1 = 2*m+4 by omega]
    exact wheel_lower m C
  have size : 40*z*(2*j+5) < N := by simpa [z,j,N,← Nat.mul_assoc] using scale_margin k16
  have good : G ⊆ (Icc 3 N).filter fun t => IsPrimePow (C-t) ∧ IsPrimePow (C+t) := by
    intro t ht
    obtain ⟨hr,hl,hp⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp hr).1,hl.isPrimePow,hp.isPrimePow⟩
  exact ⟨j, by dsimp [j]; omega, (positive_margin wpos wheel size lower up loss).trans_le (card_le_card good)⟩

end OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R2_H1_R2
