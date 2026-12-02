import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R2
import Mathlib

/-!
# A finite-dimensional lower sieve and prime correlation for Erdős 470(ii)

For the lower complementary branch of @parton69, the trial threshold is a
fixed power of the sample length. The first input is an unconditional lower
sieve: disjoint prime bands, squarefree progression moments and Bonferroni
truncations prove its stated quantitative bound. The other inputs concern
prime marginals on this sifted set and their joint correlation. Together
they give exponentially many prime pairs in arbitrarily late windows.
-/
open Finset
namespace OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2_H2_R2

/-- Effective count of pairs simultaneously free of small prime factors. -/
def H1 : Prop := by
  classical
  exact ∀ t : ℕ,
    let a := 2^t
    let s := 20000*a+16
    let z := 2^(s+6)
    let v := z^3
    let x := v^4
    let c (i : ℕ) := 1+v*(i+1)
    let p (i : ℕ) := (x-c i+1)*(x^2+x*c i+(c i)^2)+1
    let q (i : ℕ) := (x-c i)*(p i+1)+1
    let T := (range (z/4)).filter fun i => 2^a<(p i).minFac ∧ 2^a<(q i).minFac
    2^(17000*a) ≤ T.card

/-- Both marginal prime densities stay bounded below in the sifted sample. -/
def H2 : Prop := by
  classical
  exact ∃ C B : ℕ, ∀ t ≥ B,
    let a := 2^t
    let s := 20000*a+16
    let z := 2^(s+6)
    let v := z^3
    let x := v^4
    let c (i : ℕ) := 1+v*(i+1)
    let p (i : ℕ) := (x-c i+1)*(x^2+x*c i+(c i)^2)+1
    let q (i : ℕ) := (x-c i)*(p i+1)+1
    let T := (range (z/4)).filter fun i => 2^a<(p i).minFac ∧ 2^a<(q i).minFac
    let P := T.filter fun i => (p i).Prime
    let Q := T.filter fun i => (q i).Prime
    T.card ≤ C*P.card ∧ T.card ≤ C*Q.card

/-- On cofinally many scales the two prime marginals have a joint lower correlation bound. -/
def H3 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ B : ℕ, ∃ t ≥ B,
    let a := 2^t
    let s := 20000*a+16
    let z := 2^(s+6)
    let v := z^3
    let x := v^4
    let c (i : ℕ) := 1+v*(i+1)
    let p (i : ℕ) := (x-c i+1)*(x^2+x*c i+(c i)^2)+1
    let q (i : ℕ) := (x-c i)*(p i+1)+1
    let T := (range (z/4)).filter fun i => 2^a<(p i).minFac ∧ 2^a<(q i).minFac
    let P := T.filter fun i => (p i).Prime
    let Q := T.filter fun i => (q i).Prime
    let Both := T.filter fun i => (p i).Prime ∧ (q i).Prime
    P.card*Q.card ≤ D*(T.card*Both.card)

lemma quantitative {n l r j c d seed : ℕ} (pos : 0<seed) (many : seed≤n)
    (left : n≤c*l) (right : n≤c*r) (joint : l*r≤d*(n*j)) :
    seed ≤ c^2*d*j := by
  have sq := Nat.mul_le_mul left right
  have prod := Nat.mul_le_mul_left (c^2) joint
  have bound : n*n ≤ n*(c^2*d*j) := by nlinarith only [sq,prod]
  exact many.trans (Nat.le_of_mul_le_mul_left bound (by omega))

lemma paired_forms (x c : ℕ) (hc : c ≤ x) :
    let d := x-c
    let A := x^2+x*c+c^2
    let p := (d+1)*A+1
    let q := d*(p+1)+1
    p+c^3 = x^3+x^2+c*x+c^2+1 ∧ q+1=(d+1)*(d*A+2) ∧ p.Coprime q := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hc
  dsimp
  rw [Nat.add_sub_cancel_left]
  refine ⟨by ring, by ring, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  let A := (c+d)^2+(c+d)*c+c^2
  let p := (d+1)*A+1
  let q := d*(p+1)+1
  change p.gcd q ∣ 1
  have hp := Nat.gcd_dvd_left p q
  have hq := Nat.gcd_dvd_right p q
  have e : q = d*p+(d+1) := by dsimp [q]; ring
  have hd : p.gcd q ∣ d+1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hp d)).mp (show p.gcd q ∣ d*p+(d+1) from Eq.subst (motive := fun n => p.gcd q ∣ n) e hq)
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hd A)).mp hp

lemma window_geometry {z t : ℕ} (hz : 64≤z) (ht : 2*t+2 ≤ z) (pos : 0<t) :
    let v := z^3
    let x := v^4
    let c := 1+v*t
    let d := x-c
    let A := x^2+x*c+c^2
    let p := (d+1)*A+1
    let q := d*(p+1)+1
    2 ≤ c ∧ c^3+c ≤ x+1 ∧ c≤x ∧ p+c^3=x^3+x^2+c*x+c^2+1 ∧
      p<2*v^16 ∧ q<2*v^16 ∧ z<q ∧
      (p : ZMod v)=1 ∧ (q : ZMod v)= -1 := by
  intro v x c d A p q
  have zv : z≤v := by dsimp [v]; nlinarith [Nat.pow_le_pow_left hz 2,Nat.mul_le_mul_left z (show 1≤z^2 by exact Nat.one_le_pow _ _ (by omega))]
  have vpos : 0<v := by omega
  have z3 : z^3=v := rfl
  have c2 : 2*c≤v*z := by
    have h := Nat.mul_le_mul_left v ht
    dsimp [c]
    nlinarith only [h,vpos]
  have cpos : 2≤c := by dsimp [c]; nlinarith [Nat.mul_le_mul_left v pos]
  have cb : c^3+c ≤ x+1 := by
    have h := Nat.pow_le_pow_left c2 3
    rw [mul_pow,mul_pow,z3] at h
    have cc : c≤c^3 := by nlinarith [Nat.mul_le_mul_left c (show 1≤c^2 by exact Nat.one_le_pow _ _ (by omega))]
    dsimp [x]
    nlinarith only [h,cc]
  have cx : c≤x := by have := Nat.le_self_pow (by decide : 3≠0) c; omega
  have xp : 64 ≤ x := by exact hz.trans (zv.trans (Nat.le_self_pow (by decide) v))
  have geom := paired_forms x c cx
  change p+c^3=_ ∧ q+1=(d+1)*(d*A+2) ∧ p.Coprime q at geom
  have pp := geom.1
  have csq : c^2≤x^2 := Nat.pow_le_pow_left cx 2
  have cmul := Nat.mul_le_mul_right x cx
  have pcap : p+2 ≤ 2*x^3 := by
    nlinarith only [pp,csq,cmul,Nat.mul_le_mul_left (x^2) xp,Nat.zero_le (c^3),Nat.one_le_pow 2 x (by omega)]
  have dcap : d≤x := Nat.sub_le .. 
  have sqscale : x^4 = v^16 := by dsimp [x]; ring
  have pqcap : q < 2*x^4 := by
    have h := Nat.mul_le_mul dcap (show p+1≤p+1 from le_rfl)
    have h' := Nat.mul_le_mul_left x pcap
    dsimp [q]
    nlinarith only [h,h',xp]
  have dq : 0<d := by
    dsimp [d]
    have cc : 2≤c^3 := by nlinarith [Nat.le_self_pow (by decide : 3≠0) c]
    omega
  have xl : z≤x := zv.trans (Nat.le_self_pow (by decide) v)
  have qlo : z<q := by
    have Apos : x≤A := by dsimp [A]; nlinarith [Nat.le_self_pow (by decide : 2≠0) x]
    have pbig : A<p := by dsimp [p]; nlinarith only [Nat.mul_le_mul_right A (show 1≤d+1 by omega)]
    dsimp [q]; nlinarith only [Nat.mul_le_mul_right (p+1) dq,Apos,pbig,xl]
  have xv : (x : ZMod v)=0 := by simp [x]
  have cv : (c : ZMod v)=1 := by simp [c]
  have dv : (d : ZMod v) = -1 := by rw [show (d:ZMod v)=(x:ZMod v)-c from Nat.cast_sub cx,xv,cv]; simp
  have pv : (p : ZMod v)=1 := by simp [p,dv]
  have qv : (q : ZMod v)= -1 := by push_cast [q]; rw [dv,pv]; ring
  refine ⟨cpos,cb,cx,pp,?_,sqscale ▸ pqcap,qlo,pv,qv⟩
  rw [←sqscale]
  have h := Nat.pow_le_pow_right (n:=x) (by omega) (show 3≤4 by decide)
  omega
lemma scale_eq (s : ℕ) : ((2^(s+6):ℕ)^3)^4=2^(12*(s+6)) := by
  rw [←pow_mul,←pow_mul]
  congr 1
  omega

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.H2 := by
  classical
  intro supply marginals correlation J
  obtain ⟨C,B,mar⟩ := marginals
  obtain ⟨D,both⟩ := correlation
  obtain ⟨t,big,overlap⟩ := both (max B J)
  let a := 2^t
  let s := 20000*a+16
  let z := 2^(s+6)
  let v := z^3
  let x := v^4
  let c (i : ℕ) := 1+v*(i+1)
  let p (i : ℕ) := (x-c i+1)*(x^2+x*c i+(c i)^2)+1
  let q (i : ℕ) := (x-c i)*(p i+1)+1
  let T := (range (z/4)).filter fun i => 2^a<(p i).minFac ∧ 2^a<(q i).minFac
  let P := T.filter fun i => (p i).Prime
  let Q := T.filter fun i => (q i).Prime
  let Both := T.filter fun i => (p i).Prime ∧ (q i).Prime
  have many : 2^(17000*a) ≤ T.card := supply t
  obtain ⟨pl,qr⟩ := mar t (le_trans (le_max_left _ _) big)
  change P.card*Q.card≤D*(T.card*Both.card) at overlap
  have count := quantitative (c:=C) (d:=D) (Nat.two_pow_pos _) many pl qr overlap
  have bpos : 0<Both.card := by
    by_contra! eqn
    rw [show Both.card=0 by omega,mul_zero] at count
    exact (Nat.two_pow_pos _).not_ge count
  obtain ⟨i,h⟩ := card_pos.mp bpos
  obtain ⟨hT,pp,qp⟩ := mem_filter.mp h
  have iw := mem_range.mp (mem_filter.mp hT).1
  have hz : 64≤z := Nat.pow_le_pow_right (n:=2) (by decide) (show 6 ≤ s+6 by omega)
  have g := window_geometry (t:=i+1) hz (by omega) (by omega)
  have cmin : 2≤c i := g.1
  have cmax : (c i)^3+c i≤x+1 := g.2.1
  have eqn : p i+(c i)^3=x^3+x^2+c i*x+(c i)^2+1 := g.2.2.2.1
  have xx : x=2^(12*(s+6)) := scale_eq s
  have jt := (le_max_right B J).trans big
  have ta : t≤a := (show t<2^t from Nat.lt_two_pow_self).le
  have sm : J≤12*(s+6) := by dsimp only [s]; omega
  refine ⟨12*(s+6),c i,p i,q i,sm,by omega,pp,qp,Or.inr ?_⟩
  rw [←xx]
  exact ⟨cmin,cmax,eqn,rfl⟩
end OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2_H2_R2
