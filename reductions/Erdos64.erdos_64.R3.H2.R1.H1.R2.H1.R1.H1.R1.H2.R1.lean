import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-!
Cubic bipartite Erdős–Gyárfás graphs. The directed-edge trace at length
sixteen either reveals a small pair of cycles or forces a lower bound of
266 vertices and two exact integral adjacency moments. In particular a
cubic bipartite graph of girth at least ten on fewer than 266 vertices
contains a simple sixteen-cycle. The trace proof uses the Dickson recurrence
and an integer squared-norm bound on each color class. More generally,
if the girth exceeds even t ≥ 4 and the order is below 2^t + 10, the
graph contains a simple cycle of length exactly 2t.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1
open SimpleGraph Matrix Polynomial Finset

/-- A hexagon and a decagon meeting at a vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x, G.degree x=3) → (∃ c : V → Bool, ∀ x y, G.Adj x y → c x≠c y) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) →
    ∀ (a : Fin 6 ↪ V) (b : Fin 10 ↪ V), a 0=b 0 →
    (∀ i, G.Adj (a i) (a (i+1))) → (∀ i, G.Adj (b i) (b (i+1))) →
    ∃ k : ℕ, 5≤k ∧ cycleGraph (2^k) ⊑ G

/-- A two-edge connector external to the two incident cycle edges at either end. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x, G.degree x=3) → (∃ c : V → Bool, ∀ x y, G.Adj x y → c x≠c y) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) →
    ∀ (a b : Fin 6 ↪ V) (z : V), (∀ i, G.Adj (a i) (a (i+1))) →
    (∀ i, G.Adj (b i) (b (i+1))) → G.Adj (a 0) z → G.Adj z (b 0) → a 0≠b 0 →
    z≠a 1 → z≠a 5 → z≠b 1 → z≠b 5 →
    ∃ k : ℕ, 5≤k ∧ cycleGraph (2^k) ⊑ G

/-- The remaining large-order moment problem for a bipartite cubic adjacency matrix. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x, G.degree x=3) → (∃ c : V → Bool, ∀ x y, G.Adj x y → c x≠c y) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) →
    266 ≤ Fintype.card V →
    (∀ j : ℕ, 4 ≤ j → (∀ m : ℕ, 3 ≤ m → m ≤ 2^j → ¬ cycleGraph m ⊑ G) →
      2^(2^j)+10 ≤ Fintype.card V) →
    let A := G.adjMatrix ℤ
    let K := ((A^2-4)^2-8)^2-32
    K.trace = -(Fintype.card V : ℤ) → (K^2).trace = 511*(Fintype.card V : ℤ) →
    ∃ k : ℕ, 5≤k ∧ cycleGraph (2^k) ⊑ G


theorem dart_identities {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : ∀ v, G.degree v = 3)
    (tailM : Matrix G.Dart V ℤ)
    (headM : Matrix G.Dart V ℤ)
    (revM : Matrix G.Dart G.Dart ℤ)
    (nbM : Matrix G.Dart G.Dart ℤ)
    (spectailM : ∀ (d : G.Dart) (x : V), tailM d x = if d.fst=x then 1 else 0)
    (specheadM : ∀ (d : G.Dart) (x : V), headM d x = if d.snd=x then 1 else 0)
    (specrevM : ∀ d e : G.Dart, revM d e = if d.symm=e then 1 else 0)
    (specnbM : ∀ d e : G.Dart, nbM d e = if d.snd=e.fst ∧ d.fst≠e.snd then 1 else 0)
    :
    nbM = headM * tailM.transpose - revM ∧ revM * revM = 1 ∧ revM * tailM = headM ∧ revM * headM = tailM ∧
    revM.transpose = revM ∧ tailM.transpose * tailM = 3 ∧ tailM.transpose * headM = G.adjMatrix ℤ := by
  classical
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · ext d e
    have h : d.symm = e ↔ d.snd = e.fst ∧ d.fst = e.snd := by
      constructor
      · rintro rfl
        exact ⟨rfl,rfl⟩
      · rintro ⟨h,k⟩
        exact Dart.ext _ _ (Prod.ext h k)
    simp only [specnbM, Matrix.sub_apply, Matrix.mul_apply, specheadM, spectailM, Matrix.transpose_apply,specrevM,h,ite_mul,one_mul,zero_mul]
    simp only [Finset.sum_ite_eq,mem_univ,if_true]
    split_ifs <;> grind
  · ext d e
    simp only [specrevM,Matrix.mul_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true,Dart.symm_symm]
  · ext d x
    simp only [specrevM,spectailM,specheadM,Matrix.mul_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true]
    rfl
  · ext d x
    simp only [specrevM,spectailM,specheadM,Matrix.mul_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,if_true]
    rfl
  · ext d e
    have h : e.symm=d ↔ d.symm=e := ⟨fun eq => eq ▸ (Dart.symm_symm _), fun eq => eq ▸ (Dart.symm_symm _)⟩
    simp [specrevM,h]
  · ext x y
    by_cases eq : x=y
    · subst y
      simp only [Matrix.mul_apply,Matrix.transpose_apply,spectailM]
      have same (p : Prop) [Decidable p] : (if p then (1:ℤ) else 0)*(if p then 1 else 0) = (if p then 1 else 0) := by split <;> decide
      simp only [same]
      simp [G.dart_fst_fiber_card_eq_degree,reg,Matrix.ofNat_apply]
    · have zero (d : G.Dart) : (if d.fst=x then (1:ℤ) else 0)*(if d.fst=y then 1 else 0)=0 := by
        split_ifs <;> simp_all
      simp [Matrix.mul_apply,Matrix.transpose_apply,spectailM,zero,Matrix.ofNat_apply,eq]
  · ext x y
    simp only [Matrix.mul_apply,Matrix.transpose_apply,spectailM,specheadM,adjMatrix_apply]
    by_cases h : G.Adj x y
    · let a : G.Dart := ⟨(x,y),h⟩
      rw [Finset.sum_eq_single a]
      · simp [a,h]
      · intro b _ ne
        have : ¬ (b.fst=x ∧ b.snd=y) := fun z => ne (Dart.ext _ _ (Prod.ext z.1 z.2))
        split_ifs <;> simp_all
      · simp
    · have zero (d : G.Dart) : (if d.fst=x then (1:ℤ) else 0)*(if d.snd=y then 1 else 0)=0 := by
        have hd := d.adj
        split_ifs <;> simp_all
      simp [zero,h]


theorem trace_formula {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (luc : ℕ → ℤ[X]) (l0 : luc 0=2) (l1 : luc 1=X)
    (lr : ∀ k, luc (k+2) = luc (k+1)*X-2*luc k)
    (T S : Matrix D V ℤ) (P B : Matrix D D ℤ) (A : Matrix V V ℤ)
    (hb : B=S*T.transpose-P) (pp : P*P=1) (pt : P*T=S) (ps : P*S=T)
    (ptp : P.transpose=P) (tt : T.transpose*T=3) (ts : T.transpose*S=A)
    (sym : A.transpose=A) (n : ℕ) :
    (B^(2*n)).trace = (Fintype.card D : ℤ) - 2*(Fintype.card V : ℤ) +
      (aeval A (luc (2*n))).trace := by
  have two : aeval A (2 : ℤ[X]) = 2 := map_ofNat _ 2
  have numb : (2:Matrix V V ℤ) = 1+1 := by norm_num
  have six : (6:Matrix V V ℤ) = 3+3 := by norm_num
  have three : (3:Matrix V V ℤ) = 1+1+1 := by norm_num
  have st : S.transpose*T=A := by simpa [sym] using (congrArg Matrix.transpose ts)
  have ss : S.transpose*S=3 := by
    calc
      _ = (P*T).transpose * S := by rw [pt]
      _ = _ := by rw [transpose_mul,ptp,Matrix.mul_assoc,ps,tt]
  have tp : T.transpose*P=S.transpose := by simpa [ptp] using congrArg Matrix.transpose pt
  have bs : B*S=S*A-T := by rw [hb,Matrix.sub_mul,Matrix.mul_assoc,ts,ps]
  have bt : B*T=2 • S := by
    rw [hb,Matrix.sub_mul,Matrix.mul_assoc,tt,pt,show (3:Matrix V V ℤ) = 3 • (1:Matrix V V ℤ) by norm_num,
      Matrix.mul_smul,Matrix.mul_one]
    abel
  let W := T.transpose*B-S.transpose
  have ws : W*S=A^2-6 := by
    dsimp [W]
    rw [Matrix.sub_mul,Matrix.mul_assoc,bs,Matrix.mul_sub,← Matrix.mul_assoc,ts,tt,ss]
    rw [six]
    noncomm_ring
  have wt : W*T=A := by
    dsimp [W]
    rw [Matrix.sub_mul,Matrix.mul_assoc,bt,Matrix.mul_smul,ts,st]
    abel
  let Z (k : ℕ) := W*(B^k*S)
  have zr (k : ℕ) : Z (k+2)=Z (k+1)*A-2 • Z k := by
    dsimp [Z]
    rw [pow_succ (B) (k+1),Matrix.mul_assoc _ B S,bs,Matrix.mul_sub,← Matrix.mul_assoc (B^(k+1)) S A,
      pow_succ B k,Matrix.mul_assoc _ B T,bt,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc]
  have poly (k : ℕ) : Z k=aeval A (luc (k+2)-luc k) := by
    induction k using Nat.twoStepInduction with
    | zero =>
      simp [Z,ws,lr,l0,l1,two]
      rw [six,three,numb]
      noncomm_ring
    | one =>
      simp only [Z,pow_one]
      simp only [bs,Matrix.mul_sub,← Matrix.mul_assoc W S A,ws,wt]
      simp [lr,l0,l1,two]
      rw [six,three,numb]
      noncomm_ring
    | more k h0 h1 =>
      rw [zr,h1,h0]
      have f : luc (k+2+2)-luc (k+2) =
          (luc (k+1+2)-luc (k+1))*X-2*(luc (k+2)-luc k) := by
        rw [show luc (k+2+2) = luc (k+1+2)*X-2*luc (k+2) from lr (k+2)]
        have := (show luc (k+2)=luc (k+1)*X-2*luc k from lr k)
        linear_combination -this
      rw [f]
      simp [two,numb,two_smul]
      noncomm_ring
  have step (k : ℕ) : (B^(k+2)).trace - (B^k).trace = (Z k).trace := by
    have iden : B^(k+2) = (B^(k+1)*S)*T.transpose-(B^k*S)*S.transpose+B^k := by
      calc
        B^(k+2) = B^(k+1)*(S*T.transpose-P) := by rw [← hb,pow_succ]
        _ = (B^(k+1)*S)*T.transpose-(B^k*B)*P := by simp only [Matrix.mul_sub,pow_succ B k,Matrix.mul_assoc]
        _ = _ := by
          rw [Matrix.mul_assoc (B^k) B P,hb,Matrix.sub_mul,pp,Matrix.mul_assoc S T.transpose P,tp,
            Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc]
          abel
    rw [iden,trace_add,trace_sub]
    dsimp [Z,W]
    rw [Matrix.sub_mul,trace_sub,Matrix.mul_assoc T.transpose B (B^k*S)]
    rw [← Matrix.mul_assoc B (B^k) S,← pow_succ',trace_mul_comm T.transpose,trace_mul_comm S.transpose]
    abel
  induction n with
  | zero =>
    simp [l0,two,numb,trace_add]
    ring
  | succ n ih =>
    rw [Nat.mul_succ]
    have h := step (2*n)
    rw [poly,map_sub,trace_sub,ih] at h
    linarith

theorem integral_row {V : Type*} [Fintype V] (K : Matrix V V ℤ) (x : V) (C : Finset V)
    (size : C.card ≤ 132) (row : ∑ y ∈ C, K x y = 260) :
    516 ≤ ∑ y, (K x y)^2 := by
  have point (z : ℤ) : 3*z-2 ≤ z^2 := by
    by_cases h : z≤1
    · nlinarith [mul_nonneg (by omega : 0 ≤ 1-z) (by omega : 0 ≤ 2-z)]
    · nlinarith [mul_nonneg (by omega : 0 ≤ z-1) (by omega : 0 ≤ z-2)]
  have h := sum_le_sum (s := C) (fun y _ => point (K x y))
  rw [sum_sub_distrib,← Finset.mul_sum,row] at h
  simp only [sum_const,nsmul_eq_mul] at h
  have sub : ∑ y ∈ C, (K x y)^2 ≤ ∑ y, (K x y)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => sq_nonneg _)
  omega

theorem color_blocks {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : ∀ x, G.degree x=3) (c : V → Bool) (proper : ∀ x y, G.Adj x y → c x≠c y) :
    let A := G.adjMatrix ℤ
    let K := ((A^2-4)^2-8)^2-32
    ∀ b : Bool, Fintype.card V = 2*(univ.filter (fun x => c x=b)).card ∧
      ∀ x, c x=b → ∑ y ∈ univ.filter (fun z => c z=b), (K+3) x y = 260 := by
  classical
  let A := G.adjMatrix ℤ
  let U := A^2-4
  let R := U^2-8
  let K := R^2-32
  let v (b : Bool) (x : V) : ℤ := if c x=b then 1 else 0
  have cross (b : Bool) : A *ᵥ v b = (3:ℤ) • v (!b) := by
    funext x
    have same (y : V) (mem : y ∈ G.neighborFinset x) : v b y = v (!b) x := by
      have h := proper x y ((G.mem_neighborFinset x y).mp mem)
      cases eq : c x <;> cases eq' : c y <;> cases b <;> simp_all [v]
    change (G.adjMatrix ℤ *ᵥ v b) x = _
    rw [adjMatrix_mulVec_apply,sum_congr rfl same]
    simp [reg]
  have row (b : Bool) : K *ᵥ v b = (257:ℤ) • v b := by
    have u : U *ᵥ v b = (5:ℤ) • v b := by
      simp only [U,sub_mulVec,pow_two,← mulVec_mulVec,cross,mulVec_smul,Bool.not_not,ofNat_mulVec,smul_smul]
      ext x
      simp
      ring
    have r : R *ᵥ v b = (17:ℤ) • v b := by
      simp only [R,sub_mulVec,pow_two,← mulVec_mulVec,u,mulVec_smul,ofNat_mulVec,smul_smul]
      ext x
      simp
      ring
    simp only [K,sub_mulVec,pow_two,← mulVec_mulVec,r,mulVec_smul,ofNat_mulVec,smul_smul]
    ext x
    simp
    ring
  let C (b : Bool) := univ.filter (fun x => c x=b)

  have crossSum (b : Bool) : ∑ x, (A *ᵥ v b) x = 3*∑ y, v b y := by
    simp only [Matrix.mulVec,dotProduct]
    rw [sum_comm,Finset.mul_sum]
    apply sum_congr rfl
    intro y _
    rw [← Finset.sum_mul]
    have col : ∑ x, A x y = 3 := by
      calc
        _ = ∑ x, A y x := sum_congr rfl (fun x _ => congrFun (congrFun (G.isSymm_adjMatrix (α := ℤ)).eq y) x)
        _ = _ := by simpa [A,dotProduct,reg] using G.adjMatrix_dotProduct (α := ℤ) y (fun _ => 1)
    rw [col]
  have equal (b : Bool) : (C (!b)).card = (C b).card := by
    have h := crossSum b
    rw [cross] at h
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum] at h
    simp [v,C] at h ⊢
    omega
  dsimp only
  intro b
  refine ⟨?_,?_⟩
  · have part := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => c x=b)
    have co : univ.filter (fun x => ¬ c x=b) = C (!b) := by
      ext x
      cases h : c x <;> cases b <;> simp [C,h]
    rw [co,card_univ,equal] at part
    change (C b).card+(C b).card=Fintype.card V at part
    change Fintype.card V = 2*(C b).card
    omega
  · intro x cx
    have h : (K+3) *ᵥ v b = (260:ℤ) • v b := by
      rw [add_mulVec,row,ofNat_mulVec]
      ext y
      simp
      ring
    have val := congrFun h x
    simpa [Matrix.mulVec,dotProduct,v,C,sum_filter,mul_ite,cx,K,R,U,A] using val

theorem moments {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : ∀ x, G.degree x=3) :
    let A := G.adjMatrix ℤ
    let K := ((A^2-4)^2-8)^2-32
    ((Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))^8).trace = (Fintype.card V : ℤ) + K.trace ∧
    ((Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))^16).trace = (K^2).trace - 511*(Fintype.card V : ℤ) := by
  let A := G.adjMatrix ℤ
  let F := dickson 1 (2:ℤ)
  let p : ℤ[X] := ((X^2-4)^2-8)^2-32
  have pol8 : F 8=p := by norm_num [F,p,dickson]; ring
  have pol16 : F 16=p^2-512 := by norm_num [F,p,dickson]; ring
  have recu (i : ℕ) : F (i+2)=F (i+1)*X-2*F i := by
    simp [F,dickson_add_two,mul_comm]
  obtain ⟨hb,pp,pt,ps,ptp,tt,ts⟩ := dart_identities G reg (Matrix.of (fun d x => if d.fst = x then 1 else 0)) (Matrix.of (fun d x => if d.snd = x then 1 else 0)) (Matrix.of (fun d e => if d.symm = e then 1 else 0)) (Matrix.of (fun d e => if d.snd=e.fst ∧ d.fst≠e.snd then 1 else 0)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have formula := trace_formula F (by norm_num [F]) (by simp [F]) recu _ _ _ _ A hb pp pt ps ptp tt ts (G.isSymm_adjMatrix.eq)
  have nd : Fintype.card G.Dart = 3*Fintype.card V := by simp [G.dart_card_eq_sum_degrees,reg,Nat.mul_comm]
  have ev : aeval A p = ((A^2-4)^2-8)^2-32 := by
    simp only [p,map_sub,map_pow,aeval_X,map_ofNat]
  have v8 := formula 4
  have v16 := formula 8
  change ((Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))^8).trace = _ at v8
  change ((Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))^16).trace = _ at v16
  rw [show 2*4=8 by decide,pol8,ev,nd] at v8
  rw [show 2*8=16 by decide,pol16,map_sub,map_pow,ev,map_ofNat,trace_sub,nd] at v16
  have tr512 : (512 : Matrix V V ℤ).trace = 512*(Fintype.card V : ℤ) := by
    rw [show (512:Matrix V V ℤ) = (512:ℤ) • (1 : Matrix V V ℤ) by norm_num,trace_smul,trace_one]
    rfl
  rw [tr512] at v16
  push_cast at v8 v16
  dsimp only
  change _ = _ + (((A^2-4)^2-8)^2-32).trace ∧ _ = ((((A^2-4)^2-8)^2-32)^2).trace-_
  constructor <;> linarith

theorem integral_order {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (reg : ∀ x, G.degree x=3) (c : V → Bool)
    (proper : ∀ x y, G.Adj x y → c x≠c y)
    (h8 : ((Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))^8).trace=0) (h16 : ((Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))^16).trace=0) : 266 ≤ Fintype.card V := by
  classical
  by_contra! small
  let A := G.adjMatrix ℤ
  let K := ((A^2-4)^2-8)^2-32
  let L := K+3
  have ident : L^2=K^2+6 • K+9 := by
    dsimp [L]
    rw [show (3 : Matrix V V ℤ) = 1+1+1 by norm_num,
      show (9 : Matrix V V ℤ) = 1+1+1+1+1+1+1+1+1 by norm_num]
    noncomm_ring
  obtain ⟨e8,e16⟩ := moments G reg
  change _ = _ + K.trace at e8
  change _ = (K^2).trace - _ at e16
  have tr9 : (9: Matrix V V ℤ).trace = 9*(Fintype.card V : ℤ) := by
    rw [show (9:Matrix V V ℤ) = (9:ℤ) • (1 : Matrix V V ℤ) by norm_num,trace_smul,trace_one]
    rfl
  have val : (L^2).trace=514*(Fintype.card V:ℤ) := by
    rw [ident,trace_add,trace_add,trace_smul,tr9]
    norm_num [nsmul_eq_mul]
    linarith
  have sym : L.transpose=L := by simp [L,K,A,transpose_add,transpose_sub,transpose_pow,G.isSymm_adjMatrix.eq]
  have sums (x : V) : 516 ≤ ∑ y, (L x y)^2 := by
    obtain ⟨size,row⟩ := color_blocks G reg c proper (c x)
    apply integral_row L x _ (by omega) (row x rfl)
  have lower := sum_le_sum (s := (univ:Finset V)) (fun x _ => sums x)
  have grams : (L^2).trace=∑ x, ∑ y, (L x y)^2 := by
    apply sum_congr rfl
    intro x _
    change (L^2) x x = _
    rw [pow_two,Matrix.mul_apply]
    apply sum_congr rfl
    intro y _
    have sy : L y x=L x y := congrFun (congrFun sym x) y
    rw [sy,pow_two]
  simp only [sum_const,card_univ,nsmul_eq_mul,← grams,val] at lower
  have pos := Fintype.card_pos (α := V)
  omega

theorem dickson_double_two (n : ℕ) : dickson 1 (2:ℤ) (2*n) =
    (dickson 1 (2:ℤ) n)^2-2*(2:ℤ[X])^n := by
  let M : Matrix (Fin 2) (Fin 2) ℤ[X] := !![X,-2;1,0]
  have detM : M.det=2 := by simp [M,det_fin_two]
  have quad : M^2=(X : ℤ[X]) • M-(2 : ℤ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℤ[X]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have tr (k : ℕ) : (M^k).trace=dickson 1 (2:ℤ) k := by
    induction k using Nat.twoStepInduction with
    | zero => norm_num
    | one => simp [M,Matrix.trace,Matrix.diag,Fin.sum_univ_two]
    | more k h h' =>
      rw [pow_add,quad,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,← pow_succ,
        trace_sub,trace_smul,trace_smul,h,h',dickson_add_two]
      simp
  have sq (J : Matrix (Fin 2) (Fin 2) ℤ[X]) : (J^2).trace=J.trace^2-2*J.det := by
    simp [Matrix.trace,Matrix.diag,pow_two,Matrix.mul_apply,Fin.sum_univ_two,det_fin_two]
    ring
  rw [← tr,← tr, Nat.mul_comm 2 n,pow_mul,sq,det_pow,detM]

theorem even_moments {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : ∀ x, G.degree x=3) (n : ℕ) (ev : Even n) :
    let A := G.adjMatrix ℤ
    let K := aeval A (dickson 1 (2:ℤ) n)
    ((Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))^n).trace = (Fintype.card V : ℤ)+K.trace ∧
    ((Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))^(2*n)).trace = (K^2).trace - (2*(2:ℤ)^n-1)*(Fintype.card V : ℤ) := by
  let A := G.adjMatrix ℤ
  let F := dickson 1 (2:ℤ)
  have recu (i : ℕ) : F (i+2)=F (i+1)*X-2*F i := by simp [F,dickson_add_two,mul_comm]
  obtain ⟨hb,pp,pt,ps,ptp,tt,ts⟩ := dart_identities G reg (Matrix.of (fun d x => if d.fst = x then 1 else 0)) (Matrix.of (fun d x => if d.snd = x then 1 else 0)) (Matrix.of (fun d e => if d.symm = e then 1 else 0)) (Matrix.of (fun d e => if d.snd=e.fst ∧ d.fst≠e.snd then 1 else 0)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have formula := trace_formula F (by norm_num [F]) (by simp [F]) recu _ _ _ _ A hb pp pt ps ptp tt ts (G.isSymm_adjMatrix.eq)
  have nd : Fintype.card G.Dart=3*Fintype.card V := by simp [G.dart_card_eq_sum_degrees,reg,Nat.mul_comm]
  obtain ⟨k,nk⟩ := ev
  have kn : 2*k=n := by omega
  have even := formula k
  rw [kn,nd] at even
  have twice := formula n
  change ((Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))^(2*n)).trace=_ + (aeval A (dickson 1 (2:ℤ) (2*n))).trace at twice
  rw [nd,dickson_double_two,map_sub,map_pow,map_mul,map_pow,map_ofNat,trace_sub] at twice
  have scal : (2*(2:Matrix V V ℤ)^n).trace=2*(2:ℤ)^n*(Fintype.card V : ℤ) := by
    have e : (2*(2:Matrix V V ℤ)^n)=(2*(2:ℤ)^n) • (1:Matrix V V ℤ) := by
      rw [zsmul_one]
      simp
    rw [e,trace_smul,trace_one]; rfl
  rw [scal] at twice
  dsimp only
  push_cast at even twice
  constructor
  · change _ = _ + (aeval A (F n)).trace
    linarith
  · change _ = ((aeval A (dickson 1 (2:ℤ) n))^2).trace-_
    linarith

theorem indicator_action {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : ∀ x, G.degree x=3) (c : V → Bool) (proper : ∀ x y, G.Adj x y → c x≠c y) :
    let A := G.adjMatrix ℤ
    let v := fun (b : Bool) (x : V) => if c x=b then (1:ℤ) else 0
    ∀ (n : ℕ) (b : Bool), (aeval A (dickson 1 (2:ℤ) n)) *ᵥ v b =
      ((2:ℤ)^n+1) • v (Bool.not^[n] b) := by
  let A := G.adjMatrix ℤ
  let v (b : Bool) (x : V) : ℤ := if c x=b then 1 else 0
  have cross (b : Bool) : A *ᵥ v b = (3:ℤ) • v (!b) := by
    funext x
    have same (y : V) (mem : y ∈ G.neighborFinset x) : v b y = v (!b) x := by
      have h := proper x y ((G.mem_neighborFinset x y).mp mem)
      cases eq : c x <;> cases eq' : c y <;> cases b <;> simp_all [v]
    change (G.adjMatrix ℤ *ᵥ v b) x = _
    rw [adjMatrix_mulVec_apply,sum_congr rfl same]
    simp [reg]
  change ∀ n b, (aeval A (dickson 1 (2:ℤ) n)) *ᵥ v b = _ • v _
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro b
    rw [show dickson 1 (2:ℤ) 0=2 by norm_num,map_ofNat,ofNat_mulVec]
    norm_num
  | one =>
    intro b
    simpa using cross b
  | more n h h' =>
    intro b
    rw [dickson_add_two,map_sub,map_mul,map_mul,aeval_X,aeval_C,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      h',h,mulVec_smul,cross]
    change _ - (2:Matrix V V ℤ) *ᵥ _ = _
    rw [ofNat_mulVec,Function.iterate_succ_apply' Bool.not (n+1),Function.iterate_succ_apply' Bool.not n,Bool.not_not]
    ext x
    simp [pow_succ]
    ring

theorem symmetric_aeval {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (sym : A.transpose=A) (p : ℤ[X]) : (aeval A p).transpose=aeval A p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [hf,hg,transpose_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,aeval_X_pow,transpose_mul,transpose_pow,sym]
    change A^n * (a:Matrix V V ℤ).transpose = (a:Matrix V V ℤ)*A^n
    rw [transpose_intCast]
    exact (Int.cast_commute a (A^n)).eq.symm

theorem two_trace_inequality {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (reg : ∀ x, G.degree x=3) (c : V → Bool)
    (proper : ∀ x y, G.Adj x y → c x≠c y) (t : ℕ) (ev : Even t) :
    (Fintype.card V : ℤ)*(2^t+10-(Fintype.card V:ℤ)) ≤
       ((Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))^(2*t)).trace+6*((Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))^t).trace := by
  let A := G.adjMatrix ℤ
  let K := aeval A (dickson 1 (2:ℤ) t)
  let L := K+3
  let v (b : Bool) (x : V) : ℤ := if c x=b then 1 else 0
  let C (b : Bool) := univ.filter (fun y => c y=b)
  have bsize (b : Bool) : (Fintype.card V : ℤ) = 2*((C b).card : ℤ) := by
    exact_mod_cast (color_blocks G reg c proper b).1
  have flip : Bool.not^[t] = id := by
    obtain ⟨k,hk⟩ := ev
    rw [hk,← two_mul,Function.iterate_mul]
    have twice : Bool.not^[2]=id := by funext b; cases b <;> rfl
    simp [twice]
  have row (b : Bool) (x : V) (hx : c x=b) : ∑ y ∈ C b, L x y = (2:ℤ)^t+4 := by
    have h := indicator_action G reg c proper t b
    change K *ᵥ v b = ((2:ℤ)^t+1) • v (Bool.not^[t] b) at h
    rw [flip] at h
    have val : L *ᵥ v b = ((2:ℤ)^t+4) • v b := by
      rw [show L=K+3 by rfl,add_mulVec,h,ofNat_mulVec]
      ext a
      simp
      ring
    simpa [Matrix.mulVec,dotProduct,v,C,sum_filter,mul_ite,hx] using congrFun val x
  have bound (x : V) : 3*((2:ℤ)^t+4)-(Fintype.card V : ℤ) ≤ ∑ y, (L x y)^2 := by
    have point (z : ℤ) : 3*z-2 ≤ z^2 := by
      by_cases h : z≤1
      · nlinarith [mul_nonneg (by omega : 0 ≤ 1-z) (by omega : 0 ≤ 2-z)]
      · nlinarith [mul_nonneg (by omega : 0 ≤ z-1) (by omega : 0 ≤ z-2)]
    have u := sum_le_sum (s := C (c x)) (fun y _ => point (L x y))
    rw [sum_sub_distrib,← Finset.mul_sum,row (c x) x rfl] at u
    simp only [sum_const,nsmul_eq_mul] at u
    have sub : ∑ y ∈ C (c x), (L x y)^2 ≤ ∑ y, (L x y)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => sq_nonneg _)
    linarith [bsize (c x)]
  have sym : L.transpose=L := by simp [L,K,transpose_add,symmetric_aeval A G.isSymm_adjMatrix.eq]
  have gram : (L^2).trace=∑ x, ∑ y, (L x y)^2 := by
    apply sum_congr rfl
    intro x _
    change (L^2) x x = _
    rw [pow_two,Matrix.mul_apply]
    apply sum_congr rfl
    intro y _
    have sy : L y x=L x y := congrFun (congrFun sym x) y
    rw [sy,pow_two]
  have ident : L^2=K^2+6 • K+9 := by
    dsimp [L]
    rw [show (3 : Matrix V V ℤ) = 1+1+1 by norm_num,
      show (9 : Matrix V V ℤ) = 1+1+1+1+1+1+1+1+1 by norm_num]
    noncomm_ring
  have tr9 : (9:Matrix V V ℤ).trace=9*(Fintype.card V : ℤ) := by
    rw [show (9:Matrix V V ℤ) = (9:ℤ) • (1 : Matrix V V ℤ) by norm_num,trace_smul,trace_one]; rfl
  have tot := sum_le_sum (s := (univ:Finset V)) (fun x _ => bound x)
  rw [← gram,ident,trace_add,trace_add,trace_smul,tr9] at tot
  simp only [sum_const,card_univ,nsmul_eq_mul] at tot
  obtain ⟨h1,h2⟩ := even_moments G reg t ev
  change _=_+K.trace at h1
  change _=(K^2).trace-_ at h2
  norm_num at tot
  rw [h1,h2]
  linarith only [tot]

theorem power_path {D : Type*} [Fintype D] [DecidableEq D] (B : Matrix D D ℤ)
    (n : ℕ) (a b : D) (hit : (B^n) a b ≠ 0) :
    ∃ w : ℕ → D, w 0=a ∧ w n=b ∧ ∀ i, i<n → B (w i) (w (i+1)) ≠ 0 := by
  induction n generalizing b with
  | zero =>
    have ab : a=b := by simpa [Matrix.one_apply] using hit
    exact ⟨fun _ => a,rfl,ab,by simp⟩
  | succ n ih =>
    have ex : ∃ c, (B^n) a c ≠ 0 ∧ B c b ≠ 0 := by
      by_contra! h
      apply hit
      rw [pow_succ,Matrix.mul_apply]
      exact sum_eq_zero fun c _ => by by_cases z : (B^n) a c=0 <;> simp_all
    obtain ⟨c,ac,cb⟩ := ex
    obtain ⟨w,wa,wc,hw⟩ := ih c ac
    refine ⟨fun i => if i≤n then w i else b,by simpa using wa,by simp,?_⟩
    intro i hi
    by_cases e : i=n
    · simpa [e,wc] using cb
    · simpa [show i≤n by omega,show i+1≤n by omega] using hw i (by omega)

theorem polygon_copy {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    (p : Fin k → V) (ein : Function.Injective p) (along : ∀ i, G.Adj (p i) (p (i+1))) :
    cycleGraph k ⊑ G := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨⟨⟨p,?_⟩,ein⟩⟩
  intro i j edge
  rcases cycleGraph_adj.mp edge with e | e
  · rw [sub_eq_iff_eq_add'.mp e]
    exact (along j).symm
  · rw [sub_eq_iff_eq_add'.mp e]
    exact along i

open Fin.NatCast

theorem segment_copy {V : Type*} (G : SimpleGraph V) (w : Fin 16 → V)
    (along : ∀ i, G.Adj (w i) (w (i+1))) {k : ℕ} (hk : 2≤k) (q : Fin 16)
    (close : w (q+(k : Fin 16))=w q) (short : ∀ (i : Fin 16) (d : ℕ), 0<d → d<k → w (i+(d : Fin 16))≠w i) :
    cycleGraph k ⊑ G := by
  let : NeZero k := ⟨by omega⟩
  let p (i : Fin k) := w (q+(i.val : Fin 16))
  apply polygon_copy G hk p
  · have ne (i j : Fin k) (ij : i<j) : p i ≠ p j := by
      have z := short (q+(i.val : Fin 16)) (j.val-i.val) (by omega) (by omega)
      have eq : q+(i.val : Fin 16)+((j.val-i.val : ℕ) : Fin 16) = q+(j.val : Fin 16) := by
        rw [add_assoc,← Nat.cast_add,show i.val+(j.val-i.val)=j.val by omega]
      rw [eq] at z
      exact Ne.symm z
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (ne _ _ h eq)
    · exact h
    · exact False.elim (ne _ _ h eq.symm)
  · intro i
    have e := along (q+(i.val : Fin 16))
    change G.Adj (w (q+(i.val : Fin 16))) (w (q+((i+1 : Fin k).val : Fin 16)))
    have one : (1 : Fin k).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega : 1 < k)
    have idx : (i+1 : Fin k).val=(i.val+1)%k := by rw [Fin.val_add,one]
    by_cases last : i.val+1=k
    · rw [idx,last,Nat.mod_self,Nat.cast_zero,add_zero,← close]
      have heq : (i.val : Fin 16)+1=(k : Fin 16) := by
        exact_mod_cast congrArg (fun t : ℕ => (t : Fin 16)) last
      simpa [add_assoc,heq] using e
    · rw [idx,Nat.mod_eq_of_lt (by omega),Nat.cast_add,Nat.cast_one,← add_assoc]
      exact e

theorem word_of_trace {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (hn : 2≤n) [NeZero n] (B : Matrix G.Dart G.Dart ℤ) (step : ∀ d e, B d e ≠ 0 → d.snd=e.fst ∧ d.fst≠e.snd)
    (h : (B^n).trace ≠ 0) :
    ∃ w : Fin n → V, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i ≠ w (i+1+1) := by
  obtain ⟨a,ha⟩ : ∃ a, (B^n) a a ≠ 0 := by
    by_contra! empty
    exact h (sum_eq_zero fun i _ => empty i)
  obtain ⟨p,start,stop,path⟩ := power_path B n a a ha
  have next (i : Fin n) : p (i.val+1) = p (i+1 : Fin n).val := by
    have one : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega : 1<n)
    have idx : (i+1 : Fin n).val=(i.val+1)%n := by rw [Fin.val_add,one]
    by_cases last : i.val+1=n
    · rw [idx,last,Nat.mod_self,stop,start]
    · congr 1
      rw [idx,Nat.mod_eq_of_lt (by omega)]
  have link (i : Fin n) := step _ _ (next i ▸ path i.val i.isLt)
  refine ⟨fun i => (p i.val).fst,fun i => ?_,fun i => ?_⟩
  · dsimp only
    rw [← (link i).1]
    exact (p i.val).adj
  · dsimp only
    rw [← (link (i+1)).1]
    exact (link i).2


theorem square_copy {V : Type*} (G : SimpleGraph V) {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a≠c) (bd : b≠d) : cycleGraph 4 ⊑ G := by
  let p : Fin 4 → V := ![a,b,c,d]
  apply polygon_copy G (by decide : 2≤4) p
  · have n1 := ab.ne
    have n2 := bc.ne
    have n3 := cd.ne
    have n4 := da.ne
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [p] at e; grind)
  · intro i
    fin_cases i <;> first | exact ab | exact bc | exact cd | exact da

open Fin.NatCast

theorem five_separate {V : Type*} (G : SimpleGraph V) (c : V → Bool)
    (proper : ∀ x y, G.Adj x y → c x≠c y) {n : ℕ} [NeZero n] (w : Fin n → V)
    (along : ∀ i, G.Adj (w i) (w (i+1))) (turn : ∀ i, w i ≠ w (i+1+1))
    (no4 : ¬ cycleGraph 4 ⊑ G) (i : Fin n) (d : ℕ) (hd : 0<d) (hl : d≤5) :
    w (i+(d : Fin n))≠w i := by
  have flip (j : Fin n) : c (w (j+1)) = !(c (w j)) := by
    have ne := proper _ _ (along j)
    cases a : c (w j) <;> cases b : c (w (j+1)) <;> simp_all
  have oddgap (t : ℕ) : c (w (i+((2*t+1:ℕ) : Fin n))) = !(c (w i)) := by
    induction t with
    | zero => simpa using flip i
    | succ t ih =>
      rw [show 2*(t+1)+1=2*t+1+1+1 by omega,Nat.cast_add,Nat.cast_add,
        Nat.cast_one,← add_assoc,← add_assoc,flip,flip,Bool.not_not,ih]
  intro eq
  by_cases odd : d%2=1
  · have gap := oddgap (d/2)
    rw [show 2*(d/2)+1=d by omega,eq] at gap
    cases h : c (w i) <;> simp [h] at gap
  rcases (show d=2 ∨ d=4 by omega) with rfl|rfl
  · apply turn i
    rw [show i+1+1=i+((2:ℕ):Fin n) by
      rw [add_assoc]; congr 1; simpa only [Nat.cast_one] using (Nat.cast_add (R := Fin n) 1 1).symm]
    simpa using eq.symm
  · have ret : w (i+1+1+1+1)=w i := by
      rw [show i+1+1+1+1=i+((4:ℕ):Fin n) by
        simp only [add_assoc]; congr 1
        change _ = (((1+(1+(1+1)) : ℕ)) : Fin n)
        rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one]]
      simpa using eq
    exact no4 (square_copy G (along i) (along (i+1)) (along (i+1+1)) (ret ▸ along (i+1+1+1))
      (turn i) (turn (i+1)))

theorem distance6 : ∀ i j : Fin 6, i≠j → ∃ t : Fin 6, 0<t.val ∧ (i+(t.val : Fin 6)=j ∨ j+(t.val : Fin 6)=i) := by decide

theorem distance8 : ∀ i j : Fin 8, i≠j → ∃ t : Fin 6, 0<t.val ∧ (i+(t.val : Fin 8)=j ∨ j+(t.val : Fin 8)=i) := by decide

theorem distance10 : ∀ i j : Fin 10, i≠j → ∃ t : Fin 6, 0<t.val ∧ (i+(t.val : Fin 10)=j ∨ j+(t.val : Fin 10)=i) := by decide

theorem short_injective {V : Type*} (G : SimpleGraph V) (c : V → Bool)
    (proper : ∀ x y, G.Adj x y → c x≠c y) {n : ℕ} [NeZero n] (hn : n=6 ∨ n=8 ∨ n=10)
    (w : Fin n → V) (along : ∀ i, G.Adj (w i) (w (i+1))) (turn : ∀ i, w i ≠ w (i+1+1))
    (no4 : ¬ cycleGraph 4 ⊑ G) : Function.Injective w := by
  have diff : ∀ i j : Fin n, i≠j → ∃ t : Fin 6, 0<t.val ∧
      (i+(t.val : Fin n)=j ∨ j+(t.val : Fin n)=i) := by
    rcases hn with rfl|rfl|rfl
    · exact distance6
    · exact distance8
    · exact distance10

  intro i j eq
  by_contra ne
  obtain ⟨t,ht,h|h⟩ := diff i j ne
  · exact five_separate G c proper w along turn no4 i t.val ht (by omega) (h ▸ eq.symm)
  · exact five_separate G c proper w along turn no4 j t.val ht (by omega) (h ▸ eq)

theorem slice_cycle {V : Type*} (G : SimpleGraph V) (c : V → Bool)
    (proper : ∀ x y, G.Adj x y → c x≠c y) (no4 : ¬ cycleGraph 4 ⊑ G)
    (f : ℕ → V) {k : ℕ} [NeZero k] (hk : k=6 ∨ k=8 ∨ k=10)
    (edge : ∀ i, i<k → G.Adj (f i) (f (i+1)))
    (turn : ∀ i, i+2≤k → f i ≠ f (i+2))
    (close : f k=f 0) (seam : f (k-1)≠f 1) :
    ∃ p : Fin k ↪ V, (∀ i, p i = f i.val) ∧ ∀ i, G.Adj (p i) (p (i+1)) := by
  have big : 3≤k := by omega
  have one : (1:Fin k).val=1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have idx (i : Fin k) : (i+1 : Fin k).val=(i.val+1)%k := by rw [Fin.val_add,one]
  let u (i : Fin k) := f i.val
  have edges (i : Fin k) : G.Adj (u i) (u (i+1)) := by
    have h := edge i.val i.isLt
    dsimp only [u]
    rw [idx]
    by_cases last : i.val+1=k
    · rw [last,Nat.mod_self]
      simpa only [last,close] using h
    · simpa only [Nat.mod_eq_of_lt (by omega : i.val+1<k)] using h
  have turns (i : Fin k) : u i ≠ u (i+1+1) := by
    dsimp only [u]
    rw [idx,idx,Nat.mod_add_mod]
    by_cases last : i.val+1=k
    · simpa only [last,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : 1<k),show i.val=k-1 by omega] using
        (show f i.val≠f ((i.val+1+1)%k) from by
          rw [last,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : 1<k),show i.val=k-1 by omega]; exact seam)
    · have h := turn i.val (by omega)
      by_cases prev : i.val+2=k
      · rw [show i.val+1+1=k by omega,Nat.mod_self]
        simpa only [prev,close] using h
      · simpa only [Nat.mod_eq_of_lt (by omega : i.val+1+1<k)] using h
  exact ⟨⟨u,short_injective G c proper hk u edges turns no4⟩,fun _ => rfl,edges⟩

theorem six_repeat {V : Type*} (G : SimpleGraph V) (c : V → Bool)
    (proper : ∀ x y, G.Adj x y → c x≠c y) (no4 : ¬ cycleGraph 4 ⊑ G)
    (no8 : ¬ cycleGraph 8 ⊑ G) (no16 : ¬ cycleGraph 16 ⊑ G) (w : Fin 16 → V)
    (along : ∀ i, G.Adj (w i) (w (i+1))) (turn : ∀ i, w i ≠ w (i+1+1)) :
    ∃ i, w (i+6)=w i := by
  by_contra! deny
  apply no16
  have flip (i : Fin 16) : c (w (i+1)) = !(c (w i)) := by
    have ne := proper _ _ (along i)
    cases a : c (w i) <;> cases b : c (w (i+1)) <;> simp_all
  have seven (i : Fin 16) : w (i+7)≠w i := by
    intro eq
    have h := congrArg c eq
    rw [show i+(7:Fin 16)=i+1+1+1+1+1+1+1 by abel] at h
    rw [flip,flip,flip,flip,flip,flip,flip] at h
    cases z : c (w i) <;> simp [z] at h
  have sep (d : ℕ) (pos : 0<d) (le : d<8) (i : Fin 16) : w (i+(d:Fin 16))≠w i := by
    by_cases small : d≤5
    · exact five_separate G c proper w along turn no4 i d pos small
    rcases (show d=6 ∨ d=7 by omega) with rfl|rfl
    · exact deny i
    · exact seven i
  have all (i : Fin 16) (d : ℕ) (pos : 0<d) (le : d≤8) : w (i+(d:Fin 16))≠w i := by
    by_cases lt : d<8
    · exact sep d pos lt i
    obtain rfl : d=8 := by omega
    exact fun e => no8 (segment_copy G w along (by decide : 2≤8) i e (fun j e ep ed => sep e ep ed j))
  apply polygon_copy G (by decide : 2≤16) w _ along
  intro i j eq
  by_contra ne
  have dist : ∀ i j : Fin 16, i≠j → ∃ t : Fin 9, 0<t.val ∧ (i+(t.val : Fin 16)=j ∨ j+(t.val : Fin 16)=i) := by decide
  obtain ⟨t,ht,h|h⟩ := dist i j ne
  · exact all i t.val ht (by omega) (h ▸ eq.symm)
  · exact all j t.val ht (by omega) (h ▸ eq)

theorem sixteen_support {V : Type*} (G : SimpleGraph V) (c : V → Bool)
    (proper : ∀ x y, G.Adj x y → c x≠c y) (no4 : ¬ cycleGraph 4 ⊑ G)
    (no8 : ¬ cycleGraph 8 ⊑ G) (no16 : ¬ cycleGraph 16 ⊑ G) (w : Fin 16 → V)
    (along : ∀ i, G.Adj (w i) (w (i+1))) (turn : ∀ i, w i ≠ w (i+1+1)) :
    (∃ (a : Fin 6 ↪ V) (b : Fin 10 ↪ V), a 0=b 0 ∧
      (∀ i, G.Adj (a i) (a (i+1))) ∧ ∀ i, G.Adj (b i) (b (i+1))) ∨
    (∃ (a b : Fin 6 ↪ V) (z : V), (∀ i, G.Adj (a i) (a (i+1))) ∧
      (∀ i, G.Adj (b i) (b (i+1))) ∧ G.Adj (a 0) z ∧ G.Adj z (b 0) ∧ a 0 ≠ b 0 ∧
      z≠a 1 ∧ z≠a 5 ∧ z≠b 1 ∧ z≠b 5) := by
  obtain ⟨q,close⟩ := six_repeat G c proper no4 no8 no16 w along turn
  let f (j : ℕ) := w (q+(j:Fin 16))
  have edge (j : ℕ) : G.Adj (f j) (f (j+1)) := by simpa [f,Nat.cast_add,add_assoc] using along (q+(j:Fin 16))
  have tr (j : ℕ) : f j≠f (j+2) := by simpa [f,Nat.cast_add,add_assoc] using turn (q+(j:Fin 16))
  have local4 (j : ℕ) : f j≠f (j+4) := by
    simpa [f,Nat.cast_add,add_assoc] using Ne.symm (five_separate G c proper w along turn no4 (q+(j:Fin 16)) 4 (by decide) (by decide))
  have wrap6 : f 6=f 0 := by simpa [f] using close
  have wrap16 : f 16=f 0 := by simp [f]
  have back : f 15≠f 1 := by
    have ht := tr 15
    have ret : f 17=f 1 := by simp [f]
    rwa [ret] at ht
  obtain ⟨a,al,ae⟩ := slice_cycle G c proper no4 f (Or.inl rfl : 6=6 ∨ 6=8 ∨ 6=10)
    (fun i _ => edge i) (fun i _ => tr i) wrap6 (local4 1).symm
  by_cases end10 : f 15≠f 7
  · obtain ⟨b,bl,be⟩ := slice_cycle G c proper no4 (fun j => f (6+j))
        (Or.inr (Or.inr rfl) : 10=6 ∨ 10=8 ∨ 10=10)
        (fun i _ => edge (6+i)) (fun i _ => tr (6+i)) (wrap16.trans wrap6.symm) end10
    exact Or.inl ⟨a,b,by rw [al,bl]; exact wrap6.symm,ae,be⟩
  have e15 : f 15=f 7 := not_ne_iff.mp end10
  have e14 : f 14=f 8 := by
    by_contra diff
    obtain ⟨b,_,be⟩ := slice_cycle G c proper no4 (fun j => f (7+j))
      (Or.inr (Or.inl rfl) : 8=6 ∨ 8=8 ∨ 8=10)
      (fun i _ => edge (7+i)) (fun i _ => tr (7+i)) e15 diff
    exact no8 (polygon_copy G (by decide : 2≤8) b b.injective be)
  obtain ⟨b,bl,be⟩ := slice_cycle G c proper no4 (fun j => f (8+j))
      (Or.inl rfl : 6=6 ∨ 6=8 ∨ 6=10)
      (fun i _ => edge (8+i)) (fun i _ => tr (8+i)) e14 (local4 9).symm
  refine Or.inr ⟨a,b,f 7,ae,be,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [al]; exact wrap6 ▸ edge 6
  · rw [bl]; exact edge 7
  · rw [al,bl]; exact wrap6 ▸ tr 6
  · rw [al]; exact e15 ▸ back
  · rw [al]; exact (tr 5).symm
  · rw [bl]; exact tr 7
  · rw [bl]; exact e15 ▸ (tr 13).symm

theorem general_segment_copy {V : Type*} (G : SimpleGraph V) {n : ℕ} [NeZero n] (w : Fin n → V)
    (along : ∀ i, G.Adj (w i) (w (i+1))) {k : ℕ} (hk : 2≤k) (q : Fin n)
    (close : w (q+(k : Fin n))=w q) (short : ∀ (i : Fin n) (d : ℕ), 0<d → d<k → w (i+(d : Fin n))≠w i) :
    cycleGraph k ⊑ G := by
  let : NeZero k := ⟨by omega⟩
  let p (i : Fin k) := w (q+(i.val : Fin n))
  apply polygon_copy G hk p
  · have ne (i j : Fin k) (ij : i<j) : p i ≠ p j := by
      have z := short (q+(i.val : Fin n)) (j.val-i.val) (by omega) (by omega)
      have eq : q+(i.val : Fin n)+((j.val-i.val : ℕ) : Fin n) = q+(j.val : Fin n) := by
        rw [add_assoc,← Nat.cast_add,show i.val+(j.val-i.val)=j.val by omega]
      rw [eq] at z
      exact Ne.symm z
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (ne _ _ h eq)
    · exact h
    · exact False.elim (ne _ _ h eq.symm)
  · intro i
    have e := along (q+(i.val : Fin n))
    change G.Adj (w (q+(i.val : Fin n))) (w (q+((i+1 : Fin k).val : Fin n)))
    have one : (1 : Fin k).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega : 1 < k)
    have idx : (i+1 : Fin k).val=(i.val+1)%k := by rw [Fin.val_add,one]
    by_cases last : i.val+1=k
    · rw [idx,last,Nat.mod_self,Nat.cast_zero,add_zero,← close]
      have heq : (i.val : Fin n)+1=(k : Fin n) := by
        exact_mod_cast congrArg (fun t : ℕ => (t : Fin n)) last
      simpa [add_assoc,heq] using e
    · rw [idx,Nat.mod_eq_of_lt (by omega),Nat.cast_add,Nat.cast_one,← add_assoc]
      exact e

theorem short_arc {V : Type*} {n : ℕ} [NeZero n] (w : Fin n → V)
    (dup : ¬ Function.Injective w) :
    ∃ d : ℕ, 0<d ∧ 2*d≤n ∧ ∃ i, w (i+(d:Fin n))=w i := by
  classical
  obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.mp dup
  have oneWay {i j : Fin n} (lt : i.val<j.val) (eq : w i=w j) :
      ∃ d : ℕ, 0<d ∧ 2*d≤n ∧ ∃ a, w (a+(d:Fin n))=w a := by
    let d := j.val-i.val
    have h : i+(d:Fin n)=j := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod,show i.val+d=j.val by dsimp [d]; omega,Nat.mod_eq_of_lt j.isLt]
    by_cases small : 2*d≤n
    · exact ⟨d,by dsimp [d]; omega,small,i,h ▸ eq.symm⟩
    · have g : j+((n-d:ℕ):Fin n)=i := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod,show j.val+(n-d)=i.val+n by dsimp [d]; omega,
          Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
      exact ⟨n-d,by dsimp [d]; omega,by omega,j,g ▸ eq⟩
  rcases lt_trichotomy i j with h|h|h
  · exact oneWay h eq
  · exact (ne h).elim
  · exact oneWay h eq.symm

theorem short_cycle_of_collision {V : Type*} (G : SimpleGraph V) {n : ℕ} [NeZero n]
    (w : Fin n → V) (along : ∀ i, G.Adj (w i) (w (i+1))) (turn : ∀ i, w i≠w (i+1+1))
    (dup : ¬ Function.Injective w) : ∃ d : ℕ, 3≤d ∧ 2*d≤n ∧ cycleGraph d ⊑ G := by
  classical
  obtain ⟨s,hs,ns,wit⟩ := short_arc w dup
  let P (d : ℕ) := 0<d ∧ ∃ i, w (i+(d:Fin n))=w i
  have ex : ∃ d, P d := ⟨s,hs,wit⟩
  let d := Nat.find ex
  obtain ⟨pos,i,close⟩ := Nat.find_spec ex
  have bound : d ≤ s := Nat.find_min' ex ⟨hs,wit⟩
  have minimal (j : Fin n) (t : ℕ) (hp : 0<t) (lt : t<d) : w (j+(t:Fin n)) ≠ w j :=
    fun h => (Nat.find_min ex lt) ⟨hp,j,h⟩
  have big : 3≤d := by
    change w (i+(d:Fin n))=w i at close
    change 0<d at pos
    by_contra! small
    rcases (show d=1 ∨ d=2 by omega) with e|e
    · rw [e,Nat.cast_one] at close
      exact (along i).ne close.symm
    · have two : i+1+1=i+((2:ℕ):Fin n) := by
        rw [add_assoc]; congr 1; simpa only [Nat.cast_one] using (Nat.cast_add (R := Fin n) 1 1).symm
      exact turn i (by rw [two,← e]; exact close.symm)
  exact ⟨d,big,by omega,general_segment_copy G w along (by omega : 2≤d) i close minimal⟩

theorem first_cycle {V : Type*} (G : SimpleGraph V) {n : ℕ} [NeZero n] (hn : 3≤n)
    (w : Fin n → V) (along : ∀ i, G.Adj (w i) (w (i+1))) (turn : ∀ i, w i≠w (i+1+1)) :
    cycleGraph n ⊑ G ∨ ∃ d : ℕ, 3≤d ∧ 2*d≤n ∧ cycleGraph d ⊑ G := by
  by_cases simple : Function.Injective w
  · exact Or.inl (polygon_copy G (by omega) w simple along)
  · exact Or.inr (short_cycle_of_collision G w along turn simple)

theorem cycle_at_scale {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (reg : ∀ x, G.degree x=3) (c : V → Bool)
    (proper : ∀ x y, G.Adj x y → c x≠c y) (t : ℕ) (ht : 3 ≤ t) (ev : Even t)
    (absent : ∀ m : ℕ, 3 ≤ m → m ≤ t → ¬ cycleGraph m ⊑ G)
    (small : Fintype.card V < 2^t+10) : cycleGraph (2*t) ⊑ G := by
  classical
  let B := (Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))
  have step (d e : G.Dart) (h : B d e ≠ 0) : d.snd=e.fst ∧ d.fst≠e.snd := by
    simpa [B] using h
  let : NeZero t := ⟨by omega⟩
  let : NeZero (2*t) := ⟨by omega⟩
  have zero : (B^t).trace=0 := by
    by_contra nz
    obtain ⟨w,along,turn⟩ := word_of_trace G t (by omega) B step nz
    rcases first_cycle G ht w along turn with full|⟨m,hm,hs,mc⟩
    · exact absent t ht le_rfl full
    · exact absent m hm (by omega) mc
  have bound := two_trace_inequality G reg c proper t ev
  change _ ≤ (B^(2*t)).trace+6*(B^t).trace at bound
  rw [zero,mul_zero,add_zero] at bound
  have cast : (Fintype.card V : ℤ) < (2:ℤ)^t+10 := by exact_mod_cast small
  have pos : (0:ℤ)<(Fintype.card V:ℤ)*((2:ℤ)^t+10-(Fintype.card V:ℤ)) :=
    mul_pos (by exact_mod_cast Fintype.card_pos) (by omega)
  obtain ⟨w,along,turn⟩ := word_of_trace G (2*t) (by omega) B step (ne_of_gt (lt_of_lt_of_le pos bound))
  rcases first_cycle G (by omega : 3 ≤ 2*t) w along turn with full|⟨m,hm,hs,mc⟩
  · exact full
  · exact (absent m hm (by omega) mc).elim


theorem traced_cases {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (reg : ∀ x, G.degree x=3) (c : V → Bool)
    (proper : ∀ x y, G.Adj x y → c x≠c y) (no4 : ¬ cycleGraph 4 ⊑ G)
    (no8 : ¬ cycleGraph 8 ⊑ G) :
    let B := (Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))
    (B^8).trace=0 ∧ ((B^16).trace=0 → 266 ≤ Fintype.card V) := by
  classical
  let B := (Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))
  have step (d e : G.Dart) (h : B d e ≠ 0) : d.snd=e.fst ∧ d.fst≠e.snd := by
    simpa [B] using h
  have z8 : (B^8).trace=0 := by
    by_contra ne
    obtain ⟨w,edges,turn⟩ := word_of_trace G 8 (by decide) B step ne
    exact no8 (polygon_copy G (by decide : 2≤8) w
      (short_injective G c proper (Or.inr (Or.inl rfl)) w edges turn no4) edges)
  exact ⟨z8,integral_order G reg c proper z8⟩

theorem sixteen_below_266 {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (reg : ∀ x, G.degree x=3) (c : V → Bool)
    (proper : ∀ x y, G.Adj x y → c x≠c y) (no4 : ¬ cycleGraph 4 ⊑ G)
    (no6 : ¬ cycleGraph 6 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) (small : Fintype.card V<266) :
    cycleGraph 16 ⊑ G := by
  classical
  let B := (Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))
  have step (d e : G.Dart) (h : B d e ≠ 0) : d.snd=e.fst ∧ d.fst≠e.snd := by simpa [B] using h
  have ne : (B^16).trace≠0 := fun h => (Nat.not_le_of_gt small) ((traced_cases G reg c proper no4 no8).2 h)
  obtain ⟨w,edges,turn⟩ := word_of_trace G 16 (by decide) B step ne
  by_contra neg
  rcases sixteen_support G c proper no4 no8 neg w edges turn with ⟨a,b,eq,ae,be⟩|⟨a,b,z,ae,be,_⟩
  all_goals exact no6 (polygon_copy G (by decide : 2≤6) a a.injective ae)

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  classical
  intro hexTen hexPair large V G _ _ _ _ _ free colored reg _
  obtain ⟨c,proper⟩ := colored
  have no4 : ¬ cycleGraph 4 ⊑ G := by
    rintro ⟨p⟩
    exact free (p 0) (p 1) (p 2) (p 3) (p.injective.ne (by decide)) (p.injective.ne (by decide))
      (p.toHom.map_adj (by decide)) (p.toHom.map_adj (by decide)) (p.toHom.map_adj (by decide)) (p.toHom.map_adj (by decide))
  have fromCopy (k : ℕ) (hk : 2≤k) (h : cycleGraph (2^k) ⊑ G) :
      ∃ (j : ℕ) (v : V) (w : G.Walk v v), 2≤j ∧ w.IsCycle ∧ w.length=2^j := by
    have big : 2<2^k := lt_of_lt_of_le (by decide : 2<2^2) (Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨v,w,hw,len⟩ := (cycleGraph_isContained_iff big).mp h
    exact ⟨k,v,w,hk,hw,len⟩
  by_cases eight : cycleGraph 8 ⊑ G
  · exact fromCopy 3 (by decide) eight
  by_cases sixteen : cycleGraph 16 ⊑ G
  · exact fromCopy 4 (by decide) sixteen
  let B := (Matrix.of (fun d e : G.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))
  have step (d e : G.Dart) (h : B d e ≠ 0) : d.snd=e.fst ∧ d.fst≠e.snd := by simpa [B] using h
  suffices res : ∃ k : ℕ, 5≤k ∧ cycleGraph (2^k) ⊑ G by
    obtain ⟨k,hk,copy⟩ := res
    exact fromCopy k (by omega) copy
  by_cases zero : (B^16).trace=0
  · obtain ⟨z8,lower⟩ := traced_cases G reg c proper no4 eight
    obtain ⟨eq8,eq16⟩ := moments G reg
    by_cases ready : ∃ k : ℕ, 5≤k ∧ cycleGraph (2^k) ⊑ G
    · exact ready
    apply large V G reg ⟨c,proper⟩ no4 eight sixteen (lower zero)
    · intro j hj absent
      by_contra! small
      have ev : Even ((2:ℕ)^j) := (by decide : Even (2:ℕ)).pow_of_ne_zero (by omega)
      have ht : 3 ≤ 2^j := le_trans (by decide : 3 ≤ 2^4) (Nat.pow_le_pow_right (by decide) hj)
      have full := cycle_at_scale G reg c proper (2^j) ht ev absent small
      exact ready ⟨j+1,by omega,by rw [Nat.pow_succ,Nat.mul_comm]; exact full⟩
    · linarith
    · linarith
  obtain ⟨w,edges,turn⟩ := word_of_trace G 16 (by decide) B step zero
  rcases sixteen_support G c proper no4 eight sixteen w edges turn with ⟨a,b,eq,ae,be⟩ | ⟨a,b,z,ae,be,az,zb,ne,z1,z5,u1,u5⟩
  · exact hexTen V G reg ⟨c,proper⟩ no4 eight sixteen a b eq ae be
  · exact hexPair V G reg ⟨c,proper⟩ no4 eight sixteen a b z ae be az zb ne z1 z5 u1 u5

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1
