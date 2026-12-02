import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2
import Mathlib

/-!
For every nonempty finite graph of minimum degree three and every even t ≥ 4,
12|V| < 2^t+10 forces a cyclically nonbacktracking walk of length t or 2t.
If the girth exceeds t, that walk yields a simple cycle of length exactly 2t.
The proof selects three neighbors per vertex, takes a bipartite double cover,
and constructs a cubic graph on darts by three involutions. Its projection
is injective on the neighbors of each dart. A two-trace inequality on the lift
bounds the first dyadic walk. Every shorter dyadic return in a shortest such
walk retraces its first edge at its end. The two remaining problems concern
these forced returns or their absence, in the square-free irregular branch.
A first return of length eight encloses a triangle or a marked hexagon.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H1_R1
open SimpleGraph Matrix Polynomial Finset

/-- Shortest dyadic witness without any proper dyadic return. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (¬ cycleGraph 4 ⊑ G) → 2*Fintype.card V < 3*(univ.filter (fun x => G.degree x=3)).card →
    ∀ (k : ℕ) (u : ℕ → V), 3 ≤ k →
    (∀ j : ℕ, 2 ≤ j → 12*Fintype.card V < 2^(2^j)+10 → k ≤ j+1) →
    (∀ a, u (a+2^k)=u a) → (∀ a, G.Adj (u a) (u (a+1))) → (∀ a, u a≠u (a+2)) →
    (∃ d : ℕ, 3 ≤ d ∧ 2*d < 2^k ∧ (∀ r : ℕ, d≠2^r) ∧ cycleGraph d ⊑ G) →
    (∀ j : ℕ, 2 ≤ j → j < k → ∀ a, u (a+2^j)≠u a) →
    ∃ s : ℕ, 2 ≤ s ∧ cycleGraph (2^s) ⊑ G

/-- A least proper dyadic return. Its first and last internal vertices coincide. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (¬ cycleGraph 4 ⊑ G) → 2*Fintype.card V < 3*(univ.filter (fun x => G.degree x=3)).card →
    ∀ (k : ℕ) (u : ℕ → V), 3 ≤ k →
    (∀ j : ℕ, 2 ≤ j → 12*Fintype.card V < 2^(2^j)+10 → k ≤ j+1) →
    (∀ a, u (a+2^k)=u a) → (∀ a, G.Adj (u a) (u (a+1))) → (∀ a, u a≠u (a+2)) →
    (∃ d : ℕ, 3 ≤ d ∧ 2*d < 2^k ∧ (∀ r : ℕ, d≠2^r) ∧ cycleGraph d ⊑ G) →
    (∀ j : ℕ, 2 ≤ j → j < k → ∀ a, u (a+2^j)=u a → u (a+(2^j-1))=u (a+1)) →
    ∀ (j a : ℕ), 3 ≤ j → j < k → u (a+2^j)=u a → u (a+(2^j-1))=u (a+1) →
    (j=3 → cycleGraph 3 ⊑ G ∨
      ∃ p : Fin 6 ↪ V, (∀ i, p i=u (a+1+i.val)) ∧ (∀ i, G.Adj (p i) (p (i+1))) ∧
        G.Adj (u a) (p 0) ∧ u a≠p 1 ∧ u a≠p 5) →
    (∀ i : ℕ, 2 ≤ i → i < j → ∀ b, u (b+2^i)≠u b) →
    ∃ s : ℕ, 2 ≤ s ∧ cycleGraph (2^s) ⊑ G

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

theorem color_blocks {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : ∀ x, G.degree x=3) (c : V → Bool) (proper : ∀ x y, G.Adj x y → c x≠c y) :
    ∀ b : Bool, Fintype.card V = 2*(univ.filter (fun x => c x=b)).card := by
  classical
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
  intro b
  have part := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => c x=b)
  have co : univ.filter (fun x => ¬ c x=b) = C (!b) := by
    ext x
    cases h : c x <;> cases b <;> simp [C,h]
  rw [co,card_univ,equal] at part
  change (C b).card+(C b).card=Fintype.card V at part
  change Fintype.card V = 2*(C b).card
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
    exact_mod_cast color_blocks G reg c proper b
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

theorem exists_cubic_lift {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (low : ∀ x, 3 ≤ G.degree x) :
    ∃ L : SimpleGraph G.Dart, ∃ _de : DecidableRel L.Adj,
      (∀ a, L.degree a=3) ∧ (∀ {a b : G.Dart}, L.Adj a b → G.Adj a.fst b.fst) ∧
      ∀ {a b c : G.Dart}, L.Adj a b → L.Adj a c → b.fst=c.fst → b=c := by
  classical

  let portPerm (v : V) (i : Fin 3) :
      Equiv.Perm (G.neighborSet v) := by
    let d := G.degree v
    let : NeZero d := ⟨by have := low v; dsimp [d]; omega⟩
    let e := Fintype.equivFinOfCardEq (G.card_neighborSet_eq_degree v)
    let k : Fin d := ⟨i.val,lt_of_lt_of_le i.isLt (low v)⟩
    exact (e.trans (Equiv.addRight k)).trans e.symm

  have distinct_ports (v : V) (w : G.neighborSet v) :
      Function.Injective (fun i : Fin 3 => portPerm v i w) := by
    intro i j eq
    let e := Fintype.equivFinOfCardEq (G.card_neighborSet_eq_degree v)
    let : NeZero (G.degree v) := ⟨by have := low v; omega⟩
    have h := congrArg e eq
    simp [portPerm,e] at h
    exact Fin.ext h


  let shiftDart (i : Fin 3) : Equiv.Perm G.Dart := {
    toFun a := ⟨(a.fst,portPerm a.fst i ⟨a.snd,a.adj⟩),(portPerm a.fst i ⟨a.snd,a.adj⟩).property⟩
    invFun a := ⟨(a.fst,(portPerm a.fst i).symm ⟨a.snd,a.adj⟩),((portPerm a.fst i).symm ⟨a.snd,a.adj⟩).property⟩
    left_inv a := by
      apply Dart.ext _ _
      refine Prod.ext ?_ ?_
      · rfl
      exact congrArg Subtype.val ((portPerm a.fst i).symm_apply_apply ⟨a.snd,a.adj⟩)
    right_inv a := by
      apply Dart.ext _ _
      refine Prod.ext ?_ ?_
      · rfl
      exact congrArg Subtype.val ((portPerm a.fst i).apply_symm_apply ⟨a.snd,a.adj⟩)

    }

  let mate (i : Fin 3) (a : G.Dart) : G.Dart :=
    (shiftDart i).symm ((shiftDart i a).symm)

  have mate_invol (i : Fin 3) (a : G.Dart) :
      mate i (mate i a)=a := by simp [mate]

  have mate_adj (i : Fin 3) (a : G.Dart) :
      G.Adj a.fst (mate i a).fst :=
    (portPerm a.fst i ⟨a.snd,a.adj⟩).property

  have projected_mates (a : G.Dart) :
      Function.Injective (fun i : Fin 3 => (mate i a).fst) := by
    intro i j eq
    exact distinct_ports a.fst ⟨a.snd,a.adj⟩ (Subtype.ext eq)


  let dartLift : SimpleGraph G.Dart := {
    Adj a b := ∃ i : Fin 3, mate i a=b
    symm.symm := by rintro a _ ⟨i,rfl⟩; exact ⟨i,mate_invol i a⟩
    loopless := ⟨by rintro a ⟨i,h⟩; exact (mate_adj i a).ne (congrArg (fun z : G.Dart => z.fst) h.symm)⟩

    }

  have lift_cubic (a : G.Dart) :
      Fintype.card ((dartLift).neighborSet a)=3 := by
    classical
    let F (i : Fin 3) : (dartLift).neighborSet a := ⟨mate i a,i,rfl⟩
    have inj : Function.Injective F := by
      intro i j eq
      exact projected_mates a (congrArg (fun z : (dartLift).neighborSet a => z.val.fst) eq)
    have sur : Function.Surjective F := by
      rintro ⟨b,i,rfl⟩
      exact ⟨i,rfl⟩
    simpa using (Fintype.card_congr (Equiv.ofBijective F ⟨inj,sur⟩)).symm

  have lift_local {a b c : G.Dart}
      (h : (dartLift).Adj a b) (h' : (dartLift).Adj a c)
      (eq : b.fst=c.fst) : b=c := by
    obtain ⟨i,rfl⟩ := h
    obtain ⟨j,rfl⟩ := h'
    exact congrArg (fun k => mate k a) (projected_mates a eq)
  refine ⟨dartLift,inferInstanceAs (DecidableRel dartLift.Adj),?_,?_,fun h h' eq => lift_local h h' eq⟩
  · intro a
    rw [← dartLift.card_neighborSet_eq_degree]
    exact lift_cubic a
  · rintro a _ ⟨i,rfl⟩
    exact mate_adj i a

theorem sparse_spanning {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (low : ∀ v, 3 ≤ G.degree v) :
    ∃ H : SimpleGraph V, ∃ _de : DecidableRel H.Adj, H ≤ G ∧
      (∀ v, 3 ≤ H.degree v) ∧ H.edgeFinset.card ≤ 3*Fintype.card V := by
  classical
  have ex (x : V) : Nonempty (Fin 3 ↪ G.neighborSet x) := Function.Embedding.nonempty_of_card_le
    (by simpa [G.card_neighborSet_eq_degree] using low x)
  let e (x : V) := Classical.choice (ex x)
  let edge (a : V × Fin 3) : Sym2 V := s(a.1,(e a.1 a.2).val)
  let S := univ.image edge
  set H := fromEdgeSet (S : Set (Sym2 V)) with hH
  generalize eq : H = K
  have hk : K = fromEdgeSet (S : Set (Sym2 V)) := eq.symm.trans hH
  clear_value H
  let de : DecidableRel K.Adj := Classical.decRel _
  refine ⟨K,de,?_,?_,?_⟩
  · rw [hk]
    apply G.fromEdgeSet_le.mpr
    rintro z ⟨mem,_⟩
    obtain ⟨⟨a,i⟩,_,rfl⟩ := mem_image.mp (show z∈S from mem)
    exact (e a i).property
  · intro a
    have pick (i : Fin 3) : K.Adj a (e a i).val := by
      rw [hk,fromEdgeSet_adj]
      exact ⟨mem_image.mpr ⟨(a,i),mem_univ _,rfl⟩,(e a i).property.ne⟩
    let f (i : Fin 3) : K.neighborSet a := ⟨(e a i).val,pick i⟩
    have inj : Function.Injective f := by
      intro i j h
      exact (e a).injective (Subtype.ext (congrArg (fun z : K.neighborSet a => z.val) h))
    simpa [K.card_neighborSet_eq_degree] using Fintype.card_le_of_injective f inj
  · have sub : K.edgeFinset ⊆ S := by
      intro z hz
      have q := K.mem_edgeFinset.mp hz
      rw [show K.edgeSet = (S : Set (Sym2 V)) \ Sym2.diagSet by rw [hk,edgeSet_fromEdgeSet]] at q
      exact q.1
    calc K.edgeFinset.card ≤ S.card := card_le_card sub
         _ ≤ (univ : Finset (V × Fin 3)).card := card_image_le
         _ = 3*Fintype.card V := by simp [Nat.mul_comm]

section
variable {V : Type*} (G : SimpleGraph V)
theorem fold_adj {a b : V ⊕ V} (h : G.bipartiteDoubleCover.Adj a b) :
    G.Adj (Sum.elim id id a) (Sum.elim id id b) := by
  cases a <;> cases b <;> first | exact h | exact False.elim h

theorem fold_local {a b c : V ⊕ V} (h : G.bipartiteDoubleCover.Adj a b)
    (h' : G.bipartiteDoubleCover.Adj a c) (eq : Sum.elim id id b=Sum.elim id id c) : b=c := by
  cases a <;> cases b <;> cases c <;> first | exact False.elim h | exact False.elim h' | congr 1

theorem fold_degree [Fintype V] [DecidableRel G.Adj] (a : V ⊕ V) :
    G.bipartiteDoubleCover.degree a=G.degree (Sum.elim id id a) := by
  classical
  let F (b : G.bipartiteDoubleCover.neighborSet a) : G.neighborSet (Sum.elim id id a) :=
    ⟨Sum.elim id id b.val,fold_adj G b.property⟩
  have inj : Function.Injective F := by
    intro b c eq
    exact Subtype.ext (fold_local G b.property c.property (congrArg Subtype.val eq))
  have sur : Function.Surjective F := by
    rintro ⟨b,h⟩
    cases a with
    | inl x => exact ⟨⟨.inr b,h⟩,rfl⟩
    | inr x => exact ⟨⟨.inl b,h⟩,rfl⟩
  rw [← G.card_neighborSet_eq_degree,← G.bipartiteDoubleCover.card_neighborSet_eq_degree]
  exact Fintype.card_congr (Equiv.ofBijective F ⟨inj,sur⟩)
end

theorem ring_map {V W : Type*} (G : SimpleGraph V) (L : SimpleGraph W) (p : W → V)
    (hom : ∀ {x y}, L.Adj x y → G.Adj (p x) (p y))
    (loc : ∀ {x y z}, L.Adj x y → L.Adj x z → p y=p z → y=z) {n : ℕ}
    (h : (∃ _pos : NeZero n, ∃ w : Fin n → _, (∀ i, L.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1))) : (∃ _pos : NeZero n, ∃ w : Fin n → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) := by
  obtain ⟨pos,w,along,turn⟩ := h
  exact ⟨pos,fun i => p (w i),fun i => hom (along i),fun i eq => turn i (loc (along i).symm (along (i+1)) eq)⟩

theorem cubic_word_pair {W : Type*} [Fintype W] [Nonempty W] (L : SimpleGraph W) [DecidableRel L.Adj]
    (reg : ∀ x, L.degree x=3) (c : W → Bool) (proper : ∀ x y, L.Adj x y → c x≠c y)
    (t : ℕ) (ht : 3 ≤ t) (ev : Even t) (small : Fintype.card W < 2^t+10) :
    (∃ _pos : NeZero t, ∃ w : Fin t → _, (∀ i, L.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) ∨ (∃ _pos : NeZero (2*t), ∃ w : Fin (2*t) → _, (∀ i, L.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) := by
  classical
  let B := (Matrix.of (fun d e : L.Dart => if d.snd=e.fst ∧ d.fst≠e.snd then (1:ℤ) else 0))
  have step (d e : L.Dart) (h : B d e ≠ 0) : d.snd=e.fst ∧ d.fst≠e.snd := by simpa [B] using h
  have ringOf (s : ℕ) (hs : 2 ≤ s) (nz : (B^s).trace≠0) : (∃ _pos : NeZero s, ∃ w : Fin s → _, (∀ i, L.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) := by
    let pos : NeZero s := ⟨by omega⟩
    exact ⟨pos,word_of_trace L s hs B step nz⟩
  by_cases nz : (B^t).trace≠0
  · exact Or.inl (ringOf t (by omega) nz)
  apply Or.inr
  apply ringOf (2*t) (by omega)
  have zt := not_ne_iff.mp nz
  have bound := two_trace_inequality L reg c proper t ev
  change _ ≤ (B^(2*t)).trace+6*(B^t).trace at bound
  rw [zt,mul_zero,add_zero] at bound
  have cast : (Fintype.card W : ℤ)<(2:ℤ)^t+10 := by exact_mod_cast small
  exact ne_of_gt (lt_of_lt_of_le (mul_pos (by exact_mod_cast Fintype.card_pos : (0:ℤ)<Fintype.card W) (by omega)) bound)

theorem bipartite_word_pair {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (low : ∀ x, 3 ≤ G.degree x) (c : V → Bool) (proper : ∀ x y, G.Adj x y → c x≠c y)
    (t : ℕ) (ht : 3 ≤ t) (ev : Even t) (small : 2*G.edgeFinset.card < 2^t+10) :
    (∃ _pos : NeZero t, ∃ w : Fin t → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) ∨ (∃ _pos : NeZero (2*t), ∃ w : Fin (2*t) → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) := by
  classical
  let v : V := Classical.arbitrary V
  obtain ⟨w,adj⟩ := (G.degree_pos_iff_exists_adj v).mp (show 0 < G.degree v by have := low v; omega)
  let : Nonempty G.Dart := ⟨⟨(v,w),adj⟩⟩
  obtain ⟨L,inst,cubic,hom,loc⟩ := exists_cubic_lift G low
  have res := cubic_word_pair L cubic (fun a => c a.fst) (fun a b h => proper _ _ (hom h)) t ht ev
    (show Fintype.card G.Dart < 2^t+10 by rwa [G.dart_card_eq_twice_card_edges])
  exact res.imp (ring_map G L _ hom loc) (ring_map G L _ hom loc)

theorem arbitrary_word_pair {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (low : ∀ x, 3 ≤ G.degree x) (t : ℕ) (ht : 3 ≤ t) (ev : Even t)
    (small : 4*G.edgeFinset.card < 2^t+10) : (∃ _pos : NeZero t, ∃ w : Fin t → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) ∨ (∃ _pos : NeZero (2*t), ∃ w : Fin (2*t) → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) := by
  classical
  let L := G.bipartiteDoubleCover
  let c : V ⊕ V → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have proper (x y : V ⊕ V) (h : L.Adj x y) : c x≠c y := by
    cases x <;> cases y <;> first | exact False.elim h | simp [c]
  have lowL (x) : 3 ≤ L.degree x := by rw [fold_degree G]; exact low _
  have smallL : 2*L.edgeFinset.card < 2^t+10 := by
    change 2*G.bipartiteDoubleCover.edgeFinset.card < _
    rw [G.card_edgeFinset_bipartiteDoubleCover]
    omega
  have res := bipartite_word_pair L lowL c proper t ht ev smallL
  exact res.imp (ring_map G L (Sum.elim id id) (fold_adj G) (fold_local G))
    (ring_map G L (Sum.elim id id) (fold_adj G) (fold_local G))

theorem vertex_word_pair {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (low : ∀ x, 3 ≤ G.degree x) (t : ℕ) (ht : 3 ≤ t) (ev : Even t)
    (small : 12*Fintype.card V < 2^t+10) : (∃ _pos : NeZero t, ∃ w : Fin t → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) ∨ (∃ _pos : NeZero (2*t), ∃ w : Fin (2*t) → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) := by
  classical
  obtain ⟨H,inst,sub,reg,bound⟩ := sparse_spanning G low
  have res := arbitrary_word_pair H reg t ht ev (by omega)
  have useRing {n} (r : (∃ _pos : NeZero n, ∃ w : Fin n → _, (∀ i, H.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1))) : (∃ _pos : NeZero n, ∃ w : Fin n → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) := by
    obtain ⟨pos,w,along,turn⟩ := r
    exact ⟨pos,w,fun i => sub (along i),turn⟩
  exact res.imp useRing useRing

theorem girth_from_word_pair {V : Type*} (G : SimpleGraph V) (t : ℕ) (ht : 3 ≤ t)
    (pair : (∃ _pos : NeZero t, ∃ w : Fin t → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) ∨ (∃ _pos : NeZero (2*t), ∃ w : Fin (2*t) → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)))
    (absent : ∀ m : ℕ, 3 ≤ m → m ≤ t → ¬ cycleGraph m ⊑ G) : cycleGraph (2*t) ⊑ G := by
  rcases pair with ⟨pos,w,e,turn⟩|⟨pos,w,e,turn⟩
  · rcases first_cycle G ht w e turn with full|⟨d,hd,ds,dc⟩
    · exact (absent t ht le_rfl full).elim
    · exact (absent d hd (by omega) dc).elim
  · rcases first_cycle G (by omega : 3 ≤ 2*t) w e turn with full|⟨d,hd,ds,dc⟩
    · exact full
    · exact (absent d hd (by omega) dc).elim

theorem vertex_girth_bound {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (low : ∀ x, 3 ≤ G.degree x) (t : ℕ) (ht : 3 ≤ t) (ev : Even t)
    (small : 12*Fintype.card V < 2^t+10)
    (absent : ∀ m : ℕ, 3 ≤ m → m ≤ t → ¬ cycleGraph m ⊑ G) : cycleGraph (2*t) ⊑ G :=
  girth_from_word_pair G t ht (vertex_word_pair G low t ht ev small) absent

theorem close_segment {V : Type*} (G : SimpleGraph V) (u : ℕ → V)
    (along : ∀ a, G.Adj (u a) (u (a+1))) (turn : ∀ a, u a≠u (a+2))
    (m : ℕ) (hm : 3 ≤ m) (close : u m=u 0) (clean : u (m-1)≠u 1) : (∃ _pos : NeZero m, ∃ w : Fin m → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) := by
  let pos : NeZero m := ⟨by omega⟩
  have one : (1:Fin m).val=1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have idx (i : Fin m) : (i+1 : Fin m).val=(i.val+1)%m := by rw [Fin.val_add,one]
  refine ⟨pos,fun i => u i.val,?_,?_⟩
  · intro i
    change G.Adj (u i.val) (u (i+1 : Fin m).val)
    rw [idx]
    by_cases last : i.val+1=m
    · simpa [last,close] using along i.val
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact along i.val
  · intro i
    change u i.val≠u (i+1+1 : Fin m).val
    rw [idx,idx,Nat.mod_add_mod]
    by_cases last : i.val+1=m
    · rw [last,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : 1 < m)]
      exact (show i.val=m-1 by omega) ▸ clean
    by_cases prev : i.val+2=m
    · rw [show i.val+1+1=m by omega,Nat.mod_self]
      simpa only [prev,close] using turn i.val
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact turn i.val

theorem word_minimum {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (low : ∀ x, 3 ≤ G.degree x) :
    ∃ k : ℕ, 2 ≤ k ∧ (∃ _pos : NeZero (2^k), ∃ w : Fin (2^k) → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) ∧
      (∀ j : ℕ, 2 ≤ j → j<k → ¬ (∃ _pos : NeZero (2^j), ∃ w : Fin (2^j) → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1))) ∧
      ∀ j : ℕ, 2 ≤ j → 12*Fintype.card V < 2^(2^j)+10 → k ≤ j+1 := by
  classical
  have test (j : ℕ) (hj : 2 ≤ j) (hs : 12*Fintype.card V < 2^(2^j)+10) :
      (∃ _pos : NeZero (2^j), ∃ w : Fin (2^j) → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) ∨ (∃ _pos : NeZero (2^(j+1)), ∃ w : Fin (2^(j+1)) → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)) := by
    have ev : Even ((2:ℕ)^j) := (by decide : Even (2:ℕ)).pow_of_ne_zero (by omega)
    have ht : 3 ≤ 2^j := le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hj)
    rcases vertex_word_pair G low (2^j) ht ev hs with h|h
    · exact Or.inl h
    · exact Or.inr (by rw [Nat.pow_succ,Nat.mul_comm]; exact h)
  let P (j : ℕ) := 2 ≤ j ∧ (∃ _pos : NeZero (2^j), ∃ w : Fin (2^j) → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1))
  have ex : ∃ j, P j := by
    let j := 12*Fintype.card V+2
    have hj : 2 ≤ j := by dsimp [j]; omega
    have h1 : j < 2^j := Nat.lt_two_pow_self
    have h2 : 2^j < 2^(2^j) := Nat.lt_two_pow_self
    rcases test j hj (by dsimp [j] at *; omega) with h|h
    · exact ⟨j,hj,h⟩
    · exact ⟨j+1,by omega,h⟩
  obtain ⟨hk,w⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,hk,w,fun j hj hlt r => Nat.find_min ex hlt ⟨hj,r⟩,?_⟩
  intro j hj hs
  rcases test j hj hs with h|h
  · exact (Nat.find_min' ex ⟨hj,h⟩).trans (by omega)
  · exact Nat.find_min' ex ⟨by omega,h⟩

theorem return_retraces {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (minimal : ∀ j : ℕ, 2 ≤ j → j<k → ¬ (∃ _pos : NeZero (2^j), ∃ w : Fin (2^j) → _, (∀ i, G.Adj (w i) (w (i+1))) ∧ ∀ i, w i≠w (i+1+1)))
    (u : ℕ → V) (along : ∀ a, G.Adj (u a) (u (a+1))) (turn : ∀ a, u a≠u (a+2))
    (j a : ℕ) (hj : 2 ≤ j) (hlt : j<k) (ret : u (a+2^j)=u a) :
    u (a+(2^j-1))=u (a+1) := by
  by_contra diff
  have ht : 3 ≤ 2^j := le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hj)
  apply minimal j hj hlt
  exact close_segment G (fun z => u (a+z)) (fun i => by simpa [Nat.add_assoc] using along (a+i))
    (fun i => by simpa [Nat.add_assoc] using turn (a+i)) (2^j) ht (by simpa using ret) diff

theorem eight_return {V : Type*} (G : SimpleGraph V) (u : ℕ → V)
    (along : ∀ a, G.Adj (u a) (u (a+1))) (turn : ∀ a, u a≠u (a+2))
    (no4 : ¬ cycleGraph 4 ⊑ G) (a : ℕ)
    (ret : u (a+8)=u a) (mirror : u (a+7)=u (a+1)) :
    cycleGraph 3 ⊑ G ∨
      ∃ p : Fin 6 ↪ V, (∀ i, p i = u (a+1+i.val)) ∧ (∀ i, G.Adj (p i) (p (i+1))) ∧
        G.Adj (u a) (p 0) ∧ u a≠p 1 ∧ u a≠p 5 := by
  classical
  let b (i : ℕ) := u (a+i)
  have e (i : ℕ) : G.Adj (b i) (b (i+1)) := by simpa [b,Nat.add_assoc] using along (a+i)
  have t (i : ℕ) : b i≠b (i+2) := by simpa [b,Nat.add_assoc] using turn (a+i)
  have close : b 7=b 1 := mirror
  have inner : b 6≠b 2 := by
    intro eq
    have sq := close_segment G (fun i => b (2+i)) (fun i => by simpa [Nat.add_assoc] using e (2+i))
      (fun i => by simpa [Nat.add_assoc] using t (2+i)) 4 (by decide) eq (Ne.symm (t 3))
    obtain ⟨pos,w,edges,turns⟩ := sq
    rcases first_cycle G (by decide : 3 ≤ 4) w edges turns with z|⟨d,hd,ds,_⟩
    · exact no4 z
    · omega
  let p (i : Fin 6) := b (1+i.val)
  have lastEdge : G.Adj (b 6) (b 1) := by rw [← close]; exact e 6
  have lastTurn : b 5 ≠ b 1 := by rw [← close]; exact t 5
  have ed (i : Fin 6) : G.Adj (p i) (p (i+1)) := by
    fin_cases i <;> first | exact e _ | exact lastEdge
  have nb (i : Fin 6) : p i≠p (i+1+1) := by
    fin_cases i <;> first | exact t _ | exact lastTurn | exact inner
  by_cases inj : Function.Injective p
  · refine Or.inr ⟨⟨p,inj⟩,?_,ed,along a,?_,?_⟩
    · intro i; simp [p,b,Nat.add_assoc]
    · exact turn a
    · exact Ne.symm (show u (a+6)≠u a by rw [← ret]; exact t 6)
  · obtain ⟨d,hd,ds,z⟩ := short_cycle_of_collision G p ed nb inj
    obtain rfl : d=3 := by omega
    exact Or.inl z

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2.H1 := by
  classical
  intro separate reflected V G _ _ deg gt endpoints neighbors square density
  obtain ⟨v,hv⟩ := gt
  let : Nonempty V := ⟨v⟩
  have low (x) : 3 ≤ G.degree x := deg.trans (G.minDegree_le_degree x)
  have no4 : ¬ cycleGraph 4 ⊑ G := by
    rintro ⟨w⟩
    rcases square (w 0) (w 1) (w 2) (w 3) (w.toHom.map_adj (by decide)) (w.toHom.map_adj (by decide))
      (w.toHom.map_adj (by decide)) (w.toHom.map_adj (by decide)) with h|h
    · exact w.injective.ne (by decide) h
    · exact w.injective.ne (by decide) h
  suffices done : ∃ s : ℕ, 2 ≤ s ∧ cycleGraph (2^s) ⊑ G by
    obtain ⟨s,hs,z⟩ := done
    have big : 2 < 2^s := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hs)
    obtain ⟨x,c,hc,len⟩ := (cycleGraph_isContained_iff big).mp z
    exact ⟨s,x,c,hs,hc,len⟩
  by_contra bad
  obtain ⟨k,hk,r,minimal,bound⟩ := word_minimum G low
  obtain ⟨pos,w,along,turn⟩ := r
  have big : 3 ≤ 2^k := le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hk)
  rcases first_cycle G big w along turn with full|⟨d,hd,ds,dc⟩
  · exact bad ⟨k,hk,full⟩
  have nd (j : ℕ) : d ≠ 2^j := by
    rintro rfl
    have hj : 2 ≤ j := by by_contra! tiny; interval_cases j <;> simp_all
    exact bad ⟨j,hj,dc⟩
  have less : 2*d < 2^k := by
    have pk : 2^k = 2*(2^(k-1)) := by
      conv_lhs => rw [show k=(k-1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    rw [pk] at ds ⊢
    have := nd (k-1)
    omega
  have hk3 : 3 ≤ k := by
    by_contra! tiny
    obtain rfl : k=2 := by omega
    norm_num at less
    omega
  let u (a : ℕ) := w (a : Fin (2^k))
  have along' (a : ℕ) : G.Adj (u a) (u (a+1)) := by simpa [u] using along (a : Fin (2^k))
  have turn' (a : ℕ) : u a≠u (a+2) := by simpa [u,Nat.cast_add,add_assoc,one_add_one_eq_two] using turn (a : Fin (2^k))
  have per (a : ℕ) : u (a+2^k)=u a := by
    change w ((a+2^k : ℕ) : Fin (2^k))=w _
    rw [Nat.cast_add,Fin.natCast_self,add_zero]
  let P (j : ℕ) := 2 ≤ j ∧ j<k ∧ ∃ a : ℕ, u (a+2^j)=u a
  by_cases ex : ∃ j, P j
  · let j := Nat.find ex
    obtain ⟨hj,hjk,a,ret⟩ := Nat.find_spec ex
    change 2 ≤ j at hj
    change j < k at hjk
    change u (a+2^j)=u a at ret
    have mirror := return_retraces G k minimal u along' turn' j a hj hjk ret
    have hj3 : 3 ≤ j := by
      by_contra! small
      have eq : j=2 := by omega
      have conflict := turn' (a+1)
      rw [eq] at mirror
      change u (a+3)=u (a+1) at mirror
      exact conflict (by simpa [Nat.add_assoc] using mirror.symm)
    apply bad (reflected V G low ⟨v,hv⟩ endpoints neighbors no4 density k u hk3 bound per along' turn'
      ⟨d,hd,less,nd,dc⟩ (fun l hl hlk a => return_retraces G k minimal u along' turn' l a hl hlk)
      j a hj3 hjk ret mirror (fun eq => eight_return G u along' turn' no4 a
        (by simpa only [eq,show (2:ℕ)^3=8 by decide] using ret) (by simpa only [eq,show (2:ℕ)^3=8 by decide,show 8-1=7 by decide] using mirror)) _)
    intro i hi hij b h
    exact Nat.find_min ex hij ⟨hi,by omega,b,h⟩
  · exact bad (separate V G low ⟨v,hv⟩ endpoints neighbors no4 density k u hk3 bound per along' turn'
      ⟨d,hd,less,nd,dc⟩ (fun j hj hjk a eq => ex ⟨j,hj,hjk,a,eq⟩))
end OMA.R_Erdos64_erdos_64_R1_H2_R2_H1_R1
