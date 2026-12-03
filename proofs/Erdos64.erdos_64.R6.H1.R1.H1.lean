import OMAReductions.R_Erdos64_erdos_64_R6_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card

/-!
Sound flat-Nat ZeroDFS bitstream DAG verifier for cubic graph finite exclusions.
Supports up to k <= 48 vertices (6-bit IDs, 64-bit adjacency rows, 2-bit degrees,
18-bit 3-slot FIFO neighbor lists), O(1) saturation mask, auto C3/C4/C5 filters,
and unified 2-bit/hop guided cycle witnesses for C6, C7, C8, C9, and C16.
Includes root-embedding soundness theorems for:
  - Depth-3 Moore tree + C7 edge (girth >= 7)
  - Induced C_L + distinct outer neighbors split (girth 5 and girth 6 with C7/C9/C11)
  - Triangle + triangle-free neighbor split (mixed triangle-trifree)
-/

namespace CubicCert

open SimpleGraph Finset

inductive RT
  | e
  | l (v : Nat)
  | n (a b c d : RT)

def RT.get : RT → Nat → Option Nat
  | .e, _ => none
  | .l v, _ => some v
  | .n a b c r, idx =>
    match idx % 4 with
    | 0 => a.get (idx / 4)
    | 1 => b.get (idx / 4)
    | 2 => c.get (idx / 4)
    | _ => r.get (idx / 4)

structure DecGoal where
  k : Nat
  edges : List (Nat × Nat)
  nonedges : List (Nat × Nat)
  deriving DecidableEq

def hasBit (M u v : Nat) : Bool := Nat.testBit M (u * 64 + v)
def addEdgeM (M u v : Nat) : Nat := M ||| (1 <<< (u * 64 + v)) ||| (1 <<< (v * 64 + u))
def rowM (M p2k v : Nat) : Nat := (M / (1 <<< (v * 64))) % p2k
def getDeg (deg v : Nat) : Nat := (deg / (1 <<< (v * 2))) % 4
def getNbr (adj u idx : Nat) : Nat := (adj / (1 <<< (u * 18 + idx * 6))) % 64

def addAdjEdge (adj deg u v : Nat) : Nat × Nat :=
  let du := getDeg deg u
  let dv := getDeg deg v
  let adj1 := if du < 3 then adj + (v <<< (u * 18 + du * 6)) else adj
  let adj2 := if dv < 3 then adj1 + (u <<< (v * 18 + dv * 6)) else adj1
  (adj2, deg + (1 <<< (u * 2)) + (1 <<< (v * 2)))

def updSat (deg sat w : Nat) : Nat :=
  if getDeg deg w == 3 then sat ||| (1 <<< w) else sat

def readPairs : Nat → Nat → List (Nat × Nat) × Nat
  | 0, bs => ([], bs)
  | n + 1, bs =>
    let a := bs % 64
    let b := (bs / 64) % 64
    let (rest, bs') := readPairs n (bs / 4096)
    ((a, b) :: rest, bs')

def decodeGoal (gb : Nat) : DecGoal :=
  let k := gb % 64
  let gb1 := gb / 64
  let ne := gb1 % 256
  let gb2 := gb1 / 256
  let nx := gb2 % 256
  let (edges, bs1) := readPairs ne (gb2 / 256)
  let (nonedges, _) := readPairs nx bs1
  { k, edges, nonedges }

def checkPairsWF (k : Nat) (needNe : Bool) : List (Nat × Nat) → Bool
  | [] => true
  | (a, b) :: rest =>
    decide (a < k) && decide (b < k) && (!needNe || (a != b)) && checkPairsWF k needNe rest

def checkGoalWF (g : DecGoal) : Bool :=
  decide (g.k ≤ 48) && checkPairsWF g.k true g.edges && checkPairsWF g.k false g.nonedges

def buildInitE : List (Nat × Nat) → Nat → Nat → Nat → Nat × Nat × Nat
  | [], E, adj, deg => (E, adj, deg)
  | (a, b) :: rest, E, adj, deg =>
    if hasBit E a b then buildInitE rest E adj deg
    else
      let (adj', deg') := addAdjEdge adj deg a b
      buildInitE rest (addEdgeM E a b) adj' deg'

def buildMask : List (Nat × Nat) → Nat → Nat
  | [], M => M
  | (a, b) :: rest, M => buildMask rest (addEdgeM M a b)

def initSat (deg : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => initSat deg i (updSat deg acc i)

def followCyc (E adj k p2k allk : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, cur, seen, _ => rowM E p2k cur &&& (allk ^^^ seen)
  | s + 1, cur, seen, code =>
    let nxt := getNbr adj cur (code % 4)
    if !decide (nxt < k) || !hasBit E cur nxt || Nat.testBit seen nxt then 0
    else followCyc E adj k p2k allk s nxt (seen ||| (1 <<< nxt)) (code / 4)

def readWits (fmask E adj u k p2k allk : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, cyc, bs => (cyc, bs)
  | wf + 1, cyc, bs =>
    if bs % 2 == 0 then (cyc, bs / 2)
    else
      let bs1 := bs / 2
      if bs1 % 2 == 0 then
        let bs2 := bs1 / 2
        let cyc' := if Nat.testBit fmask 8 then
            cyc ||| followCyc E adj k p2k allk 6 u (1 <<< u) (bs2 % 4096)
          else cyc
        readWits fmask E adj u k p2k allk wf cyc' (bs2 / 4096)
      else
        let bs2 := bs1 / 2
        let tag := bs2 % 4
        let bs3 := bs2 / 4
        if tag == 0 then
          let cyc' := if Nat.testBit fmask 6 then
              cyc ||| followCyc E adj k p2k allk 4 u (1 <<< u) (bs3 % 256)
            else cyc
          readWits fmask E adj u k p2k allk wf cyc' (bs3 / 256)
        else if tag == 1 then
          let cyc' := if Nat.testBit fmask 7 then
              cyc ||| followCyc E adj k p2k allk 5 u (1 <<< u) (bs3 % 1024)
            else cyc
          readWits fmask E adj u k p2k allk wf cyc' (bs3 / 1024)
        else if tag == 2 then
          let cyc' := if Nat.testBit fmask 9 then
              cyc ||| followCyc E adj k p2k allk 7 u (1 <<< u) (bs3 % 16384)
            else cyc
          readWits fmask E adj u k p2k allk wf cyc' (bs3 / 16384)
        else
          let cyc' := if Nat.testBit fmask 16 then
              cyc ||| followCyc E adj k p2k allk 14 u (1 <<< u) (bs3 % 268435456)
            else cyc
          readWits fmask E adj u k p2k allk wf cyc' (bs3 / 268435456)

def autoC3 (E adj u k p2k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let a := getNbr adj u i
    let acc' :=
      if !decide (a < k) || !hasBit E u a then acc
      else acc ||| rowM E p2k a
    autoC3 E adj u k p2k i acc'

def autoC4Inner (E adj u a k p2k allk : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
    let b := getNbr adj a j
    let acc' :=
      if !decide (b < k) || b == u || !hasBit E a b then acc
      else acc ||| (rowM E p2k b &&& (allk ^^^ (1 <<< a)))
    autoC4Inner E adj u a k p2k allk j acc'

def autoC4 (E adj deg u k p2k allk : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let a := getNbr adj u i
    let acc' :=
      if !decide (a < k) || !hasBit E u a then acc
      else autoC4Inner E adj u a k p2k allk (getDeg deg a) acc
    autoC4 E adj deg u k p2k allk i acc'

def autoC5Inner2 (E adj u a b k p2k allk : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | m + 1, acc =>
    let c := getNbr adj b m
    let acc' :=
      if !decide (c < k) || c == u || c == a || !hasBit E b c then acc
      else acc ||| (rowM E p2k c &&& (allk ^^^ ((1 <<< a) ||| (1 <<< b))))
    autoC5Inner2 E adj u a b k p2k allk m acc'

def autoC5Inner1 (E adj deg u a k p2k allk : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j + 1, acc =>
    let b := getNbr adj a j
    let acc' :=
      if !decide (b < k) || b == u || !hasBit E a b then acc
      else autoC5Inner2 E adj u a b k p2k allk (getDeg deg b) acc
    autoC5Inner1 E adj deg u a k p2k allk j acc'

def autoC5 (E adj deg u k p2k allk : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let a := getNbr adj u i
    let acc' :=
      if !decide (a < k) || !hasBit E u a then acc
      else autoC5Inner1 E adj deg u a k p2k allk (getDeg deg a) acc
    autoC5 E adj deg u k p2k allk i acc'

def calcRem (fmask E X adj deg sat u k p2k allk cyc : Nat) : Nat :=
  let eu := rowM E p2k u
  let xu := rowM X p2k u
  let du := getDeg deg u
  let r0 := allk &&& (allk ^^^ ((1 <<< u) ||| eu ||| xu ||| sat ||| cyc))
  let r1 := if r0 != 0 && Nat.testBit fmask 3 then r0 &&& (allk ^^^ autoC3 E adj u k p2k du 0) else r0
  let r2 := if r1 != 0 && Nat.testBit fmask 4 then r1 &&& (allk ^^^ autoC4 E adj deg u k p2k allk du 0) else r1
  if r2 != 0 && Nat.testBit fmask 5 then r2 &&& (allk ^^^ autoC5 E adj deg u k p2k allk du 0) else r2

def popLt (rem need : Nat) : Bool :=
  match need with
  | 0 => false
  | 1 => rem == 0
  | 2 => (rem &&& (rem - 1)) == 0
  | 3 =>
    let r1 := rem &&& (rem - 1)
    (r1 &&& (r1 - 1)) == 0
  | _ => false

def checkPerm (k permBits : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | i + 1, seen =>
    let pi := (permBits / (1 <<< (i * 6))) % 64
    decide (pi < k) && !Nat.testBit seen pi &&
    checkPerm k permBits i (seen ||| (1 <<< pi))

def checkPairsPerm (M permBits : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (a, b) :: rest =>
    let pa := (permBits / (1 <<< (a * 6))) % 64
    let pb := (permBits / (1 <<< (b * 6))) % 64
    hasBit M pa pb && checkPairsPerm M permBits rest

def verifyStream (N fmask curIdx : Nat) (gt : RT) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, k, E, X, adj, deg, sat, bs =>
    let op := bs % 4
    let bs1 := bs / 4
    if op == 0 then
      let u := bs1 % 64
      let v := (bs1 / 64) % 64
      let bs2 := bs1 / 4096
      if decide (u < k) && decide (v < k) && (u != v) && !hasBit E u v then
        let E' := addEdgeM E u v
        let (adj', deg') := addAdjEdge adj deg u v
        let sat' := updSat deg' (updSat deg' sat u) v
        match verifyStream N fmask curIdx gt fuel k E' X adj' deg' sat' bs2 with
        | none => none
        | some bs3 =>
          verifyStream N fmask curIdx gt fuel k E (addEdgeM X u v) adj deg sat bs3
      else none
    else if op == 1 || op == 2 then
      let u := bs1 % 64
      let bs2 := bs1 / 64
      if decide (u < k) then
        let p2k := 1 <<< k
        let allk := p2k - 1
        let (cyc, bs3) := readWits fmask E adj u k p2k allk 32 0 bs2
        let du := getDeg deg u
        let rem := calcRem fmask E X adj deg sat u k p2k allk cyc
        if op == 2 then
          if decide (du + (N - k) < 3) && popLt rem (3 - du - (N - k)) then some bs3 else none
        else
          if decide (k + 1 ≤ 48) && decide (du < 3) && popLt rem (3 - du) then
            let E' := addEdgeM E u k
            let (adj', deg') := addAdjEdge adj deg u k
            let sat' := updSat deg' sat u
            verifyStream N fmask curIdx gt fuel (k + 1) E' X adj' deg' sat' bs3
          else none
      else none
    else
      let eid := bs1 % 4096
      let bs2 := bs1 / 4096
      if decide (eid < curIdx) then
        match gt.get eid with
        | none => none
        | some gb =>
          let g := decodeGoal gb
          let sh := 1 <<< (6 * g.k)
          let permBits := bs2 % sh
          let bs3 := bs2 / sh
          if checkGoalWF g &&
             checkPerm k permBits g.k 0 &&
             checkPairsPerm E permBits g.edges &&
             checkPairsPerm X permBits g.nonedges
          then some bs3 else none
      else none

def verifyRange (N fmask : Nat) (gt : RT) : Nat → List Nat → Bool
  | _, [] => true
  | idx, sb :: rest =>
    match gt.get idx with
    | none => false
    | some gb =>
      let g := decodeGoal gb
      let (E, adj, deg) := buildInitE g.edges 0 0 0
      let X := buildMask g.nonedges 0
      let sat := initSat deg g.k 0
      checkGoalWF g &&
      match verifyStream N fmask idx gt 256 g.k E X adj deg sat sb with
      | none => false
      | some _ => verifyRange N fmask gt (idx + 1) rest

/-! Soundness proofs -/

structure Context {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (fmask : Nat) : Prop where
  hdeg : ∀ v : V, G.degree v = 3
  hnoCyc : ∀ (w : V) (c : G.Walk w w), c.IsCycle → Nat.testBit fmask c.length = true → False

structure Labelling {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k E X deg sat : Nat) (f : Nat → V) : Prop where
  hk : k ≤ 48
  inj : ∀ ⦃i j⦄, i < k → j < k → f i = f j → i = j
  edge : ∀ ⦃i j⦄, i < k → j < k → hasBit E i j = true → G.Adj (f i) (f j)
  E_symm : ∀ ⦃i j⦄, i < 64 → j < 64 → hasBit E i j = hasBit E j i
  E_irrefl : ∀ i, hasBit E i i = false
  E_bound : ∀ ⦃i j⦄, i < 64 → j < 64 → hasBit E i j = true → i < k ∧ j < k
  missing : ∀ ⦃i j⦄, i < k → j < k → hasBit X i j = true → ¬ G.Adj (f i) (f j)
  X_bound : ∀ ⦃i j⦄, i < 64 → j < 64 → hasBit X i j = true → i < k ∧ j < k
  deg_exact : ∀ ⦃i⦄, i < k → getDeg deg i = ((Finset.range k).filter (fun j => hasBit E i j = true)).card
  deg_zero : ∀ ⦃i⦄, k ≤ i → i < 48 → getDeg deg i = 0
  sat_ok : ∀ ⦃i⦄, i < k → Nat.testBit sat i = true → 3 ≤ getDeg deg i
  sat_bound : sat < (1 <<< k)

section BitHelpers

private theorem testBit_one_shl (a b : Nat) : Nat.testBit (1 <<< a) b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private theorem testBit_addEdgeM (M u v i j : Nat) (hu : u < 64) (hv : v < 64) (hj : j < 64) :
    hasBit (addEdgeM M u v) i j =
      (hasBit M i j || (decide (u = i) && decide (v = j)) || (decide (v = i) && decide (u = j))) := by
  simp only [hasBit, addEdgeM, Nat.testBit_or, testBit_one_shl]
  congr 1
  · congr 1
    by_cases h1 : u = i <;> by_cases h2 : v = j <;> simp [h1, h2]
    all_goals omega
  · by_cases h1 : v = i <;> by_cases h2 : u = j <;> simp [h1, h2]
    all_goals omega

private theorem testBit_rowM (M k v i : Nat) :
    Nat.testBit (rowM M (1 <<< k) v) i = (decide (i < k) && hasBit M v i) := by
  simp only [rowM, hasBit, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  rw [Nat.add_comm]

private theorem testBit_allk (k i : Nat) :
    Nat.testBit ((1 <<< k) - 1) i = decide (i < k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private theorem testBit_of_lt_shl {m k i : Nat} (hm : m < 1 <<< k) (hi : k ≤ i) :
    Nat.testBit m i = false := by
  rw [Nat.shiftLeft_eq, one_mul] at hm
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) hi))

private theorem or_lt_shl {a b k : Nat} (ha : a < 1 <<< k) (hb : b < 1 <<< k) :
    (a ||| b) < 1 <<< k := by
  rw [Nat.shiftLeft_eq, one_mul] at ha hb ⊢
  exact Nat.or_lt_two_pow ha hb

private theorem shl_lt_shl {i k : Nat} (hi : i < k) : (1 <<< i) < 1 <<< k := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul]
  exact Nat.pow_lt_pow_right (by decide) hi

private theorem getDeg_add_slot (deg u v : Nat) (huv : u ≠ v)
    (hdu : getDeg deg u < 3) (hdv : getDeg deg v < 3) (i : Nat) :
    getDeg (deg + (1 <<< (u * 2)) + (1 <<< (v * 2))) i =
      getDeg deg i + (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
  have step1 : ∀ (d w : Nat), getDeg d w < 3 → ∀ j,
      getDeg (d + (1 <<< (w * 2))) j = getDeg d j + (if j = w then 1 else 0) := by
    intro d w hdw j
    unfold getDeg at hdw ⊢
    simp only [Nat.shiftLeft_eq, one_mul] at hdw ⊢
    by_cases hj : j = w
    · subst hj
      simp only [↓reduceIte]
      rw [Nat.add_div_right _ (Nat.two_pow_pos _)]
      omega
    · simp only [hj, ↓reduceIte, add_zero]
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hmul : 2 ^ (w * 2) = 2 ^ (j * 2) * (4 * 2 ^ ((w - j - 1) * 2)) := by
          rw [show (4 : Nat) = 2 ^ 2 by decide, ← pow_add, ← pow_add]
          congr 1; omega
        rw [hmul, Nat.add_mul_div_left d _ (Nat.two_pow_pos _)]
        omega
      · have hsub : d = 2 ^ (j * 2) * (d / 2 ^ (j * 2)) + d % 2 ^ (j * 2) := (Nat.div_add_mod d _).symm
        have hle : d % 2 ^ (j * 2) + 2 ^ (w * 2) < 2 ^ (j * 2) := by
          have hgap : w * 2 + 2 ≤ j * 2 := by omega
          have hsplit : d % 2 ^ (j * 2) =
              2 ^ (w * 2 + 2) * ((d % 2 ^ (j * 2)) / 2 ^ (w * 2 + 2)) + (d % 2 ^ (j * 2)) % 2 ^ (w * 2 + 2) :=
            (Nat.div_add_mod _ _).symm
          have hmod_eq : (d % 2 ^ (j * 2)) % 2 ^ (w * 2 + 2) = d % 2 ^ (w * 2 + 2) :=
            Nat.mod_mod_of_dvd d (Nat.pow_dvd_pow 2 hgap)
          have hslot : d % 2 ^ (w * 2 + 2) / 2 ^ (w * 2) = (d / 2 ^ (w * 2)) % 4 := by
            rw [pow_add, show (2 ^ 2 : Nat) = 4 by decide, Nat.mod_mul_right_div_self]
          have hrem : d % 2 ^ (w * 2 + 2) = 2 ^ (w * 2) * ((d / 2 ^ (w * 2)) % 4) + d % 2 ^ (w * 2) := by
            rw [← hslot, ← Nat.mod_mod_of_dvd d (Nat.pow_dvd_pow 2 (by omega : w * 2 ≤ w * 2 + 2)),
              Nat.div_add_mod]
          have hlt1 : d % 2 ^ (w * 2) < 2 ^ (w * 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
          have hlt2 : d % 2 ^ (w * 2 + 2) + 2 ^ (w * 2) < 2 ^ (w * 2 + 2) := by
            have h4 : 2 ^ (w * 2 + 2) = 2 ^ (w * 2) * 4 := by rw [pow_add]; rfl
            have hmul_le : 2 ^ (w * 2) * ((d / 2 ^ (w * 2)) % 4) + 2 ^ (w * 2) + 2 ^ (w * 2) ≤
                2 ^ (w * 2) * 4 := by
              have : ((d / 2 ^ (w * 2)) % 4) + 2 ≤ 4 := by omega
              have h2 : 2 ^ (w * 2) * 2 = 2 ^ (w * 2) + 2 ^ (w * 2) := Nat.mul_two _
              calc 2 ^ (w * 2) * ((d / 2 ^ (w * 2)) % 4) + 2 ^ (w * 2) + 2 ^ (w * 2)
                  = 2 ^ (w * 2) * ((d / 2 ^ (w * 2)) % 4 + 2) := by
                    rw [Nat.mul_add, h2, Nat.add_assoc]
                _ ≤ 2 ^ (w * 2) * 4 := Nat.mul_le_mul_left _ this
            omega
          have hdiv_lt : (d % 2 ^ (j * 2)) / 2 ^ (w * 2 + 2) < 2 ^ (j * 2 - (w * 2 + 2)) := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
              show j * 2 - (w * 2 + 2) + (w * 2 + 2) = j * 2 by omega]
            exact Nat.mod_lt _ (Nat.two_pow_pos _)
          have hpow_eq : 2 ^ (w * 2 + 2) * 2 ^ (j * 2 - (w * 2 + 2)) = 2 ^ (j * 2) := by
            rw [← pow_add, show w * 2 + 2 + (j * 2 - (w * 2 + 2)) = j * 2 by omega]
          have hle_q : (d % 2 ^ (j * 2)) / 2 ^ (w * 2 + 2) + 1 ≤ 2 ^ (j * 2 - (w * 2 + 2)) := hdiv_lt
          have hmul_q : 2 ^ (w * 2 + 2) * ((d % 2 ^ (j * 2)) / 2 ^ (w * 2 + 2)) + 2 ^ (w * 2 + 2) ≤
              2 ^ (j * 2) := by
            calc 2 ^ (w * 2 + 2) * ((d % 2 ^ (j * 2)) / 2 ^ (w * 2 + 2)) + 2 ^ (w * 2 + 2)
                = 2 ^ (w * 2 + 2) * ((d % 2 ^ (j * 2)) / 2 ^ (w * 2 + 2) + 1) := (Nat.mul_succ _ _).symm
              _ ≤ 2 ^ (w * 2 + 2) * 2 ^ (j * 2 - (w * 2 + 2)) := Nat.mul_le_mul_left _ hle_q
              _ = 2 ^ (j * 2) := hpow_eq
          omega
        have hdiv_same : (d + 2 ^ (w * 2)) / 2 ^ (j * 2) = d / 2 ^ (j * 2) := by
          conv_lhs => rw [hsub, add_assoc]
          rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hle, add_zero]
        rw [hdiv_same]
  have hdv' : getDeg (deg + (1 <<< (u * 2))) v < 3 := by
    rw [step1 deg u hdu v, if_neg (Ne.symm huv), add_zero]; exact hdv
  rw [step1 _ v hdv' i, step1 deg u hdu i]

private theorem testBit_sub_one_of_lt {m i j : Nat} (hij : i < j)
    (hi : Nat.testBit m i = true) (hj : Nat.testBit m j = true) :
    Nat.testBit (m - 1) j = true := by
  have hmod_pos : 0 < m % 2 ^ j := by
    by_contra h0
    have hz : m % 2 ^ j = 0 := by omega
    have htb : Nat.testBit (m % 2 ^ j) i = true := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hij, Bool.true_and]; exact hi
    rw [hz, Nat.zero_testBit] at htb; cases htb
  have hdiv_eq : (m - 1) / 2 ^ j = m / 2 ^ j := by
    have hsplit : m = 2 ^ j * (m / 2 ^ j) + m % 2 ^ j := (Nat.div_add_mod m (2 ^ j)).symm
    have hsub : m - 1 = 2 ^ j * (m / 2 ^ j) + (m % 2 ^ j - 1) := by omega
    have hlt : m % 2 ^ j - 1 < 2 ^ j := by
      have := Nat.mod_lt m (Nat.two_pow_pos j); omega
    rw [hsub, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt, add_zero]
  rw [Nat.testBit_eq_decide_div_mod_eq] at hj ⊢
  rw [hdiv_eq]; exact hj

private theorem card_bits_le_one {k rem : Nat} (h : (rem &&& (rem - 1)) = 0) :
    ((Finset.range k).filter (fun i => Nat.testBit rem i = true)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  rcases lt_or_gt_of_ne hne with hab | hba
  · have htb := testBit_sub_one_of_lt hab ha' hb'
    have h0 := congrArg (fun z => Nat.testBit z b) h
    rw [Nat.testBit_and, hb', htb, Nat.zero_testBit] at h0; cases h0
  · have htb := testBit_sub_one_of_lt hba hb' ha'
    have h0 := congrArg (fun z => Nat.testBit z a) h
    rw [Nat.testBit_and, ha', htb, Nat.zero_testBit] at h0; cases h0

private theorem card_bits_le_two {k rem : Nat}
    (h : ((rem &&& (rem - 1)) &&& ((rem &&& (rem - 1)) - 1)) = 0) :
    ((Finset.range k).filter (fun i => Nat.testBit rem i = true)).card ≤ 2 := by
  let S := (Finset.range k).filter (fun i => Nat.testBit rem i = true)
  change S.card ≤ 2
  by_contra hgt
  have h3 : 3 ≤ S.card := by omega
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let m0 := S.min' hne
  have hm0 : m0 ∈ S := Finset.min'_mem S hne
  have hm0_bit : Nat.testBit rem m0 = true := (Finset.mem_filter.mp hm0).2
  let r1 := rem &&& (rem - 1)
  have hsub : S.erase m0 ⊆ (Finset.range k).filter (fun i => Nat.testBit r1 i = true) := by
    intro j hj
    have hjne : j ≠ m0 := (Finset.mem_erase.mp hj).1
    have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
    have hlt : m0 < j := lt_of_le_of_ne (Finset.min'_le S j hjS) (Ne.symm hjne)
    have hj_bit : Nat.testBit rem j = true := (Finset.mem_filter.mp hjS).2
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjS).1, ?_⟩
    rw [Nat.testBit_and, hj_bit, testBit_sub_one_of_lt hlt hm0_bit hj_bit]; rfl
  have hle1 := card_bits_le_one (k := k) h
  have hcard_er : (S.erase m0).card = S.card - 1 := Finset.card_erase_of_mem hm0
  have hle := (Finset.card_le_card hsub).trans hle1
  omega

private theorem popLt_sound {k rem need : Nat} (h : popLt rem need = true) :
    ((Finset.range k).filter (fun i => Nat.testBit rem i = true)).card < need := by
  unfold popLt at h
  cases need with
  | zero => cases h
  | succ n =>
    cases n with
    | zero =>
      simp only [beq_iff_eq] at h
      subst h
      have hemp : (Finset.range k).filter (fun i => Nat.testBit 0 i = true) = ∅ := by
        ext i; simp
      rw [hemp]; simp
    | succ n =>
      cases n with
      | zero =>
        simp only [beq_iff_eq] at h
        have := card_bits_le_one (k := k) h; omega
      | succ n =>
        cases n with
        | zero =>
          simp only [beq_iff_eq] at h
          have := card_bits_le_two (k := k) h; omega
        | succ _ => cases h

end BitHelpers

section CoreSoundness

private theorem walk_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (a b : V) (l : List V), (a :: l ++ [b]).IsChain G.Adj →
    ∃ p : G.Walk a b, p.support = a :: l ++ [b] ∧ p.length = l.length + 1
  | a, b, [], h => by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true] at h
    exact ⟨Walk.cons h Walk.nil, rfl, rfl⟩
  | a, b, x :: xs, h => by
    simp only [List.cons_append, List.isChain_cons_cons] at h
    obtain ⟨p, hsup, hlen⟩ := walk_of_chain x b xs h.2
    exact ⟨Walk.cons h.1 p, by simp [hsup], by simp [hlen]⟩

private theorem exists_cycle_of_ring {V : Type*} {G : SimpleGraph V}
    (u : V) (mid : List V) (hnd : (mid ++ [u]).Nodup) (hlen : 2 ≤ mid.length)
    (hch : (u :: mid ++ [u]).IsChain G.Adj) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length = mid.length + 1 := by
  cases mid with
  | nil => simp at hlen
  | cons x xs =>
    simp only [List.length_cons] at hlen
    simp only [List.cons_append, List.isChain_cons_cons] at hch
    obtain ⟨p, hsup, hplen⟩ := walk_of_chain x u xs hch.2
    refine ⟨Walk.cons hch.1 p, ?_, by simp [hplen]⟩
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [hplen]; omega⟩
    rw [Walk.isPath_def, show (Walk.cons hch.1 p).tail.support = p.support by cases p <;> rfl, hsup]
    simpa [List.cons_append] using hnd

private theorem map_chain_adj {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k E X deg sat : Nat} {f : Nat → V}
    (r : Labelling G k E X deg sat f) :
    ∀ l : List Nat, (∀ z ∈ l, z < k) → l.IsChain (fun a b => hasBit E a b = true) →
    (l.map f).IsChain G.Adj
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.IsChain.singleton (f a)
  | a :: b :: rest, hlt, hc => by
    rw [List.isChain_cons_cons] at hc
    exact List.IsChain.cons_cons (r.edge (hlt a (by simp)) (hlt b (by simp)) hc.1)
      (map_chain_adj r (b :: rest) (fun z hz => hlt z (List.mem_cons_of_mem a hz)) hc.2)

private theorem walk_of_index_path {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k E X deg sat : Nat} {f : Nat → V}
    (r : Labelling G k E X deg sat f)
    {u v : Nat} (hu : u < k) (hv : v < k) (hadj : G.Adj (f u) (f v))
    (mid : List Nat) (hmid_lt : ∀ z ∈ mid, z < k) (hmid_nd : (u :: mid ++ [v]).Nodup)
    (hmid_ch : (u :: mid ++ [v]).IsChain (fun a b => hasBit E a b = true))
    (hlen : 1 ≤ mid.length) :
    ∃ c : G.Walk (f u) (f u), c.IsCycle ∧ c.length = mid.length + 2 := by
  let verts : List V := (mid ++ [v]).map f
  have hlt_all : ∀ z ∈ (u :: mid ++ [v]), z < k := by
    intro z hz
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | h | rfl
    · exact hu
    · exact hmid_lt z h
    · exact hv
  have hmap_nd : (verts ++ [f u]).Nodup := by
    have hnd_u : u ∉ mid ++ [v] ∧ (mid ++ [v]).Nodup := List.nodup_cons.mp hmid_nd
    have hrot : (mid ++ [v] ++ [u]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd_u.2, List.nodup_singleton u, fun a ha b hb eq => by
        simp only [List.mem_singleton] at hb; subst hb; subst eq; exact hnd_u.1 ha⟩
    have hlt' : ∀ z ∈ mid ++ [v] ++ [u], z < k := by
      intro z hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with (h | rfl) | rfl
      · exact hmid_lt z h
      · exact hv
      · exact hu
    have hm := hrot.map_on (f := f) fun a ha b hb eq => r.inj (hlt' a ha) (hlt' b hb) eq
    simpa [verts, List.map_append] using hm
  have hmap_ch : (f u :: verts ++ [f u]).IsChain G.Adj := by
    have hc1 : ((u :: mid ++ [v]).map f).IsChain G.Adj := map_chain_adj r _ hlt_all hmid_ch
    have hlast_eq : ((u :: mid ++ [v]).map f).getLast (by simp) = f v := by simp
    have hconcat := List.isChain_append.mpr ⟨hc1, List.IsChain.singleton (f u), fun a ha b hb => by
      simp only [List.getLast?_eq_some_getLast (show (u :: mid ++ [v]).map f ≠ [] by simp),
        Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      rw [← ha, hlast_eq, ← hb]
      exact hadj.symm⟩
    simpa [verts, List.map_cons, List.map_append, List.cons_append] using hconcat
  obtain ⟨c, hc, hclen⟩ := exists_cycle_of_ring (f u) verts hmap_nd (by simp [verts]; omega) hmap_ch
  exact ⟨c, hc, by simp [verts] at hclen; omega⟩

private theorem followCyc_path {E adj k : Nat} :
    ∀ (s cur seen code v : Nat),
      cur < k → v < k → Nat.testBit seen cur = true →
      Nat.testBit (followCyc E adj k (1 <<< k) ((1 <<< k) - 1) s cur seen code) v = true →
      ∃ mid : List Nat, mid.length = s ∧
        (∀ z ∈ mid, z < k ∧ Nat.testBit seen z = false) ∧
        Nat.testBit seen v = false ∧
        (cur :: mid ++ [v]).Nodup ∧
        (cur :: mid ++ [v]).IsChain (fun a b => hasBit E a b = true)
  | 0, cur, seen, code, v, hcur, hv, hsc, hb => by
    simp only [followCyc, Nat.testBit_and, testBit_rowM E k cur v, Nat.testBit_xor,
      testBit_allk, hv, decide_true, Bool.true_and, Bool.and_eq_true, Bool.true_bne,
      Bool.not_eq_true'] at hb
    refine ⟨[], rfl, by simp, hb.2, ?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        List.nodup_nil, not_false_eq_true, or_false, and_true]
      intro h; subst h; rw [hsc] at hb; cases hb.2
    · simp [hb.1]
  | s + 1, cur, seen, code, v, hcur, hv, hsc, hb => by
    unfold followCyc at hb
    dsimp only at hb
    split at hb; · simp at hb
    rename_i hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, decide_eq_true_eq,
      Bool.not_eq_true] at hok
    obtain ⟨⟨hnxt_k, hadj⟩, hnxt_ns⟩ := hok
    set nxt := getNbr adj cur (code % 4)
    have hsnxt : Nat.testBit (seen ||| (1 <<< nxt)) nxt = true := by
      rw [Nat.testBit_or, testBit_one_shl]; simp
    obtain ⟨mid, hlen, hmem, hnv, hnd, hch⟩ :=
      followCyc_path s nxt (seen ||| (1 <<< nxt)) (code / 4) v hnxt_k hv hsnxt hb
    rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnv
    refine ⟨nxt :: mid, by simp [hlen], ?_, hnv.1, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hnxt_k, hnxt_ns⟩
      · have hm := hmem z hz
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at hm
        exact ⟨hm.1, hm.2.1⟩
    · simp only [List.cons_append, List.nodup_cons]
      refine ⟨?_, by simpa [List.cons_append] using hnd⟩
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
      refine ⟨(fun heq => by rw [heq] at hsc; rw [hsc] at hnxt_ns; cases hnxt_ns),
        (fun hcm => by
          have hm := (hmem cur hcm).2
          rw [Nat.testBit_or, hsc, Bool.true_or] at hm; cases hm),
        (fun heq => by rw [heq] at hsc; rw [hsc] at hnv; cases hnv.1)⟩
    · simp only [List.cons_append, List.isChain_cons_cons]
      exact ⟨hadj, by simpa [List.cons_append] using hch⟩

private theorem followCyc_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg sat : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg sat f)
    {adj u s code v : Nat} (hs : 1 ≤ s) (hfm : Nat.testBit fmask (s + 2) = true)
    (hu : u < k) (hv : v < k)
    (hb : Nat.testBit (followCyc E adj k (1 <<< k) ((1 <<< k) - 1) s u (1 <<< u) code) v = true) :
    ¬ G.Adj (f u) (f v) := by
  intro hadj
  have hsu : Nat.testBit (1 <<< u) u = true := by rw [testBit_one_shl]; simp
  obtain ⟨mid, hlen, hmem, _, hnd, hch⟩ := followCyc_path s u (1 <<< u) code v hu hv hsu hb
  obtain ⟨c, hc, hclen⟩ := walk_of_index_path r hu hv hadj mid (fun z hz => (hmem z hz).1) hnd hch (by omega)
  exact ctx.hnoCyc (f u) c hc (by rw [hclen, hlen]; exact hfm)

private theorem readWits_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg sat : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg sat f)
    {adj u : Nat} (hu : u < k) :
    ∀ (wf cyc bs : Nat),
      (∀ v < k, Nat.testBit cyc v = true → ¬ G.Adj (f u) (f v)) →
      ∀ v < k, Nat.testBit (readWits fmask E adj u k (1 <<< k) ((1 <<< k) - 1) wf cyc bs).1 v = true →
        ¬ G.Adj (f u) (f v)
  | 0, cyc, _, hcyc, v, hv, hb => hcyc v hv hb
  | wf + 1, cyc, bs, hcyc, v, hv, hb => by
    unfold readWits at hb
    dsimp only at hb
    split at hb
    · exact hcyc v hv hb
    · split at hb
      · apply readWits_sound ctx r hu wf _ _ _ v hv hb
        intro w hw hbw
        split at hbw
        · rename_i hfm
          rw [Nat.testBit_or, Bool.or_eq_true] at hbw
          rcases hbw with h1 | h2
          · exact hcyc w hw h1
          · exact followCyc_sound ctx r (s := 6) (by omega) hfm hu hw h2
        · exact hcyc w hw hbw
      · split at hb
        · apply readWits_sound ctx r hu wf _ _ _ v hv hb
          intro w hw hbw
          split at hbw
          · rename_i hfm
            rw [Nat.testBit_or, Bool.or_eq_true] at hbw
            rcases hbw with h1 | h2
            · exact hcyc w hw h1
            · exact followCyc_sound ctx r (s := 4) (by omega) hfm hu hw h2
          · exact hcyc w hw hbw
        · split at hb
          · apply readWits_sound ctx r hu wf _ _ _ v hv hb
            intro w hw hbw
            split at hbw
            · rename_i hfm
              rw [Nat.testBit_or, Bool.or_eq_true] at hbw
              rcases hbw with h1 | h2
              · exact hcyc w hw h1
              · exact followCyc_sound ctx r (s := 5) (by omega) hfm hu hw h2
            · exact hcyc w hw hbw
          · split at hb
            · apply readWits_sound ctx r hu wf _ _ _ v hv hb
              intro w hw hbw
              split at hbw
              · rename_i hfm
                rw [Nat.testBit_or, Bool.or_eq_true] at hbw
                rcases hbw with h1 | h2
                · exact hcyc w hw h1
                · exact followCyc_sound ctx r (s := 7) (by omega) hfm hu hw h2
              · exact hcyc w hw hbw
            · apply readWits_sound ctx r hu wf _ _ _ v hv hb
              intro w hw hbw
              split at hbw
              · rename_i hfm
                rw [Nat.testBit_or, Bool.or_eq_true] at hbw
                rcases hbw with h1 | h2
                · exact hcyc w hw h1
                · exact followCyc_sound ctx r (s := 14) (by omega) hfm hu hw h2
              · exact hcyc w hw hbw

private theorem autoC3_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg sat : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg sat f)
    (hfm3 : Nat.testBit fmask 3 = true) {adj u : Nat} (hu : u < k) :
    ∀ (i acc : Nat),
      (∀ v < k, Nat.testBit acc v = true → ¬ G.Adj (f u) (f v)) →
      ∀ v < k, Nat.testBit (autoC3 E adj u k (1 <<< k) i acc) v = true →
        ¬ G.Adj (f u) (f v)
  | 0, acc, hacc, v, hv, hb => hacc v hv hb
  | i + 1, acc, hacc, v, hv, hb => by
    apply autoC3_sound ctx r hfm3 hu i _ _ v hv hb
    intro w hw hbw
    split at hbw
    · exact hacc w hw hbw
    · rename_i hok
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, decide_eq_true_eq] at hok
      rw [Nat.testBit_or, Bool.or_eq_true] at hbw
      rcases hbw with h1 | h2
      · exact hacc w hw h1
      · intro hadj
        rw [testBit_rowM E k _ w, Bool.and_eq_true, decide_eq_true_eq] at h2
        set a := getNbr adj u i
        have hua_ne : u ≠ a := fun h => by rw [h, r.E_irrefl] at hok; cases hok.2
        have haw_ne : a ≠ w := fun h => by rw [h, r.E_irrefl] at h2; cases h2.2
        have huw_ne : u ≠ w := fun h => by rw [h] at hadj; exact G.irrefl hadj
        have hnd : (u :: [a] ++ [w]).Nodup := by
          simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, List.nodup_nil, not_or, not_false_eq_true, or_false, and_true]
          exact ⟨⟨hua_ne, huw_ne⟩, haw_ne⟩
        have hch : (u :: [a] ++ [w]).IsChain (fun p q => hasBit E p q = true) := by
          simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
            List.isChain_singleton, and_true]
          exact ⟨hok.2, h2.2⟩
        have hlt : ∀ z ∈ [a], z < k := by intro z hz; rcases List.mem_singleton.mp hz with rfl; exact hok.1
        obtain ⟨c, hc, hclen⟩ := walk_of_index_path r hu hw hadj [a] hlt hnd hch (by simp)
        exact ctx.hnoCyc (f u) c hc (by rw [hclen]; exact hfm3)

private theorem autoC4Inner_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg sat : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg sat f)
    (hfm4 : Nat.testBit fmask 4 = true) {adj u a : Nat} (hu : u < k) (ha : a < k) (hua : hasBit E u a = true) :
    ∀ (j acc : Nat),
      (∀ v < k, Nat.testBit acc v = true → ¬ G.Adj (f u) (f v)) →
      ∀ v < k, Nat.testBit (autoC4Inner E adj u a k (1 <<< k) ((1 <<< k) - 1) j acc) v = true →
        ¬ G.Adj (f u) (f v)
  | 0, acc, hacc, v, hv, hb => hacc v hv hb
  | j + 1, acc, hacc, v, hv, hb => by
    apply autoC4Inner_sound ctx r hfm4 hu ha hua j _ _ v hv hb
    intro w hw hbw
    split at hbw
    · exact hacc w hw hbw
    · rename_i hok
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, decide_eq_true_eq,
        beq_iff_eq] at hok
      obtain ⟨⟨hbk, hbu⟩, hab⟩ := hok
      rw [Nat.testBit_or, Bool.or_eq_true] at hbw
      rcases hbw with h1 | h2
      · exact hacc w hw h1
      · intro hadj
        rw [Nat.testBit_and, testBit_rowM E k _ w, Nat.testBit_xor, testBit_allk, testBit_one_shl] at h2
        simp only [hw, decide_true, Bool.true_and, Bool.and_eq_true, Bool.true_bne,
          Bool.not_eq_true', decide_eq_false_iff_not] at h2
        obtain ⟨hbw_e, haw⟩ := h2
        set b := getNbr adj a j
        have hua_ne : u ≠ a := fun h => by rw [h, r.E_irrefl] at hua; cases hua
        have hab_ne : a ≠ b := fun h => by rw [h, r.E_irrefl] at hab; cases hab
        have hbw_ne : b ≠ w := fun h => by rw [h, r.E_irrefl] at hbw_e; cases hbw_e
        have huw_ne : u ≠ w := fun h => by rw [h] at hadj; exact G.irrefl hadj
        have hnd : (u :: [a, b] ++ [w]).Nodup := by
          simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, List.nodup_nil, not_or, not_false_eq_true, or_false, and_true]
          exact ⟨⟨hua_ne, Ne.symm hbu, huw_ne⟩, ⟨hab_ne, haw⟩, hbw_ne⟩
        have hch : (u :: [a, b] ++ [w]).IsChain (fun p q => hasBit E p q = true) := by
          simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
            List.isChain_singleton, and_true]
          exact ⟨hua, hab, hbw_e⟩
        have hlt : ∀ z ∈ [a, b], z < k := by
          intro z hz; rcases List.mem_cons.mp hz with rfl | hz
          · exact ha
          · rcases List.mem_singleton.mp hz with rfl; exact hbk
        obtain ⟨c, hc, hclen⟩ := walk_of_index_path r hu hw hadj [a, b] hlt hnd hch (by simp)
        exact ctx.hnoCyc (f u) c hc (by rw [hclen]; exact hfm4)

private theorem autoC4_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg sat : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg sat f)
    (hfm4 : Nat.testBit fmask 4 = true) {adj u : Nat} (hu : u < k) :
    ∀ (i acc : Nat),
      (∀ v < k, Nat.testBit acc v = true → ¬ G.Adj (f u) (f v)) →
      ∀ v < k, Nat.testBit (autoC4 E adj deg u k (1 <<< k) ((1 <<< k) - 1) i acc) v = true →
        ¬ G.Adj (f u) (f v)
  | 0, acc, hacc, v, hv, hb => hacc v hv hb
  | i + 1, acc, hacc, v, hv, hb => by
    apply autoC4_sound ctx r hfm4 hu i _ _ v hv hb
    intro w hw hbw
    split at hbw
    · exact hacc w hw hbw
    · rename_i hok
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, decide_eq_true_eq] at hok
      exact autoC4Inner_sound ctx r hfm4 hu hok.1 hok.2 _ acc hacc w hw hbw

private theorem autoC5Inner2_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg sat : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg sat f)
    (hfm5 : Nat.testBit fmask 5 = true) {adj u a b : Nat}
    (hu : u < k) (ha : a < k) (hb_k : b < k)
    (hua : hasBit E u a = true) (hab : hasBit E a b = true) (hbu : b ≠ u) :
    ∀ (m acc : Nat),
      (∀ v < k, Nat.testBit acc v = true → ¬ G.Adj (f u) (f v)) →
      ∀ v < k, Nat.testBit (autoC5Inner2 E adj u a b k (1 <<< k) ((1 <<< k) - 1) m acc) v = true →
        ¬ G.Adj (f u) (f v)
  | 0, acc, hacc, v, hv, hb => hacc v hv hb
  | m + 1, acc, hacc, v, hv, hb => by
    apply autoC5Inner2_sound ctx r hfm5 hu ha hb_k hua hab hbu m _ _ v hv hb
    intro w hw hbw
    split at hbw
    · exact hacc w hw hbw
    · rename_i hok
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, decide_eq_true_eq,
        beq_iff_eq] at hok
      obtain ⟨⟨⟨hck, hcu⟩, hca⟩, hbc⟩ := hok
      rw [Nat.testBit_or, Bool.or_eq_true] at hbw
      rcases hbw with h1 | h2
      · exact hacc w hw h1
      · intro hadj
        rw [Nat.testBit_and, testBit_rowM E k _ w, Nat.testBit_xor, testBit_allk,
          Nat.testBit_or, testBit_one_shl, testBit_one_shl] at h2
        simp only [hw, decide_true, Bool.true_and, Bool.and_eq_true, Bool.true_bne,
          Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2
        obtain ⟨hcw, haw, hbw_ne⟩ := h2
        set c := getNbr adj b m
        have hua_ne : u ≠ a := fun h => by rw [h, r.E_irrefl] at hua; cases hua
        have hab_ne : a ≠ b := fun h => by rw [h, r.E_irrefl] at hab; cases hab
        have hbc_ne : b ≠ c := fun h => by rw [h, r.E_irrefl] at hbc; cases hbc
        have hcw_ne : c ≠ w := fun h => by rw [h, r.E_irrefl] at hcw; cases hcw
        have huw_ne : u ≠ w := fun h => by rw [h] at hadj; exact G.irrefl hadj
        have hnd : (u :: [a, b, c] ++ [w]).Nodup := by
          simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, List.nodup_nil, not_or, not_false_eq_true, or_false, and_true]
          exact ⟨⟨hua_ne, Ne.symm hbu, Ne.symm hcu, huw_ne⟩,
            ⟨hab_ne, Ne.symm hca, haw⟩, ⟨hbc_ne, hbw_ne⟩, hcw_ne⟩
        have hch : (u :: [a, b, c] ++ [w]).IsChain (fun p q => hasBit E p q = true) := by
          simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
            List.isChain_singleton, and_true]
          exact ⟨hua, hab, hbc, hcw⟩
        have hlt : ∀ z ∈ [a, b, c], z < k := by
          intro z hz; rcases List.mem_cons.mp hz with rfl | hz
          · exact ha
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact hb_k
            · rcases List.mem_singleton.mp hz with rfl; exact hck
        obtain ⟨cy, hcy, hcylen⟩ := walk_of_index_path r hu hw hadj [a, b, c] hlt hnd hch (by simp)
        exact ctx.hnoCyc (f u) cy hcy (by rw [hcylen]; exact hfm5)

private theorem autoC5Inner1_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg sat : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg sat f)
    (hfm5 : Nat.testBit fmask 5 = true) {adj u a : Nat}
    (hu : u < k) (ha : a < k) (hua : hasBit E u a = true) :
    ∀ (j acc : Nat),
      (∀ v < k, Nat.testBit acc v = true → ¬ G.Adj (f u) (f v)) →
      ∀ v < k, Nat.testBit (autoC5Inner1 E adj deg u a k (1 <<< k) ((1 <<< k) - 1) j acc) v = true →
        ¬ G.Adj (f u) (f v)
  | 0, acc, hacc, v, hv, hb => hacc v hv hb
  | j + 1, acc, hacc, v, hv, hb => by
    apply autoC5Inner1_sound ctx r hfm5 hu ha hua j _ _ v hv hb
    intro w hw hbw
    split at hbw
    · exact hacc w hw hbw
    · rename_i hok
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, decide_eq_true_eq,
        beq_iff_eq] at hok
      exact autoC5Inner2_sound ctx r hfm5 hu ha hok.1.1 hua hok.2 hok.1.2 _ acc hacc w hw hbw

private theorem autoC5_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg sat : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg sat f)
    (hfm5 : Nat.testBit fmask 5 = true) {adj u : Nat} (hu : u < k) :
    ∀ (i acc : Nat),
      (∀ v < k, Nat.testBit acc v = true → ¬ G.Adj (f u) (f v)) →
      ∀ v < k, Nat.testBit (autoC5 E adj deg u k (1 <<< k) ((1 <<< k) - 1) i acc) v = true →
        ¬ G.Adj (f u) (f v)
  | 0, acc, hacc, v, hv, hb => hacc v hv hb
  | i + 1, acc, hacc, v, hv, hb => by
    apply autoC5_sound ctx r hfm5 hu i _ _ v hv hb
    intro w hw hbw
    split at hbw
    · exact hacc w hw hbw
    · rename_i hok
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, decide_eq_true_eq] at hok
      exact autoC5Inner1_sound ctx r hfm5 hu hok.1 hok.2 _ acc hacc w hw hbw

private theorem deg_lt_degree_of_adj_not_in_E {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {k E X deg sat : Nat} {f : Nat → V}
    (r : Labelling G k E X deg sat f) {u v : Nat} (hu : u < k) (hv : v < k)
    (hnotE : hasBit E v u = false) (hadj : G.Adj (f u) (f v)) :
    getDeg deg v + 1 ≤ G.degree (f v) := by
  classical
  rw [r.deg_exact hv]
  let S := (Finset.range k).filter (fun j => hasBit E v j = true)
  have huNot : u ∉ S := fun hm => by
    have := (Finset.mem_filter.mp hm).2; rw [hnotE] at this; cases this
  have hfuNot : f u ∉ S.image f := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩
    have := r.inj (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hu heq
    subst this; exact huNot hj
  have hsub : insert (f u) (S.image f) ⊆ G.neighborFinset (f v) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact (G.mem_neighborFinset _ _).mpr hadj.symm
    · rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
      have hjm := Finset.mem_filter.mp hj
      exact (G.mem_neighborFinset _ _).mpr (r.edge hv (Finset.mem_range.mp hjm.1) hjm.2)
  have hinj : Set.InjOn f S := fun a ha b hb eq =>
    r.inj (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) eq
  calc S.card + 1 = (S.image f).card + 1 := by rw [Finset.card_image_of_injOn hinj]
    _ = (insert (f u) (S.image f)).card := (Finset.card_insert_of_notMem hfuNot).symm
    _ ≤ (G.neighborFinset (f v)).card := Finset.card_le_card hsub
    _ = G.degree (f v) := G.card_neighborFinset_eq_degree (f v)

private theorem inside_neighbor_bound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg sat : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg sat f)
    {u adj cyc : Nat} (hu : u < k)
    (hcyc_sound : ∀ v < k, Nat.testBit cyc v = true → ¬ G.Adj (f u) (f v))
    (s : Finset V) (hs : ∀ w ∈ s, G.Adj (f u) w ∧ ∃ i < k, f i = w) :
    s.card ≤ getDeg deg u +
      ((Finset.range k).filter (fun i =>
        Nat.testBit (calcRem fmask E X adj deg sat u k (1 <<< k) ((1 <<< k) - 1) cyc) i = true)).card := by
  classical
  let p2k := 1 <<< k
  let allk := p2k - 1
  let du := getDeg deg u
  let r0 := allk &&& (allk ^^^ ((1 <<< u) ||| rowM E p2k u ||| rowM X p2k u ||| sat ||| cyc))
  let r1 := if r0 != 0 && Nat.testBit fmask 3 then r0 &&& (allk ^^^ autoC3 E adj u k p2k du 0) else r0
  let r2 := if r1 != 0 && Nat.testBit fmask 4 then r1 &&& (allk ^^^ autoC4 E adj deg u k p2k allk du 0) else r1
  let r3 := calcRem fmask E X adj deg sat u k p2k allk cyc
  change s.card ≤ du + ((Finset.range k).filter (fun i => Nat.testBit r3 i = true)).card
  let SE := (Finset.range k).filter (fun i => hasBit E u i = true)
  let SR := (Finset.range k).filter (fun i => Nat.testBit r3 i = true)
  have hsub : s ⊆ (SE ∪ SR).image f := by
    intro w hw
    obtain ⟨hadj, i, hi, rfl⟩ := hs w hw
    refine Finset.mem_image.mpr ⟨i, Finset.mem_union.mpr ?_, rfl⟩
    by_cases hE : hasBit E u i = true
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hE⟩)
    · right
      have hne_ui : u ≠ i := fun heq => by subst heq; exact G.irrefl hadj
      have hEf : hasBit E u i = false := Bool.eq_false_iff.mpr hE
      have hEf_iu : hasBit E i u = false := by
        have hk64 : k ≤ 64 := le_trans r.hk (by decide)
        rw [r.E_symm (by omega) (by omega)]; exact hEf
      have hXf : hasBit X u i = false := Bool.eq_false_iff.mpr fun h => r.missing hu hi h hadj
      have hSatf : Nat.testBit sat i = false := Bool.eq_false_iff.mpr fun hsati => by
        have h3 := r.sat_ok hi hsati
        have hlt := deg_lt_degree_of_adj_not_in_E r hu hi hEf_iu hadj
        have hdg := ctx.hdeg (f i)
        omega
      have hCf : Nat.testBit cyc i = false := Bool.eq_false_iff.mpr fun h => hcyc_sound i hi h hadj
      have hr0 : Nat.testBit r0 i = true := by
        dsimp only [r0, allk, p2k]
        rw [Nat.testBit_and, Nat.testBit_xor, testBit_allk, Nat.testBit_or, Nat.testBit_or,
          Nat.testBit_or, Nat.testBit_or, testBit_one_shl, testBit_rowM E k u i, testBit_rowM X k u i]
        simp [hi, hne_ui, hEf, hXf, hSatf, hCf]
      have hr1 : Nat.testBit r1 i = true := by
        dsimp only [r1]
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have hc3f : Nat.testBit (autoC3 E adj u k p2k du 0) i = false :=
            Bool.eq_false_iff.mpr fun h => autoC3_sound ctx r hc.2 hu du 0 (fun _ _ hz => by simp at hz) i hi h hadj
          dsimp only [allk, p2k]
          rw [Nat.testBit_and, hr0, Nat.testBit_xor, testBit_allk, hc3f]; simp [hi]
        · exact hr0
      have hr2 : Nat.testBit r2 i = true := by
        dsimp only [r2]
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have hc4f : Nat.testBit (autoC4 E adj deg u k p2k allk du 0) i = false :=
            Bool.eq_false_iff.mpr fun h => autoC4_sound ctx r hc.2 hu du 0 (fun _ _ hz => by simp at hz) i hi h hadj
          dsimp only [allk, p2k]
          rw [Nat.testBit_and, hr1, Nat.testBit_xor, testBit_allk, hc4f]; simp [hi]
        · exact hr1
      have hr3 : Nat.testBit r3 i = true := by
        change Nat.testBit (if r2 != 0 && Nat.testBit fmask 5 then
          r2 &&& (allk ^^^ autoC5 E adj deg u k p2k allk du 0) else r2) i = true
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have hc5f : Nat.testBit (autoC5 E adj deg u k p2k allk du 0) i = false :=
            Bool.eq_false_iff.mpr fun h => autoC5_sound ctx r hc.2 hu du 0 (fun _ _ hz => by simp at hz) i hi h hadj
          dsimp only [allk, p2k]
          rw [Nat.testBit_and, hr2, Nat.testBit_xor, testBit_allk, hc5f]; simp [hi]
        · exact hr2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hr3⟩
  calc s.card ≤ ((SE ∪ SR).image f).card := Finset.card_le_card hsub
    _ ≤ (SE ∪ SR).card := Finset.card_image_le
    _ ≤ SE.card + SR.card := Finset.card_union_le SE SR
    _ = du + SR.card := by dsimp only [du]; rw [r.deg_exact hu]

private theorem updSat_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k E X deg sat : Nat} {f : Nat → V}
    (_r : Labelling G k E X deg sat f)
    {s w : Nat} (hw : w < k)
    (hs : ∀ ⦃i⦄, i < k → Nat.testBit s i = true → 3 ≤ getDeg deg i)
    (hs_bd : s < 1 <<< k) :
    (∀ ⦃i⦄, i < k → Nat.testBit (updSat deg s w) i = true → 3 ≤ getDeg deg i) ∧
    updSat deg s w < 1 <<< k := by
  unfold updSat
  by_cases hc : (getDeg deg w == 3) = true
  · rw [if_pos hc]
    simp only [beq_iff_eq] at hc
    refine ⟨?_, or_lt_shl hs_bd (shl_lt_shl hw)⟩
    intro i hi hb
    rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with h | rfl
    · exact hs hi h
    · omega
  · rw [if_neg hc]; exact ⟨hs, hs_bd⟩

private theorem Labelling.withEdge {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg sat : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg sat f)
    {u v : Nat} (hu : u < k) (hv : v < k) (huv : u ≠ v)
    (hnotE : hasBit E u v = false) (hadj : G.Adj (f u) (f v)) :
    let E' := addEdgeM E u v
    let deg' := deg + (1 <<< (u * 2)) + (1 <<< (v * 2))
    let sat' := updSat deg' (updSat deg' sat u) v
    Labelling G k E' X deg' sat' f := by
  intro E' deg' sat'
  have hk64 : k ≤ 64 := le_trans r.hk (by decide)
  have hnotE_vu : hasBit E v u = false := by rw [r.E_symm (by omega) (by omega)]; exact hnotE
  have hdu : getDeg deg u < 3 := by
    have := deg_lt_degree_of_adj_not_in_E r hv hu hnotE hadj.symm
    have := ctx.hdeg (f u); omega
  have hdv : getDeg deg v < 3 := by
    have := deg_lt_degree_of_adj_not_in_E r hu hv hnotE_vu hadj
    have := ctx.hdeg (f v); omega
  have hE_symm : ∀ ⦃i j⦄, i < 64 → j < 64 → hasBit E' i j = hasBit E' j i := by
    intro i j hi hj
    rw [testBit_addEdgeM E u v i j (by omega) (by omega) hj,
        testBit_addEdgeM E u v j i (by omega) (by omega) hi, r.E_symm hi hj]
    by_cases h1 : u = i <;> by_cases h2 : v = j <;> by_cases h3 : v = i <;> by_cases h4 : u = j <;>
      simp [h1, h2, h3, h4]
  have hE_irrefl : ∀ i, hasBit E' i i = false := by
    intro i
    by_cases hi : i < 64
    · rw [testBit_addEdgeM E u v i i (by omega) (by omega) hi, r.E_irrefl i]
      by_cases h1 : u = i <;> by_cases h2 : v = i <;> simp [h1, h2]
      subst h1; exact huv h2.symm
    · simp only [hasBit, E', addEdgeM, Nat.testBit_or, testBit_one_shl]
      have h0 : Nat.testBit E (i * 64 + i) = false := r.E_irrefl i
      rw [h0]
      have hne1 : u * 64 + v ≠ i * 64 + i := by omega
      have hne2 : v * 64 + u ≠ i * 64 + i := by omega
      simp [hne1, hne2]
  have hE_bound : ∀ ⦃i j⦄, i < 64 → j < 64 → hasBit E' i j = true → i < k ∧ j < k := by
    intro i j hi hj hb
    rw [testBit_addEdgeM E u v i j (by omega) (by omega) hj] at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact r.E_bound hi hj h
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
  have hdeg_ex : ∀ ⦃i⦄, i < k → getDeg deg' i = ((Finset.range k).filter (fun j => hasBit E' i j = true)).card := by
    intro i hi
    rw [getDeg_add_slot deg u v huv hdu hdv i, r.deg_exact hi]
    let S := (Finset.range k).filter (fun j => hasBit E i j = true)
    let S' := (Finset.range k).filter (fun j => hasBit E' i j = true)
    by_cases hiu : i = u
    · subst hiu
      simp only [↓reduceIte, huv, add_zero]
      change S.card + 1 = S'.card
      have hEq : S' = insert v S := by
        ext j; simp only [S', S, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hjk, hb⟩
          rw [testBit_addEdgeM E i v i j (by omega) (by omega) (by omega)] at hb
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, true_and] at hb
          rcases hb with (h | rfl) | ⟨hvi, _⟩
          · exact Or.inr ⟨hjk, h⟩
          · exact Or.inl rfl
          · exact (huv hvi.symm).elim
        · rintro (hjv | ⟨hjk, hb⟩)
          · refine ⟨hjv ▸ hv, ?_⟩
            rw [hjv, testBit_addEdgeM E i v i v (by omega) (by omega) (by omega)]; simp
          · refine ⟨hjk, ?_⟩
            rw [testBit_addEdgeM E i v i j (by omega) (by omega) (by omega)]; simp [hb]
      have hvNot : v ∉ S := fun hm => by have := (Finset.mem_filter.mp hm).2; rw [hnotE] at this; cases this
      rw [hEq, Finset.card_insert_of_notMem hvNot]
    · by_cases hiv : i = v
      · subst hiv
        simp only [hiu, ↓reduceIte, add_zero]
        change S.card + 1 = S'.card
        have hEq : S' = insert u S := by
          ext j; simp only [S', S, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨hjk, hb⟩
            rw [testBit_addEdgeM E u i i j (by omega) (by omega) (by omega)] at hb
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, true_and] at hb
            rcases hb with (h | ⟨hui, _⟩) | rfl
            · exact Or.inr ⟨hjk, h⟩
            · exact (huv hui).elim
            · exact Or.inl rfl
          · rintro (hju | ⟨hjk, hb⟩)
            · refine ⟨hju ▸ hu, ?_⟩
              rw [hju, testBit_addEdgeM E u i i u (by omega) (by omega) (by omega)]; simp
            · refine ⟨hjk, ?_⟩
              rw [testBit_addEdgeM E u i i j (by omega) (by omega) (by omega)]; simp [hb]
        have huNot : u ∉ S := fun hm => by have := (Finset.mem_filter.mp hm).2; rw [hnotE_vu] at this; cases this
        rw [hEq, Finset.card_insert_of_notMem huNot]
      · simp only [hiu, hiv, ↓reduceIte, add_zero]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hjk, hb⟩
          refine ⟨hjk, ?_⟩
          rw [testBit_addEdgeM E u v i j (by omega) (by omega) (by omega)]; simp [hb]
        · rintro ⟨hjk, hb⟩
          rw [testBit_addEdgeM E u v i j (by omega) (by omega) (by omega)] at hb
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            Ne.symm hiu, Ne.symm hiv, false_and, or_false] at hb
          exact ⟨hjk, hb⟩
  have hdeg_zero : ∀ ⦃i⦄, k ≤ i → i < 48 → getDeg deg' i = 0 := by
    intro i hik hi48
    rw [getDeg_add_slot deg u v huv hdu hdv i, r.deg_zero hik hi48,
      if_neg (by omega), if_neg (by omega)]
  have hsat_base : ∀ ⦃i⦄, i < k → Nat.testBit sat i = true → 3 ≤ getDeg deg' i := by
    intro i hi hbs
    rw [getDeg_add_slot deg u v huv hdu hdv i]
    have := r.sat_ok hi hbs; omega
  have rBase : Labelling G k E' X deg' sat f := by
    refine ⟨r.hk, r.inj, ?_, hE_symm, hE_irrefl, hE_bound, r.missing, r.X_bound,
      hdeg_ex, hdeg_zero, hsat_base, r.sat_bound⟩
    intro i j hi hj hb
    rw [testBit_addEdgeM E u v i j (by omega) (by omega) (by omega)] at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact r.edge hi hj h
    · exact hadj
    · exact hadj.symm
  obtain ⟨hsu, hbu⟩ := updSat_sound rBase hu rBase.sat_ok rBase.sat_bound
  obtain ⟨hsv, hbv⟩ := updSat_sound rBase hv hsu hbu
  exact ⟨rBase.hk, rBase.inj, rBase.edge, rBase.E_symm, rBase.E_irrefl, rBase.E_bound,
    rBase.missing, rBase.X_bound, rBase.deg_exact, rBase.deg_zero, hsv, hbv⟩

private theorem Labelling.withoutEdge {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k E X deg sat : Nat} {f : Nat → V}
    (r : Labelling G k E X deg sat f)
    {u v : Nat} (hu : u < k) (hv : v < k) (hnadj : ¬ G.Adj (f u) (f v)) :
    Labelling G k E (addEdgeM X u v) deg sat f := by
  have hk64 : k ≤ 64 := le_trans r.hk (by decide)
  refine ⟨r.hk, r.inj, r.edge, r.E_symm, r.E_irrefl, r.E_bound, ?_, ?_,
    r.deg_exact, r.deg_zero, r.sat_ok, r.sat_bound⟩
  · intro i j hi hj hb
    rw [testBit_addEdgeM X u v i j (by omega) (by omega) (by omega)] at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact r.missing hi hj h
    · exact hnadj
    · exact fun e => hnadj e.symm
  · intro i j hi hj hb
    rw [testBit_addEdgeM X u v i j (by omega) (by omega) hj] at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact r.X_bound hi hj h
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩

private theorem Labelling.grow {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg sat : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg sat f)
    {u : Nat} (hu : u < k) (hk1 : k + 1 ≤ 48)
    (v : V) (hadj : G.Adj (f u) v) (hfresh : ∀ i < k, f i ≠ v) :
    let E' := addEdgeM E u k
    let deg' := deg + (1 <<< (u * 2)) + (1 <<< (k * 2))
    let sat' := updSat deg' sat u
    ∃ g, (∀ i < k, g i = f i) ∧ Labelling G (k + 1) E' X deg' sat' g := by
  intro E' deg' sat'
  let g (i : Nat) := if i = k then v else f i
  have hsame : ∀ i < k, g i = f i := fun i hi => if_neg (by omega)
  have hlast : g k = v := if_pos rfl
  have hk_shl : 1 <<< k < 1 <<< (k + 1) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
  have rLift : Labelling G (k + 1) E X deg sat g := by
    refine ⟨hk1, ?_, ?_, r.E_symm, r.E_irrefl, ?_, ?_, ?_, ?_,
      fun i hi hi48 => r.deg_zero (by omega) hi48, ?_, lt_trans r.sat_bound hk_shl⟩
    · intro i j hi hj eq
      by_cases ei : i = k <;> by_cases ej : j = k
      · omega
      · subst ei; rw [hlast, hsame j (by omega)] at eq; exact (hfresh j (by omega) eq.symm).elim
      · subst ej; rw [hsame i (by omega), hlast] at eq; exact (hfresh i (by omega) eq).elim
      · exact r.inj (by omega) (by omega) (by simpa only [hsame i (by omega), hsame j (by omega)] using eq)
    · intro i j hi hj hb
      obtain ⟨hik, hjk⟩ := r.E_bound (by omega) (by omega) hb
      rw [hsame i hik, hsame j hjk]; exact r.edge hik hjk hb
    · intro i j hi hj hb
      obtain ⟨hik, hjk⟩ := r.E_bound hi hj hb; exact ⟨by omega, by omega⟩
    · intro i j hi hj hb
      obtain ⟨hik, hjk⟩ := r.X_bound (by omega) (by omega) hb
      rw [hsame i hik, hsame j hjk]; exact r.missing hik hjk hb
    · intro i j hi hj hb
      obtain ⟨hik, hjk⟩ := r.X_bound hi hj hb; exact ⟨by omega, by omega⟩
    · intro i hi
      by_cases ei : i = k
      · subst ei
        rw [r.deg_zero le_rfl (by omega)]
        symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j hj hb
        have hjk : j < i + 1 := Finset.mem_range.mp hj
        have := (r.E_bound (by omega) (by omega) hb).1; omega
      · have hik : i < k := by omega
        rw [r.deg_exact hik]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · intro ⟨hjk, hb⟩; exact ⟨by omega, hb⟩
        · intro ⟨hjk, hb⟩; exact ⟨(r.E_bound (by omega) (by omega) hb).2, hb⟩
    · intro i hi hb
      by_cases ei : i = k
      · subst ei; rw [testBit_of_lt_shl r.sat_bound le_rfl] at hb; cases hb
      · exact r.sat_ok (by omega) hb
  have hnotE : hasBit E u k = false := Bool.eq_false_iff.mpr fun h => by
    have := (r.E_bound (by omega) (by omega) h).2; omega
  have rEdge := rLift.withEdge ctx (u := u) (v := k) (by omega) (Nat.lt_succ_self k) (by omega) hnotE
    (by simpa only [hsame u hu, hlast] using hadj)
  have hsat_lifted : ∀ ⦃i⦄, i < k + 1 → Nat.testBit sat i = true → 3 ≤ getDeg deg' i := by
    intro i hi hb
    have hlt_k : i < k := by
      by_contra hge
      have := testBit_of_lt_shl r.sat_bound (by omega : k ≤ i)
      rw [this] at hb; cases hb
    have hsat_i := r.sat_ok hlt_k hb
    have hnotE_ku : hasBit E k u = false := by
      rw [r.E_symm (by omega) (by omega)]; exact hnotE
    have hdu : getDeg deg u < 3 := by
      have := deg_lt_degree_of_adj_not_in_E rLift (by omega : k < k + 1) (by omega : u < k + 1)
        hnotE (by simpa only [hsame u hu, hlast] using hadj.symm)
      have := ctx.hdeg (g u); omega
    have hdk : getDeg deg k < 3 := by rw [r.deg_zero le_rfl (by omega)]; omega
    rw [getDeg_add_slot deg u k (by omega) hdu hdk i]; omega
  obtain ⟨hsu, hbu⟩ := updSat_sound rEdge (by omega : u < k + 1) hsat_lifted (lt_trans r.sat_bound hk_shl)
  exact ⟨g, hsame, rEdge.hk, rEdge.inj, rEdge.edge, rEdge.E_symm, rEdge.E_irrefl, rEdge.E_bound,
    rEdge.missing, rEdge.X_bound, rEdge.deg_exact, rEdge.deg_zero, hsu, hbu⟩

private theorem need_fresh {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg sat : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg sat f)
    {u adj cyc : Nat} (hu : u < k)
    (hcyc_sound : ∀ v < k, Nat.testBit cyc v = true → ¬ G.Adj (f u) (f v))
    (hdu : getDeg deg u < 3)
    (hfew : popLt (calcRem fmask E X adj deg sat u k (1 <<< k) ((1 <<< k) - 1) cyc)
      (3 - getDeg deg u) = true) :
    ∃ v : V, G.Adj (f u) v ∧ ∀ i < k, f i ≠ v := by
  classical
  have h3 : G.degree (f u) = 3 := ctx.hdeg (f u)
  by_contra hnone
  push Not at hnone
  have hcnt := inside_neighbor_bound ctx r (adj := adj) hu hcyc_sound (G.neighborFinset (f u))
    (fun w hw => ⟨(G.mem_neighborFinset _ _).mp hw, hnone w ((G.mem_neighborFinset _ _).mp hw)⟩)
  rw [G.card_neighborFinset_eq_degree] at hcnt
  have hlt := popLt_sound (k := k) hfew
  omega

private theorem room_contradiction {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg sat N : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg sat f)
    (hN : Fintype.card V ≤ N)
    {u adj cyc : Nat} (hu : u < k)
    (hcyc_sound : ∀ v < k, Nat.testBit cyc v = true → ¬ G.Adj (f u) (f v))
    (hduN : getDeg deg u + (N - k) < 3)
    (hfew : popLt (calcRem fmask E X adj deg sat u k (1 <<< k) ((1 <<< k) - 1) cyc)
      (3 - getDeg deg u - (N - k)) = true) : False := by
  classical
  have h3 : G.degree (f u) = 3 := ctx.hdeg (f u)
  let s := (Finset.range k).image f
  let t := G.neighborFinset (f u)
  have hcnt := inside_neighbor_bound ctx r (adj := adj) hu hcyc_sound (t ∩ s) (fun w hw => by
      rcases Finset.mem_inter.mp hw with ⟨he, hs⟩
      rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
      exact ⟨(G.mem_neighborFinset _ _).mp he, i, Finset.mem_range.mp hi, rfl⟩)
  have hs_card : s.card = k := by
    rw [Finset.card_image_of_injOn (fun a ha b hb eq => r.inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) eq),
      Finset.card_range]
  have houter := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ t) (Finset.Subset.refl s))
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, hs_card] at houter
  have hdecomp := Finset.card_sdiff_add_card_inter t s
  have hcard : t.card = G.degree (f u) := G.card_neighborFinset_eq_degree (f u)
  have hlt := popLt_sound (k := k) hfew
  omega

private theorem checkPairsWF_sound (k : Nat) (needNe : Bool) (ps : List (Nat × Nat))
    (h : checkPairsWF k needNe ps = true) :
    ∀ p ∈ ps, p.1 < k ∧ p.2 < k ∧ (needNe = true → p.1 ≠ p.2) := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [checkPairsWF, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, bne_iff_ne] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨h.1.1.1, h.1.1.2, fun hne => ?_⟩
      rcases h.1.2 with hf | hneq
      · rw [hne] at hf; cases hf
      · exact hneq
    · exact ih h.2 q hq

private theorem checkPerm_sound (k permBits : Nat) :
    ∀ (n seen : Nat), checkPerm k permBits n seen = true →
      (∀ i < n, let pi := (permBits / (1 <<< (i * 6))) % 64
        pi < k ∧ Nat.testBit seen pi = false) ∧
      (∀ i j, i < n → j < n →
        (permBits / (1 <<< (i * 6))) % 64 = (permBits / (1 <<< (j * 6))) % 64 → i = j)
  | 0, _, _ => ⟨fun _ h => by omega, fun _ _ h => by omega⟩
  | n + 1, seen, h => by
    simp only [checkPerm, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨hpn, hns⟩, hrest⟩ := h
    set pn := (permBits / (1 <<< (n * 6))) % 64
    obtain ⟨hmem, hinj⟩ := checkPerm_sound k permBits n (seen ||| (1 <<< pn)) hrest
    refine ⟨?_, ?_⟩
    · intro i hi
      by_cases ein : i = n
      · subst ein; exact ⟨hpn, hns⟩
      · obtain ⟨h1, h2⟩ := hmem i (by omega)
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at h2
        exact ⟨h1, h2.1⟩
    · intro i j hi hj eq
      by_cases ei : i = n <;> by_cases ej : j = n
      · omega
      · subst ei
        have h2 := (hmem j (by omega)).2
        rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2
        exact (h2.2 eq).elim
      · subst ej
        have h2 := (hmem i (by omega)).2
        rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2
        exact (h2.2 eq.symm).elim
      · exact hinj i j (by omega) (by omega) eq

private theorem checkPairsPerm_sound (M permBits : Nat) (ps : List (Nat × Nat))
    (h : checkPairsPerm M permBits ps = true) :
    ∀ p ∈ ps, hasBit M ((permBits / (1 <<< (p.1 * 6))) % 64) ((permBits / (1 <<< (p.2 * 6))) % 64) = true := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [checkPairsPerm, Bool.and_eq_true] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact ih h.2 q hq

private theorem buildMask_sound {k : Nat} (hk : k ≤ 48)
    (ps : List (Nat × Nat)) (hp : ∀ p ∈ ps, p.1 < k ∧ p.2 < k) (M0 : Nat)
    (hM0_bound : ∀ i j, i < 64 → j < 64 → hasBit M0 i j = true → i < k ∧ j < k)
    (P : Nat → Nat → Prop) (hPsym : ∀ a b, P a b → P b a)
    (hM0_P : ∀ i j, i < k → j < k → hasBit M0 i j = true → P i j)
    (hps_P : ∀ p ∈ ps, P p.1 p.2) :
    let M := buildMask ps M0
    (∀ i j, i < 64 → j < 64 → hasBit M i j = true → i < k ∧ j < k) ∧
    (∀ i j, i < k → j < k → hasBit M i j = true → P i j) := by
  induction ps generalizing M0 with
  | nil => exact ⟨hM0_bound, hM0_P⟩
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    have hab := hp (a, b) (by simp)
    have hPab := hps_P (a, b) (by simp)
    apply ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (addEdgeM M0 a b)
    · intro i j hi hj hb
      rw [testBit_addEdgeM M0 a b i j (by omega) (by omega) hj] at hb
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · exact hM0_bound i j hi hj h
      · exact hab
      · exact ⟨hab.2, hab.1⟩
    · intro i j hi hj hb
      rw [testBit_addEdgeM M0 a b i j (by omega) (by omega) (by omega)] at hb
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · exact hM0_P i j hi hj h
      · exact hPab
      · exact hPsym a b hPab
    · intro q hq; exact hps_P q (List.mem_cons_of_mem _ hq)

private theorem buildInitE_labelling {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k X : Nat} {f : Nat → V} (ctx : Context G fmask)
    (ps : List (Nat × Nat))
    (hp : ∀ p ∈ ps, p.1 < k ∧ p.2 < k ∧ p.1 ≠ p.2 ∧ G.Adj (f p.1) (f p.2))
    (E0 adj0 deg0 sat0 : Nat)
    (r0 : Labelling G k E0 X deg0 sat0 f) :
    let res := buildInitE ps E0 adj0 deg0
    ∃ sat, Labelling G k res.1 X res.2.2 sat f := by
  induction ps generalizing E0 adj0 deg0 sat0 with
  | nil => exact ⟨sat0, r0⟩
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    have hab := hp (a, b) (by simp)
    simp only [buildInitE]
    by_cases hhas : hasBit E0 a b = true
    · rw [if_pos hhas]
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) E0 adj0 deg0 sat0 r0
    · rw [if_neg hhas]
      have hf : hasBit E0 a b = false := Bool.eq_false_iff.mpr hhas
      have r1 := r0.withEdge ctx hab.1 hab.2.1 hab.2.2.1 hf hab.2.2.2
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        (addEdgeM E0 a b) (addAdjEdge adj0 deg0 a b).1 (deg0 + (1 <<< (a * 2)) + (1 <<< (b * 2))) _ r1

private theorem initSat_labelling {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k E X deg sat : Nat} {f : Nat → V}
    (r : Labelling G k E X deg sat f) :
    ∀ (m acc : Nat), m ≤ k →
      (∀ ⦃i⦄, i < k → Nat.testBit acc i = true → 3 ≤ getDeg deg i) →
      acc < 1 <<< k →
      (∀ ⦃i⦄, i < k → Nat.testBit (initSat deg m acc) i = true → 3 ≤ getDeg deg i) ∧
      initSat deg m acc < 1 <<< k
  | 0, acc, _, hok, hbd => ⟨hok, hbd⟩
  | m + 1, acc, hm, hok, hbd => by
    obtain ⟨h1, h2⟩ := updSat_sound r (by omega : m < k) hok hbd
    exact initSat_labelling r m (updSat deg acc m) (by omega) h1 h2

private theorem goalLabelling_of_map {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask : Nat} (ctx : Context G fmask) (g : DecGoal) (hwf : checkGoalWF g = true)
    (f : Nat → V)
    (hinj : ∀ ⦃i j⦄, i < g.k → j < g.k → f i = f j → i = j)
    (hE : ∀ p ∈ g.edges, G.Adj (f p.1) (f p.2))
    (hX : ∀ p ∈ g.nonedges, ¬ G.Adj (f p.1) (f p.2)) :
    let res := buildInitE g.edges 0 0 0
    let X := buildMask g.nonedges 0
    let sat := initSat res.2.2 g.k 0
    Labelling G g.k res.1 X res.2.2 sat f := by
  unfold checkGoalWF at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨hgk, hEwf⟩, hXwf⟩ := hwf
  have hEp := checkPairsWF_sound g.k true g.edges hEwf
  have hXp := checkPairsWF_sound g.k false g.nonedges hXwf
  have hXres := buildMask_sound hgk g.nonedges (fun p hp => ⟨(hXp p hp).1, (hXp p hp).2.1⟩) 0
    (fun _ _ _ _ h => by simp [hasBit] at h) (fun a b => ¬ G.Adj (f a) (f b))
    (fun _ _ h e => h e.symm) (fun _ _ _ _ h => by simp [hasBit] at h) hX
  have r0 : Labelling G g.k 0 (buildMask g.nonedges 0) 0 0 f := by
    refine ⟨hgk, hinj, fun _ _ _ _ h => by simp [hasBit] at h,
      fun _ _ _ _ => by simp [hasBit], fun _ => by simp [hasBit],
      fun _ _ _ _ h => by simp [hasBit] at h, hXres.2, hXres.1,
      ?_, fun _ _ _ => by simp [getDeg],
      fun _ _ h => by simp at h, by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.two_pow_pos g.k⟩
    intro i _
    simp [getDeg, hasBit]
  obtain ⟨_, rE⟩ := buildInitE_labelling ctx g.edges
    (fun p hp => ⟨(hEp p hp).1, (hEp p hp).2.1, (hEp p hp).2.2 rfl, hE p hp⟩) 0 0 0 0 r0
  obtain ⟨hsat_ok, hsat_bd⟩ := initSat_labelling rE g.k 0 le_rfl (fun _ _ h => by simp at h)
    (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.two_pow_pos g.k)
  exact ⟨rE.hk, rE.inj, rE.edge, rE.E_symm, rE.E_irrefl, rE.E_bound,
    rE.missing, rE.X_bound, rE.deg_exact, rE.deg_zero, hsat_ok, hsat_bd⟩

private theorem verifyStream_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N fmask curIdx : Nat} {gt : RT}
    (ctx : Context G fmask) (hN : Fintype.card V ≤ N)
    (hprev : ∀ eid < curIdx, ∀ gb, gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE g.edges 0 0 0
      let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False) :
    ∀ (fuel k E X adj deg sat bs : Nat) (f : Nat → V),
      Labelling G k E X deg sat f →
      (verifyStream N fmask curIdx gt fuel k E X adj deg sat bs).isSome = true → False
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [verifyStream] at h
  | fuel + 1, k, E, X, adj, deg, sat, bs, f, r, h => by
    unfold verifyStream at h
    dsimp only at h
    by_cases hop0 : (bs % 4 == 0) = true
    · rw [if_pos hop0] at h
      by_cases hcond : (decide ((bs / 4) % 64 < k) && decide (((bs / 4) / 64) % 64 < k) &&
          (((bs / 4) % 64) != (((bs / 4) / 64) % 64)) && !hasBit E ((bs / 4) % 64) (((bs / 4) / 64) % 64)) = true
      · rw [if_pos hcond] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne] at hcond
        obtain ⟨⟨⟨hu, hv⟩, huv⟩, hnotE⟩ := hcond
        set u := (bs / 4) % 64
        set v := (bs / 4 / 64) % 64
        set bs2 := bs / 4 / 4096
        cases hres : verifyStream N fmask curIdx gt fuel k (addEdgeM E u v) X
            (addAdjEdge adj deg u v).1 (addAdjEdge adj deg u v).2
            (updSat (addAdjEdge adj deg u v).2 (updSat (addAdjEdge adj deg u v).2 sat u) v) bs2 with
        | none => rw [hres] at h; simp at h
        | some bs3 =>
          rw [hres] at h
          by_cases hadj : G.Adj (f u) (f v)
          · exact verifyStream_sound ctx hN hprev fuel k _ X
              (addAdjEdge adj deg u v).1 (addAdjEdge adj deg u v).2 _ bs2 f
              (r.withEdge ctx hu hv huv hnotE hadj) (by simpa [addAdjEdge] using congrArg Option.isSome hres)
          · exact verifyStream_sound ctx hN hprev fuel k E (addEdgeM X u v) adj deg sat bs3 f
              (r.withoutEdge hu hv hadj) h
      · rw [if_neg hcond] at h; simp at h
    · rw [if_neg hop0] at h
      by_cases hop12 : ((bs % 4 == 1) || (bs % 4 == 2)) = true
      · rw [if_pos hop12] at h
        set u := (bs / 4) % 64
        set bs2 := bs / 4 / 64
        by_cases hu : decide (u < k) = true
        · rw [if_pos hu] at h
          simp only [decide_eq_true_eq] at hu
          set rwRes := readWits fmask E adj u k (1 <<< k) (1 <<< k - 1) 32 0 bs2
          have hcyc_sound : ∀ v < k, Nat.testBit rwRes.1 v = true → ¬ G.Adj (f u) (f v) :=
            readWits_sound ctx r hu 32 0 bs2 (fun _ _ hz => by simp at hz)
          by_cases hop2 : (bs % 4 == 2) = true
          · rw [if_pos hop2] at h
            by_cases hst : (decide (getDeg deg u + (N - k) < 3) &&
                popLt (calcRem fmask E X adj deg sat u k (1 <<< k) (1 <<< k - 1) rwRes.1)
                  (3 - getDeg deg u - (N - k))) = true
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
              exact room_contradiction ctx r hN (adj := adj) hu hcyc_sound hst.1 hst.2
            · rw [if_neg hst] at h; simp at h
          · rw [if_neg hop2] at h
            by_cases hgr : (decide (k + 1 ≤ 48) && decide (getDeg deg u < 3) &&
                popLt (calcRem fmask E X adj deg sat u k (1 <<< k) (1 <<< k - 1) rwRes.1)
                  (3 - getDeg deg u)) = true
            · rw [if_pos hgr] at h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hgr
              obtain ⟨⟨hk1, hdu⟩, hfew⟩ := hgr
              obtain ⟨v, hadj, hfresh⟩ := need_fresh ctx r (adj := adj) hu hcyc_sound hdu hfew
              obtain ⟨g, _, rg⟩ := r.grow ctx hu hk1 v hadj hfresh
              exact verifyStream_sound ctx hN hprev fuel (k + 1) _ X _ _ _ _ g rg h
            · rw [if_neg hgr] at h; simp at h
        · rw [if_neg hu] at h; simp at h
      · rw [if_neg hop12] at h
        set eid := (bs / 4) % 4096
        set bs2 := bs / 4 / 4096
        by_cases heid_lt : decide (eid < curIdx) = true
        · rw [if_pos heid_lt] at h
          simp only [decide_eq_true_eq] at heid_lt
          cases hgt : gt.get eid with
          | none => rw [hgt] at h; simp at h
          | some gb =>
            rw [hgt] at h
            dsimp only at h
            set g := decodeGoal gb
            set permBits := bs2 % (1 <<< (6 * g.k))
            by_cases hchk : (checkGoalWF g &&
                checkPerm k permBits g.k 0 &&
                checkPairsPerm E permBits g.edges &&
                checkPairsPerm X permBits g.nonedges) = true
            · simp only [Bool.and_eq_true] at hchk
              obtain ⟨⟨⟨hwf, hperm⟩, hEp⟩, hXp⟩ := hchk
              obtain ⟨hpmem, hpinj⟩ := checkPerm_sound k permBits g.k 0 hperm
              let f' (i : Nat) := f ((permBits / (1 <<< (i * 6))) % 64)
              have hwf' := hwf
              unfold checkGoalWF at hwf'
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf'
              obtain ⟨⟨_, hEwf⟩, hXwf⟩ := hwf'
              have hEwf' := checkPairsWF_sound g.k true g.edges hEwf
              have hXwf' := checkPairsWF_sound g.k false g.nonedges hXwf
              have rg := goalLabelling_of_map ctx g hwf f'
                (fun i j hi hj eq => hpinj i j hi hj (r.inj (hpmem i hi).1 (hpmem j hj).1 eq))
                (fun p hp => r.edge (hpmem p.1 (hEwf' p hp).1).1 (hpmem p.2 (hEwf' p hp).2.1).1
                  (checkPairsPerm_sound E permBits g.edges hEp p hp))
                (fun p hp => r.missing (hpmem p.1 (hXwf' p hp).1).1 (hpmem p.2 (hXwf' p hp).2.1).1
                  (checkPairsPerm_sound X permBits g.nonedges hXp p hp))
              exact hprev eid heid_lt gb hgt f' rg
            · rw [if_neg hchk] at h; simp at h
        · rw [if_neg heid_lt] at h; simp at h

theorem verifyRange_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N fmask : Nat} {gt : RT}
    (ctx : Context G fmask) (hN : Fintype.card V ≤ N) :
    ∀ (lo : Nat) (sbs : List Nat),
      (∀ eid < lo, ∀ gb, gt.get eid = some gb →
        let g := decodeGoal gb
        let res := buildInitE g.edges 0 0 0
        let X := buildMask g.nonedges 0
        let sat := initSat res.2.2 g.k 0
        ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False) →
      verifyRange N fmask gt lo sbs = true →
      ∀ eid < lo + sbs.length, ∀ gb, gt.get eid = some gb →
        let g := decodeGoal gb
        let res := buildInitE g.edges 0 0 0
        let X := buildMask g.nonedges 0
        let sat := initSat res.2.2 g.k 0
        ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False
  | lo, [], hprev, _, eid, heid => hprev eid (by simpa using heid)
  | lo, sb :: rest, hprev, hok, eid, heid => by
    unfold verifyRange at hok
    cases hgt : gt.get lo with
    | none => rw [hgt] at hok; cases hok
    | some gb0 =>
      rw [hgt] at hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨_, hrest_all⟩ := hok
      cases hst : verifyStream N fmask lo gt 256 (decodeGoal gb0).k
          (buildInitE (decodeGoal gb0).edges 0 0 0).1
          (buildMask (decodeGoal gb0).nonedges 0)
          (buildInitE (decodeGoal gb0).edges 0 0 0).2.1
          (buildInitE (decodeGoal gb0).edges 0 0 0).2.2
          (initSat (buildInitE (decodeGoal gb0).edges 0 0 0).2.2 (decodeGoal gb0).k 0) sb with
      | none => rw [hst] at hrest_all; cases hrest_all
      | some _ =>
        rw [hst] at hrest_all
        have hlo_ref : ∀ gb, gt.get lo = some gb →
            let g := decodeGoal gb
            let res := buildInitE g.edges 0 0 0
            let X := buildMask g.nonedges 0
            let sat := initSat res.2.2 g.k 0
            ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := by
          intro gb hgb g res X sat f rf
          rw [hgt, Option.some.injEq] at hgb; subst hgb
          exact verifyStream_sound ctx hN hprev 256 _ _ _ _ _ _ sb f rf (by rw [hst]; rfl)
        have hprev' : ∀ e < lo + 1, ∀ gb, gt.get e = some gb →
            let g := decodeGoal gb
            let res := buildInitE g.edges 0 0 0
            let X := buildMask g.nonedges 0
            let sat := initSat res.2.2 g.k 0
            ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := by
          intro e he
          by_cases ee : e = lo
          · subst ee; exact hlo_ref
          · exact hprev e (by omega)
        exact verifyRange_sound ctx hN (lo + 1) rest hprev' hrest_all eid (by simp at heid ⊢; omega)

end CoreSoundness

/-! Root-embedding soundness theorems for cubic targets -/

section RootEmbeddings

def lexPairs (k : Nat) (p : Nat → Nat → Bool) : List (Nat × Nat) :=
  (List.range k).flatMap fun i =>
    ((List.range k).filter fun j => decide (i < j) && p i j).map fun j => (i, j)

private theorem mem_lexPairs {k : Nat} {p : Nat → Nat → Bool} {q : Nat × Nat}
    (hq : q ∈ lexPairs k p) : q.1 < k ∧ q.2 < k ∧ q.1 < q.2 ∧ p q.1 q.2 = true := by
  simp only [lexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with ⟨i, hi, j, ⟨hj, hij, hpij⟩, rfl⟩
  exact ⟨hi, hj, hij, hpij⟩

private theorem exists_third_nbr {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {v a b : V} (hd : G.degree v = 3) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    ∃ c : V, G.Adj v c ∧ c ≠ a ∧ c ≠ b := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (G.mem_neighborFinset v _).mpr ha
    · exact (G.mem_neighborFinset v _).mpr hb
  have hcard : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
  have hlt : ({a, b} : Finset V).card < (G.neighborFinset v).card := by
    rw [hcard, G.card_neighborFinset_eq_degree, hd]; omega
  obtain ⟨c, hcN, hcNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcNot
  exact ⟨c, (G.mem_neighborFinset v c).mp hcN, hcNot.1, hcNot.2⟩

private theorem exists_two_other_nbrs {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {v a : V} (hd : G.degree v = 3) (ha : G.Adj v a) :
    ∃ b c : V, G.Adj v b ∧ G.Adj v c ∧ b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  classical
  have h1 : 1 < ((G.neighborFinset v).erase a).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v a).mpr ha), G.card_neighborFinset_eq_degree, hd]
    omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp h1
  obtain ⟨hba, hbN⟩ := Finset.mem_erase.mp hb
  obtain ⟨hca, hcN⟩ := Finset.mem_erase.mp hc
  exact ⟨b, c, (G.mem_neighborFinset v b).mp hbN, (G.mem_neighborFinset v c).mp hcN, hba, hca, hbc⟩

private theorem adj_eq_of_three_nbrs {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {v a b c w : V} (hd : G.degree v = 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (hw : G.Adj v w) :
    w = a ∨ w = b ∨ w = c := by
  classical
  let s : Finset V := {a, b, c}
  have hs_sub : s ⊆ G.neighborFinset v := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (G.mem_neighborFinset v _).mpr ha
    · exact (G.mem_neighborFinset v _).mpr hb
    · exact (G.mem_neighborFinset v _).mpr hc
  have hs_card : s.card = 3 := by
    have haNot : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
    rw [show s = insert a {b, c} from rfl, Finset.card_insert_of_notMem haNot, Finset.card_pair hbc]
  have hs_eq : s = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hs_sub (by rw [G.card_neighborFinset_eq_degree, hd, hs_card])
  have hwS : w ∈ s := hs_eq.symm ▸ (G.mem_neighborFinset v w).mpr hw
  simpa only [s, Finset.mem_insert, Finset.mem_singleton] using hwS

private theorem walk_support_isChain {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.support.IsChain G.Adj
  | _, _, .nil => List.IsChain.singleton _
  | _, _, .cons h p => by
    have ih := walk_support_isChain p
    cases p with
    | nil => simp [h]
    | cons h2 p2 => exact List.IsChain.cons_cons h ih

private theorem cycle_to_func {V : Type*} {G : SimpleGraph V} {w : V} {L : Nat}
    (c : G.Walk w w) (hc : c.IsCycle) (hlen : c.length = L) (hL : 3 ≤ L) :
    ∃ v : Fin L → V, Function.Injective v ∧
      ∀ i : Fin L, G.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  have hsup_len : c.support.length = L + 1 := by rw [Walk.length_support, hlen]
  have htail_len : c.support.tail.length = L := by rw [List.length_tail, hsup_len]; omega
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hch : c.support.IsChain G.Adj := walk_support_isChain c
  have hhead : c.support[0]'(by omega) = w := by
    cases c with | nil => simp at hlen; omega | cons _ _ => rfl
  have hlast : c.support[L]'(by omega) = w := by
    have hne : c.support ≠ [] := Walk.support_ne_nil c
    have hgl : c.support.getLast hne = w := Walk.getLast_support c
    calc c.support[L]'(by omega) = c.support[c.support.length - 1]'(by omega) := by congr 1; omega
      _ = c.support.getLast hne := (List.getLast_eq_getElem hne).symm
      _ = w := hgl
  let v : Fin L → V := fun i => c.support.tail[i.1]'(by omega)
  have hv_eq : ∀ (i : Nat) (hi : i < L), v ⟨i, hi⟩ = c.support[i + 1]'(by omega) := fun i hi =>
    List.getElem_tail (l := c.support) (i := i) (by omega)
  refine ⟨v, ?_, ?_⟩
  · intro i j hij
    have hidx := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
    exact Fin.ext (Fin.mk.inj hidx)
  · intro i
    have hch_idx := List.isChain_iff_getElem.mp hch
    by_cases hlast_i : i.1 + 1 < L
    · have hmod : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt hlast_i
      have h1 := hv_eq i.1 i.2
      have h2 := hv_eq (i.1 + 1) hlast_i
      have h3 : v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = v ⟨i.1 + 1, hlast_i⟩ := by
        congr 1; exact Fin.ext hmod
      rw [h1, h3, h2]
      exact hch_idx (i.1 + 1) (by omega)
    · have hi_eq : i.1 = L - 1 := by omega
      have hmod : (i.1 + 1) % L = 0 := by rw [hi_eq, show L - 1 + 1 = L by omega, Nat.mod_self]
      have h1 := hv_eq i.1 i.2
      have h2 := hv_eq 0 (by omega)
      have h3 : v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = v ⟨0, by omega⟩ := by
        congr 1; exact Fin.ext hmod
      rw [h1, h3, h2]
      have h01 : G.Adj (c.support[0]'(by omega)) (c.support[1]'(by omega)) := hch_idx 0 (by omega)
      have hL_eq : c.support[i.1 + 1]'(by omega) = c.support[0]'(by omega) :=
        calc c.support[i.1 + 1]'(by omega) = c.support[L]'(by omega) := by congr 1; omega
          _ = w := hlast
          _ = c.support[0]'(by omega) := hhead.symm
      rw [hL_eq]
      exact h01

/-! Context constructors for each forbidden cycle mask -/

private theorem testBit_eq_true_lt {m n k : Nat} (hm : m < 2 ^ k) (h : Nat.testBit m n = true) : n < k := by
  by_contra hge
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ n)))
  rw [h] at this; cases this

theorem context_of_g7 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧ c.length ≠ 8 ∧ c.length ≠ 16) :
    Context G 0x10178 := by
  refine ⟨hdeg, fun w c hc hbit => ?_⟩
  have hlt : c.length < 17 := testBit_eq_true_lt (by decide : 0x10178 < 2 ^ 17) hbit
  have hmem : ∀ n < 17, Nat.testBit 0x10178 n = true →
      n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 16 := by decide
  have hcases := hmem c.length hlt hbit
  have h := hno w c hc
  rcases hcases with h1 | h1 | h1 | h1 | h1 | h1
  · exact h.1 h1
  · exact h.2.1 h1
  · exact h.2.2.1 h1
  · exact h.2.2.2.1 h1
  · exact h.2.2.2.2.1 h1
  · exact h.2.2.2.2.2 h1

theorem context_of_g6c7 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8) :
    Context G 0x00138 := by
  refine ⟨hdeg, fun w c hc hbit => ?_⟩
  have hlt : c.length < 9 := testBit_eq_true_lt (by decide : 0x00138 < 2 ^ 9) hbit
  have hmem : ∀ n < 9, Nat.testBit 0x00138 n = true → n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8 := by decide
  have hcases := hmem c.length hlt hbit
  have h := hno w c hc
  rcases hcases with h1 | h1 | h1 | h1
  · exact h.1 h1
  · exact h.2.1 h1
  · exact h.2.2.1 h1
  · exact h.2.2.2 h1

theorem context_of_g6c9 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 7 ∧ c.length ≠ 8) :
    Context G 0x001b8 := by
  refine ⟨hdeg, fun w c hc hbit => ?_⟩
  have hlt : c.length < 9 := testBit_eq_true_lt (by decide : 0x001b8 < 2 ^ 9) hbit
  have hmem : ∀ n < 9, Nat.testBit 0x001b8 n = true → n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 8 := by decide
  have hcases := hmem c.length hlt hbit
  have h := hno w c hc
  rcases hcases with h1 | h1 | h1 | h1 | h1
  · exact h.1 h1
  · exact h.2.1 h1
  · exact h.2.2.1 h1
  · exact h.2.2.2.1 h1
  · exact h.2.2.2.2 h1

theorem context_of_g6c11 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 7 ∧ c.length ≠ 8 ∧ c.length ≠ 9) :
    Context G 0x003b8 := by
  refine ⟨hdeg, fun w c hc hbit => ?_⟩
  have hlt : c.length < 10 := testBit_eq_true_lt (by decide : 0x003b8 < 2 ^ 10) hbit
  have hmem : ∀ n < 10, Nat.testBit 0x003b8 n = true →
      n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by decide
  have hcases := hmem c.length hlt hbit
  have h := hno w c hc
  rcases hcases with h1 | h1 | h1 | h1 | h1 | h1
  · exact h.1 h1
  · exact h.2.1 h1
  · exact h.2.2.1 h1
  · exact h.2.2.2.1 h1
  · exact h.2.2.2.2.1 h1
  · exact h.2.2.2.2.2 h1

theorem context_of_g5 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 8) :
    Context G 0x00118 := by
  refine ⟨hdeg, fun w c hc hbit => ?_⟩
  have hlt : c.length < 9 := testBit_eq_true_lt (by decide : 0x00118 < 2 ^ 9) hbit
  have hmem : ∀ n < 9, Nat.testBit 0x00118 n = true → n = 3 ∨ n = 4 ∨ n = 8 := by decide
  have hcases := hmem c.length hlt hbit
  have h := hno w c hc
  rcases hcases with h1 | h1 | h1
  · exact h.1 h1
  · exact h.2.1 h1
  · exact h.2.2 h1

theorem context_of_tritf {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) :
    Context G 0x10110 := by
  refine ⟨hdeg, fun w c hc hbit => ?_⟩
  have hlt : c.length < 17 := testBit_eq_true_lt (by decide : 0x10110 < 2 ^ 17) hbit
  have hmem : ∀ n < 17, Nat.testBit 0x10110 n = true → n = 4 ∨ n = 8 ∨ n = 16 := by decide
  have hcases := hmem c.length hlt hbit
  have h := hno w c hc
  rcases hcases with h1 | h1 | h1
  · exact h.1 h1
  · exact h.2.1 h1
  · exact h.2.2 h1

/-! Root Family 1: Depth-3 Moore tree + C7 edge (g7_ge_38) -/

def g7Par : Nat → Nat
  | 1 | 2 | 3 => 0
  | 4 | 5 => 1
  | 6 | 7 => 2
  | 8 | 9 => 3
  | 10 | 11 => 4
  | 12 | 13 => 5
  | 14 | 15 => 6
  | 16 | 17 => 7
  | 18 | 19 => 8
  | 20 | 21 => 9
  | _ => 0

def g7TreeAdj (i j : Nat) : Bool :=
  (0 < j && j < 22 && g7Par j == i) || (0 < i && i < 22 && g7Par i == j)

def g7RootGoal : DecGoal :=
  { k := 22,
    edges := lexPairs 22 (fun i j => g7TreeAdj i j || (i == 10 && j == 14)),
    nonedges := [] }

private def g7Anc : Nat → List Nat
  | 0 => [0]
  | n + 1 =>
    if n + 1 < 22 then
      let p := g7Par (n + 1)
      (n + 1) :: (if p == 0 then [0] else
        let pp := g7Par p
        p :: (if pp == 0 then [0] else [pp, 0]))
    else [0]

private def g7Path (i j : Nat) : List Nat :=
  let ai := g7Anc i
  let aj := g7Anc j
  let rec splitUp : List Nat → List Nat
    | [] => []
    | x :: xs => if x ∈ aj then [x] else x :: splitUp xs
  let up := splitUp ai
  let lca := up.getLastD 0
  let rec dropAfter : List Nat → List Nat
    | [] => []
    | x :: xs => if x == lca then [] else x :: dropAfter xs
  up ++ (dropAfter aj).reverse

private theorem g7Path_props :
    ∀ i : Fin 22, ∀ j : Fin 22, i ≠ j →
      let p := g7Path i.1 j.1
      p.head? = some i.1 ∧
      p.getLast? = some j.1 ∧
      p.Nodup ∧
      (∀ z ∈ p, z < 22) ∧
      p.IsChain (fun a b => g7TreeAdj a b = true) ∧
      2 ≤ p.length ∧ p.length ≤ 7 := by decide

private theorem g7Path_len3_form :
    ∀ i : Fin 22, ∀ j : Fin 22, i ≠ j → (g7Path i.1 j.1).length = 3 →
      (0 < i.1 ∧ 0 < j.1 ∧ g7Par i.1 = g7Par j.1) ∨
      (0 < i.1 ∧ 0 < g7Par i.1 ∧ g7Par (g7Par i.1) = j.1) ∨
      (0 < j.1 ∧ 0 < g7Par j.1 ∧ g7Par (g7Par j.1) = i.1) := by decide

private theorem g7Path_tail_shorter :
    ∀ i : Fin 22, ∀ j : Fin 22, i ≠ j →
      ∀ a ∈ (g7Path i.1 j.1).tail, ∀ b ∈ (g7Path i.1 j.1).tail, a ≠ b →
        (g7Path a b).length < (g7Path i.1 j.1).length := by decide

private theorem g7_tree_inj {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 0x10178) (f : Nat → V)
    (hEdge : ∀ i, 0 < i → i < 22 → G.Adj (f i) (f (g7Par i)))
    (hSib : ∀ i j, 0 < i → i < 22 → 0 < j → j < 22 → i ≠ j → g7Par i = g7Par j → f i ≠ f j)
    (hGrand : ∀ i, 0 < i → i < 22 → 0 < g7Par i → f i ≠ f (g7Par (g7Par i))) :
    ∀ ⦃i j⦄, i < 22 → j < 22 → f i = f j → i = j := by
  have hAdj : ∀ a b, g7TreeAdj a b = true → G.Adj (f a) (f b) := by
    intro a b h
    unfold g7TreeAdj at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hb0, hb22⟩, rfl⟩ | ⟨⟨ha0, ha22⟩, rfl⟩
    · exact (hEdge b hb0 hb22).symm
    · exact hEdge a ha0 ha22
  have hMapCh : ∀ l : List Nat, l.IsChain (fun a b => g7TreeAdj a b = true) → (l.map f).IsChain G.Adj := by
    intro l
    induction l with
    | nil => intro _; exact List.IsChain.nil
    | cons a tl ih =>
      cases tl with
      | nil => intro _; exact List.IsChain.singleton (f a)
      | cons b rest =>
        intro hc
        rw [List.isChain_cons_cons] at hc
        exact List.IsChain.cons_cons (hAdj a b hc.1) (ih hc.2)
  have hNoCol : ∀ d : Nat, ∀ (i j : Fin 22), i ≠ j → (g7Path i.1 j.1).length ≤ d → f i.1 ≠ f j.1 := by
    intro d
    induction d with
    | zero =>
      intro i j hij hle
      have := (g7Path_props i j hij).2.2.2.2.2.1; omega
    | succ d ih =>
      intro i j hij hle hfeq
      obtain ⟨hhead, hlast, hnd, hlt, hch, hge2, hle7⟩ := g7Path_props i j hij
      set p := g7Path i.1 j.1 with hp_def
      have hlen_ne2 : p.length ≠ 2 := by
        intro h2
        cases hp : p with
        | nil => rw [hp] at h2; simp at h2
        | cons a tl =>
          cases tl with
          | nil => rw [hp] at h2; simp at h2
          | cons b tl2 =>
            cases tl2 with
            | cons _ _ => rw [hp] at h2; simp at h2
            | nil =>
              rw [hp] at hhead hlast hch
              simp only [List.head?_cons, Option.some.injEq] at hhead
              simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
              rw [List.isChain_cons_cons] at hch
              have hadj := hAdj a b hch.1
              rw [hhead, hlast, hfeq] at hadj
              exact G.irrefl hadj
      have hlen_ne3 : p.length ≠ 3 := by
        intro h3
        rcases g7Path_len3_form i j hij h3 with ⟨hi0, hj0, hsp⟩ | ⟨hi0, hp0, hgp⟩ | ⟨hj0, hp0, hgp⟩
        · exact hSib i.1 j.1 hi0 i.2 hj0 j.2 (fun h => hij (Fin.ext h)) hsp hfeq
        · exact hGrand i.1 hi0 i.2 hp0 (hgp.symm ▸ hfeq)
        · exact hGrand j.1 hj0 j.2 hp0 (hgp.symm ▸ hfeq.symm)
      have hge4 : 4 ≤ p.length := by omega
      cases hp : p with
      | nil => rw [hp] at hge4; simp at hge4
      | cons a tl =>
        rw [hp] at hhead hlast hnd hlt hch hge4 hle7 hle
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have htl_ne : tl ≠ [] := by intro h; rw [h] at hge4; simp at hge4
        have htl_last : tl.getLast htl_ne = j.1 := by
          have h1 : (i.1 :: tl).getLast? = tl.getLast? := by
            cases tl with | nil => exact (htl_ne rfl).elim | cons _ _ => rfl
          rw [h1, List.getLast?_eq_some_getLast htl_ne, Option.some.injEq] at hlast
          exact hlast
        let mid := tl.dropLast
        have htl_eq : tl = mid ++ [j.1] := by rw [← htl_last]; exact (List.dropLast_concat_getLast htl_ne).symm
        have hmid_len : mid.length + 2 = (i.1 :: tl).length := by
          simp only [mid, List.length_dropLast]
          simp only [List.length_cons] at hge4 ⊢; omega
        have htl_nd : tl.Nodup := (List.nodup_cons.mp hnd).2
        have hmap_nd : (tl.map f).Nodup := by
          refine htl_nd.map_on fun x hx y hy hxy => ?_
          by_contra hne
          have hx22 : x < 22 := hlt x (List.mem_cons_of_mem _ hx)
          have hy22 : y < 22 := hlt y (List.mem_cons_of_mem _ hy)
          have hsh : (g7Path x y).length < (i.1 :: tl).length := by
            have := g7Path_tail_shorter i j hij x (by rw [← hp_def, hp]; exact hx) y (by rw [← hp_def, hp]; exact hy) hne
            simpa [← hp_def, hp] using this
          exact ih ⟨x, hx22⟩ ⟨y, hy22⟩ (fun h => hne (Fin.mk.inj h)) (show (g7Path x y).length ≤ d by omega) hxy
        have hmap_ch : (f i.1 :: (mid.map f) ++ [f i.1]).IsChain G.Adj := by
          have h1 := hMapCh (i.1 :: tl) hch
          rw [htl_eq] at h1
          simpa [List.map_cons, List.map_append, List.cons_append, hfeq] using h1
        have hnd_ring : (mid.map f ++ [f i.1]).Nodup := by
          rw [htl_eq] at hmap_nd
          simpa [List.map_append, hfeq] using hmap_nd
        obtain ⟨cy, hcy, hcylen⟩ := exists_cycle_of_ring (f i.1) (mid.map f) hnd_ring (by simp; omega) hmap_ch
        have hlen_bd : 3 ≤ cy.length ∧ cy.length ≤ 6 := by simp at hcylen; omega
        have hbit : Nat.testBit 0x10178 cy.length = true := by
          have hall : ∀ n, 3 ≤ n → n ≤ 6 → Nat.testBit 0x10178 n = true := by decide
          exact hall cy.length hlen_bd.1 hlen_bd.2
        exact ctx.hnoCyc (f i.1) cy hcy hbit
  intro i j hi hj hfeq
  by_contra hne
  exact hNoCol 7 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hne (Fin.mk.inj h))
    (g7Path_props ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hne (Fin.mk.inj h))).2.2.2.2.2.2 hfeq

private theorem g7Sib_lt :
    ∀ i : Fin 22, ∀ j : Fin 22, 0 < i.1 → i.1 < j.1 → g7Par i.1 = g7Par j.1 →
      (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 3) ∨ (i.1 = 2 ∧ j.1 = 3) ∨
      (i.1 = 4 ∧ j.1 = 5) ∨ (i.1 = 6 ∧ j.1 = 7) ∨ (i.1 = 8 ∧ j.1 = 9) ∨
      (i.1 = 10 ∧ j.1 = 11) ∨ (i.1 = 12 ∧ j.1 = 13) ∨ (i.1 = 14 ∧ j.1 = 15) ∨
      (i.1 = 16 ∧ j.1 = 17) ∨ (i.1 = 18 ∧ j.1 = 19) ∨ (i.1 = 20 ∧ j.1 = 21) := by decide

theorem g7_card_ge_of_root {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N : Nat} {gt : RT} {r0 : Nat}
    (ctx : Context G 0x10178)
    (hC7 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7)
    (hr0 : ∃ gb0, gt.get r0 = some gb0 ∧ decodeGoal gb0 = g7RootGoal)
    (href : Fintype.card V ≤ N → ∀ gb, gt.get r0 = some gb →
      let g := decodeGoal gb
      let res := buildInitE g.edges 0 0 0
      let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False) :
    N + 1 ≤ Fintype.card V := by
  by_contra hlt
  have hN : Fintype.card V ≤ N := by omega
  obtain ⟨w0, cy, hcy, hlen⟩ := hC7
  obtain ⟨v, hvinj, hvadj⟩ := cycle_to_func cy hcy hlen (by decide)
  have hv01 : G.Adj (v 0) (v 1) := hvadj 0
  have hv12 : G.Adj (v 1) (v 2) := hvadj 1
  have hv23 : G.Adj (v 2) (v 3) := hvadj 2
  have hv34 : G.Adj (v 3) (v 4) := hvadj 3
  have hv45 : G.Adj (v 4) (v 5) := hvadj 4
  have hv56 : G.Adj (v 5) (v 6) := hvadj 5
  have hv60 : G.Adj (v 6) (v 0) := hvadj 6
  obtain ⟨u3, hu3a, hu3_1, hu3_6⟩ := exists_third_nbr (ctx.hdeg (v 0)) (fun h => by cases hvinj h) hv01 hv60.symm
  obtain ⟨u5, hu5a, hu5_0, hu5_2⟩ := exists_third_nbr (ctx.hdeg (v 1)) (fun h => by cases hvinj h) hv01.symm hv12
  obtain ⟨u7, hu7a, hu7_0, hu7_5⟩ := exists_third_nbr (ctx.hdeg (v 6)) (fun h => by cases hvinj h) hv60 hv56.symm
  obtain ⟨u8, u9, hu8a, hu9a, hu8_0, hu9_0, hu89⟩ := exists_two_other_nbrs (ctx.hdeg u3) hu3a.symm
  obtain ⟨u11, hu11a, hu11_1, hu11_3⟩ := exists_third_nbr (ctx.hdeg (v 2)) (fun h => by cases hvinj h) hv12.symm hv23
  obtain ⟨u12, u13, hu12a, hu13a, hu12_1, hu13_1, hu1213⟩ := exists_two_other_nbrs (ctx.hdeg u5) hu5a.symm
  obtain ⟨u15, hu15a, hu15_6, hu15_4⟩ := exists_third_nbr (ctx.hdeg (v 5)) (fun h => by cases hvinj h) hv56 hv45.symm
  obtain ⟨u16, u17, hu16a, hu17a, hu16_6, hu17_6, hu1617⟩ := exists_two_other_nbrs (ctx.hdeg u7) hu7a.symm
  obtain ⟨u18, u19, hu18a, hu19a, hu18_3, hu19_3, hu1819⟩ := exists_two_other_nbrs (ctx.hdeg u8) hu8a.symm
  obtain ⟨u20, u21, hu20a, hu21a, hu20_3, hu21_3, hu2021⟩ := exists_two_other_nbrs (ctx.hdeg u9) hu9a.symm
  let f : Nat → V
    | 0 => v 0 | 1 => v 1 | 2 => v 6 | 3 => u3
    | 4 => v 2 | 5 => u5 | 6 => v 5 | 7 => u7 | 8 => u8 | 9 => u9
    | 10 => v 3 | 11 => u11 | 12 => u12 | 13 => u13 | 14 => v 4 | 15 => u15
    | 16 => u16 | 17 => u17 | 18 => u18 | 19 => u19 | 20 => u20 | _ => u21
  have hEdge : ∀ i, 0 < i → i < 22 → G.Adj (f i) (f (g7Par i)) := by
    intro i hi0 hi22
    match i with
    | 0 => omega
    | 1 => exact hv01.symm
    | 2 => exact hv60
    | 3 => exact hu3a.symm
    | 4 => exact hv12.symm
    | 5 => exact hu5a.symm
    | 6 => exact hv56
    | 7 => exact hu7a.symm
    | 8 => exact hu8a.symm
    | 9 => exact hu9a.symm
    | 10 => exact hv23.symm
    | 11 => exact hu11a.symm
    | 12 => exact hu12a.symm
    | 13 => exact hu13a.symm
    | 14 => exact hv45
    | 15 => exact hu15a.symm
    | 16 => exact hu16a.symm
    | 17 => exact hu17a.symm
    | 18 => exact hu18a.symm
    | 19 => exact hu19a.symm
    | 20 => exact hu20a.symm
    | 21 => exact hu21a.symm
    | _ + 22 => omega
  have hSib : ∀ i j, 0 < i → i < 22 → 0 < j → j < 22 → i ≠ j → g7Par i = g7Par j → f i ≠ f j := by
    have hSibLt : ∀ i j, 0 < i → i < 22 → j < 22 → i < j → g7Par i = g7Par j → f i ≠ f j := by
      intro i j hi0 hi22 hj22 hij hpar
      have hvp : ∀ {a b : Fin 7}, a ≠ b → v a ≠ v b := fun hab h => hab (hvinj h)
      rcases g7Sib_lt ⟨i, hi22⟩ ⟨j, hj22⟩ hi0 hij hpar with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hvp (by decide)
      · exact hu3_1.symm
      · exact hu3_6.symm
      · exact hu5_2.symm
      · exact hu7_5.symm
      · exact hu89
      · exact hu11_3.symm
      · exact hu1213
      · exact hu15_4.symm
      · exact hu1617
      · exact hu1819
      · exact hu2021
    intro i j hi0 hi22 hj0 hj22 hij hpar
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hSibLt i j hi0 hi22 hj22 hlt hpar
    · exact (hSibLt j i hj0 hj22 hi22 hgt hpar.symm).symm
  have hGrand : ∀ i, 0 < i → i < 22 → 0 < g7Par i → f i ≠ f (g7Par (g7Par i)) := by
    intro i hi0 hi22 hp0
    have hvp : ∀ {a b : Fin 7}, a ≠ b → v a ≠ v b := fun hab h => hab (hvinj h)
    match i with
    | 0 | 1 | 2 | 3 => simp [g7Par] at hp0
    | 4 => exact hvp (by decide)
    | 5 => exact hu5_0
    | 6 => exact hvp (by decide)
    | 7 => exact hu7_0
    | 8 => exact hu8_0
    | 9 => exact hu9_0
    | 10 => exact hvp (by decide)
    | 11 => exact hu11_1
    | 12 => exact hu12_1
    | 13 => exact hu13_1
    | 14 => exact hvp (by decide)
    | 15 => exact hu15_6
    | 16 => exact hu16_6
    | 17 => exact hu17_6
    | 18 => exact hu18_3
    | 19 => exact hu19_3
    | 20 => exact hu20_3
    | 21 => exact hu21_3
    | _ + 22 => omega
  have hinj := g7_tree_inj ctx f hEdge hSib hGrand
  obtain ⟨gb0, hgt0, hdec0⟩ := hr0
  have hwf0 : checkGoalWF g7RootGoal = true := by decide
  have rf := goalLabelling_of_map ctx g7RootGoal hwf0 f hinj
    (fun p hp => by
      obtain ⟨hp1, hp2, hlt12, hpred⟩ := mem_lexPairs hp
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpred
      rcases hpred with ht | ⟨h1, h2⟩
      · unfold g7TreeAdj at ht
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
        rcases ht with ⟨⟨hb0, hb22⟩, hpar⟩ | ⟨⟨ha0, ha22⟩, hpar⟩
        · rw [← hpar]; exact (hEdge p.2 hb0 hb22).symm
        · rw [← hpar]; exact hEdge p.1 ha0 ha22
      · rw [h1, h2]; exact hv34)
    (fun _ hp => by simp [g7RootGoal] at hp)
  have href0 := href hN gb0 hgt0
  dsimp only at href0; rw [hdec0] at href0
  exact href0 f rf

/-! Root Family 2: Induced C_L + distinct outer neighbors split (g5, g6c7, g6c9, g6c11) -/

def cycleRootA (L d : Nat) : DecGoal :=
  { k := 2 * L,
    edges := lexPairs (2 * L) (fun i j =>
      (decide (i < L) && decide (j < L) && ((i + 1) % L == j || (j + 1) % L == i)) ||
      (decide (i < L) && (j == L + i)) ||
      (i == L && j == L + d)),
    nonedges := [] }

def cycleRootB (L d : Nat) : DecGoal :=
  { k := 2 * L + 2,
    edges := lexPairs (2 * L + 2) (fun i j =>
      (decide (i < L) && decide (j < L) && ((i + 1) % L == j || (j + 1) % L == i)) ||
      (decide (i < L) && (j == L + i)) ||
      (i == L && (j == 2 * L || j == 2 * L + 1))),
    nonedges := lexPairs (2 * L + 2) (fun i j =>
      decide (L ≤ i) && decide (i < 2 * L) && decide (L ≤ j) && decide (j < 2 * L) &&
      ((i - L + d) % L == j - L || (j - L + d) % L == i - L)) }

private def arcNodes (L start : Nat) : Nat → List Nat
  | 0 => [start % L]
  | s + 1 => (start % L) :: arcNodes L (start + 1) s

private theorem arcNodes_length (L start s : Nat) : (arcNodes L start s).length = s + 1 := by
  induction s generalizing start with
  | zero => rfl
  | succ s ih => simp [arcNodes, ih]

private theorem arcNodes_head (L start s : Nat) : (arcNodes L start s).head? = some (start % L) := by
  cases s <;> rfl

private theorem arcNodes_last (L start s : Nat) : (arcNodes L start s).getLast? = some ((start + s) % L) := by
  induction s generalizing start with
  | zero => simp [arcNodes]
  | succ s ih =>
    have hne : arcNodes L (start + 1) s ≠ [] := by intro h; have := arcNodes_length L (start + 1) s; rw [h] at this; simp at this
    simp only [arcNodes, List.getLast?_cons_of_ne_nil hne]
    rw [ih (start + 1), show start + 1 + s = start + (s + 1) by omega]

private theorem arcNodes_mem {L start s x : Nat} (hx : x ∈ arcNodes L start s) :
    ∃ t ≤ s, x = (start + t) % L := by
  induction s generalizing start with
  | zero =>
    simp only [arcNodes, List.mem_singleton] at hx
    exact ⟨0, le_rfl, by simpa using hx⟩
  | succ s ih =>
    simp only [arcNodes, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨t, ht, rfl⟩ := ih hx
      exact ⟨t + 1, by omega, by congr 1; omega⟩

private theorem arcNodes_nodup {L start s : Nat} (hs : s < L) : (arcNodes L start s).Nodup := by
  have hL : 0 < L := by omega
  induction s generalizing start with
  | zero => exact List.nodup_singleton _
  | succ s ih =>
    refine List.nodup_cons.mpr ⟨?_, ih (by omega)⟩
    intro hmem
    obtain ⟨t, ht, heq⟩ := arcNodes_mem hmem
    have h1 : (start + (t + 1)) % L = start % L := by
      rw [show start + (t + 1) = start + 1 + t by omega]; exact heq.symm
    have h2 : (start + (t + 1)) % L = (start % L + (t + 1)) % L := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : t + 1 < L)]
    rw [h2] at h1
    have hsm : start % L < L := Nat.mod_lt start hL
    by_cases hsum : start % L + (t + 1) < L
    · rw [Nat.mod_eq_of_lt hsum] at h1; omega
    · have hsub : (start % L + (t + 1)) % L = start % L + (t + 1) - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h1; omega

private theorem arcNodes_chain {V : Type*} {G : SimpleGraph V} {L : Nat} (hL : 0 < L)
    (v : Fin L → V) (hvadj : ∀ i : Fin L, G.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩)) :
    ∀ (start s : Nat), ((arcNodes L start s).map (fun x => v ⟨x % L, Nat.mod_lt _ hL⟩)).IsChain G.Adj
  | start, 0 => List.IsChain.singleton _
  | start, s + 1 => by
    have ih := arcNodes_chain hL v hvadj (start + 1) s
    cases hs : arcNodes L (start + 1) s with
    | nil => have := arcNodes_length L (start + 1) s; rw [hs] at this; simp at this
    | cons b tl =>
      have hb : b = (start + 1) % L := by
        have hh := arcNodes_head L (start + 1) s; rw [hs] at hh; simpa using hh
      subst hb
      rw [hs] at ih
      simp only [arcNodes, hs, List.map_cons, List.isChain_cons_cons] at ih ⊢
      refine ⟨?_, ih⟩
      have ha := hvadj ⟨start % L, Nat.mod_lt _ hL⟩
      have hmod1 : (start % L) % L = start % L := Nat.mod_mod start L
      have hmod2 : (start % L + 1) % L = ((start + 1) % L) % L := by
        rw [Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simpa [hmod1, hmod2] using ha

private theorem arc_exists_cycle_chord {V : Type*} {G : SimpleGraph V} {L : Nat} (hL : 3 ≤ L)
    (v : Fin L → V) (hvinj : Function.Injective v)
    (hvadj : ∀ i : Fin L, G.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (start s : Nat) (hs2 : 2 ≤ s) (hsL : s < L)
    (hchord : G.Adj (v ⟨start % L, Nat.mod_lt _ (by omega)⟩) (v ⟨(start + s) % L, Nat.mod_lt _ (by omega)⟩)) :
    ∃ c : G.Walk (v ⟨start % L, Nat.mod_lt _ (by omega)⟩) (v ⟨start % L, Nat.mod_lt _ (by omega)⟩),
      c.IsCycle ∧ c.length = s + 1 := by
  have hL0 : 0 < L := by omega
  let fv : Nat → V := fun x => v ⟨x % L, Nat.mod_lt _ hL0⟩
  have hfv_inj : ∀ x ∈ arcNodes L start s, ∀ y ∈ arcNodes L start s, fv x = fv y → x = y := by
    intro x hx y hy hxy
    obtain ⟨tx, _, rfl⟩ := arcNodes_mem hx
    obtain ⟨ty, _, rfl⟩ := arcNodes_mem hy
    have := Fin.mk.inj (hvinj hxy)
    simpa [Nat.mod_mod] using this
  let nodes := arcNodes L start s
  have hlen : nodes.length = s + 1 := arcNodes_length L start s
  have hhead : nodes.head? = some (start % L) := arcNodes_head L start s
  have hlast : nodes.getLast? = some ((start + s) % L) := arcNodes_last L start s
  have hnd : (nodes.map fv).Nodup := (arcNodes_nodup hsL).map_on hfv_inj
  have hch : (nodes.map fv).IsChain G.Adj := arcNodes_chain hL0 v hvadj start s
  cases hn : nodes with
  | nil => rw [hn] at hlen; simp at hlen
  | cons a tl =>
    rw [hn] at hlen hhead hlast hnd hch
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    have htl_ne : tl ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
    have htl_last : tl.getLast htl_ne = (start + s) % L := by
      have h1 : (start % L :: tl).getLast? = tl.getLast? := by
        cases tl with | nil => exact (htl_ne rfl).elim | cons _ _ => rfl
      rw [h1, List.getLast?_eq_some_getLast htl_ne, Option.some.injEq] at hlast; exact hlast
    have hring_nd : (tl.map fv ++ [fv (start % L)]).Nodup := by
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [List.nodup_append]
      exact ⟨hnd.2, List.nodup_singleton _, fun x hx y hy eq => by
        simp only [List.mem_singleton] at hy; subst hy; subst eq; exact hnd.1 hx⟩
    have hring_ch : (fv (start % L) :: tl.map fv ++ [fv (start % L)]).IsChain G.Adj := by
      have hne_m : (fv (start % L) :: tl.map fv) ≠ [] := List.cons_ne_nil _ _
      have hgl : (fv (start % L) :: tl.map fv).getLast hne_m = fv ((start + s) % L) := by
        rw [List.getLast_cons (by simp [htl_ne]), List.getLast_map (by simp [htl_ne]), htl_last]
      have hconcat := List.isChain_append.mpr ⟨by simpa using hch, List.IsChain.singleton (fv (start % L)),
        fun x hx y hy => by
          rw [List.getLast?_eq_some_getLast hne_m, Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, hgl, ← hy]
          simpa [fv, Nat.mod_mod] using hchord.symm⟩
      simpa [List.cons_append] using hconcat
    have hfvs : fv (start % L) = v ⟨start % L, Nat.mod_lt _ hL0⟩ := by simp [fv]
    rw [hfvs] at hring_nd hring_ch
    obtain ⟨c, hc, hclen⟩ := exists_cycle_of_ring (v ⟨start % L, Nat.mod_lt _ hL0⟩) (tl.map fv) hring_nd (by simp at hlen ⊢; omega) hring_ch
    exact ⟨c, hc, by simp at hlen hclen; omega⟩

private theorem arc_exists_cycle_one_ext {V : Type*} {G : SimpleGraph V} {L : Nat} (hL : 3 ≤ L)
    (v : Fin L → V) (hvinj : Function.Injective v)
    (hvadj : ∀ i : Fin L, G.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (start s : Nat) (hs1 : 1 ≤ s) (hsL : s < L) (z : V) (hz_out : ∀ i : Fin L, z ≠ v i)
    (hz1 : G.Adj z (v ⟨start % L, Nat.mod_lt _ (by omega)⟩))
    (hz2 : G.Adj z (v ⟨(start + s) % L, Nat.mod_lt _ (by omega)⟩)) :
    ∃ c : G.Walk z z, c.IsCycle ∧ c.length = s + 2 := by
  have hL0 : 0 < L := by omega
  let fv : Nat → V := fun x => v ⟨x % L, Nat.mod_lt _ hL0⟩
  have hfv_inj : ∀ x ∈ arcNodes L start s, ∀ y ∈ arcNodes L start s, fv x = fv y → x = y := by
    intro x hx y hy hxy
    obtain ⟨_, _, rfl⟩ := arcNodes_mem hx
    obtain ⟨_, _, rfl⟩ := arcNodes_mem hy
    have := Fin.mk.inj (hvinj hxy); simpa [Nat.mod_mod] using this
  let vs := (arcNodes L start s).map fv
  have hvs_len : vs.length = s + 1 := by simp [vs, arcNodes_length]
  have hvs_ne : vs ≠ [] := by intro h; rw [h] at hvs_len; simp at hvs_len
  have hvs_nd : vs.Nodup := (arcNodes_nodup hsL).map_on hfv_inj
  have hvs_ch : vs.IsChain G.Adj := arcNodes_chain hL0 v hvadj start s
  have hz_nmem : z ∉ vs := by
    intro hm; simp only [vs, List.mem_map] at hm
    rcases hm with ⟨x, _, hx⟩; exact hz_out _ hx.symm
  have hring_nd : (vs ++ [z]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hvs_nd, List.nodup_singleton z, fun a ha b hb eq => by
      simp only [List.mem_singleton] at hb; subst hb; subst eq; exact hz_nmem ha⟩
  have hvs_head : vs.head? = some (v ⟨start % L, Nat.mod_lt _ hL0⟩) := by
    simp only [vs, List.head?_map, arcNodes_head, Option.map_some, fv, Nat.mod_mod]
  have hvs_last : vs.getLast? = some (v ⟨(start + s) % L, Nat.mod_lt _ hL0⟩) := by
    simp only [vs, List.getLast?_map, arcNodes_last, Option.map_some, fv, Nat.mod_mod]
  have hch1 : (z :: vs).IsChain G.Adj := by
    cases hvs : vs with
    | nil => exact (hvs_ne hvs).elim
    | cons a tl =>
      rw [hvs] at hvs_head hvs_ch
      simp only [List.head?_cons, Option.some.injEq] at hvs_head; subst hvs_head
      exact List.isChain_cons_cons.mpr ⟨hz1, hvs_ch⟩
  have hring_ch : (z :: vs ++ [z]).IsChain G.Adj := by
    have hne1 : (z :: vs) ≠ [] := List.cons_ne_nil _ _
    have hgl : (z :: vs).getLast? = some (v ⟨(start + s) % L, Nat.mod_lt _ hL0⟩) := by
      cases hvs : vs with
      | nil => exact (hvs_ne hvs).elim
      | cons a tl => rw [hvs] at hvs_last; simpa using hvs_last
    have hconcat := List.isChain_append.mpr ⟨hch1, List.IsChain.singleton z, fun x hx y hy => by
      rw [hgl, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]; exact hz2.symm⟩
    simpa [List.cons_append] using hconcat
  obtain ⟨c, hc, hclen⟩ := exists_cycle_of_ring z vs hring_nd (by omega) hring_ch
  exact ⟨c, hc, by omega⟩

private theorem arc_exists_cycle_two_ext {V : Type*} {G : SimpleGraph V} {L : Nat} (hL : 3 ≤ L)
    (v : Fin L → V) (hvinj : Function.Injective v)
    (hvadj : ∀ i : Fin L, G.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (start s : Nat) (hs1 : 1 ≤ s) (hsL : s < L)
    (z1 z2 : V) (hz12 : z1 ≠ z2) (hz1_out : ∀ i : Fin L, z1 ≠ v i) (hz2_out : ∀ i : Fin L, z2 ≠ v i)
    (ha1 : G.Adj z1 (v ⟨start % L, Nat.mod_lt _ (by omega)⟩))
    (ha2 : G.Adj (v ⟨(start + s) % L, Nat.mod_lt _ (by omega)⟩) z2)
    (ha12 : G.Adj z1 z2) :
    ∃ c : G.Walk z1 z1, c.IsCycle ∧ c.length = s + 3 := by
  have hL0 : 0 < L := by omega
  let fv : Nat → V := fun x => v ⟨x % L, Nat.mod_lt _ hL0⟩
  have hfv_inj : ∀ x ∈ arcNodes L start s, ∀ y ∈ arcNodes L start s, fv x = fv y → x = y := by
    intro x hx y hy hxy
    obtain ⟨_, _, rfl⟩ := arcNodes_mem hx
    obtain ⟨_, _, rfl⟩ := arcNodes_mem hy
    have := Fin.mk.inj (hvinj hxy); simpa [Nat.mod_mod] using this
  let vs := (arcNodes L start s).map fv
  have hvs_len : vs.length = s + 1 := by simp [vs, arcNodes_length]
  have hvs_ne : vs ≠ [] := by intro h; rw [h] at hvs_len; simp at hvs_len
  have hvs_nd : vs.Nodup := (arcNodes_nodup hsL).map_on hfv_inj
  have hvs_ch : vs.IsChain G.Adj := arcNodes_chain hL0 v hvadj start s
  have hz1_nmem : z1 ∉ vs := by
    intro hm; simp only [vs, List.mem_map] at hm; rcases hm with ⟨_, _, hx⟩; exact hz1_out _ hx.symm
  have hz2_nmem : z2 ∉ vs := by
    intro hm; simp only [vs, List.mem_map] at hm; rcases hm with ⟨_, _, hx⟩; exact hz2_out _ hx.symm
  have hmid_nd : (vs ++ [z2] ++ [z1]).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, List.nodup_singleton z1, fun a ha b hb eq => by
      simp only [List.mem_singleton] at hb; subst hb; subst eq
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with h | h; exact hz1_nmem h; exact hz12 h⟩
    rw [List.nodup_append]
    exact ⟨hvs_nd, List.nodup_singleton z2, fun a ha b hb eq => by
      simp only [List.mem_singleton] at hb; subst hb; subst eq; exact hz2_nmem ha⟩
  have hvs_head : vs.head? = some (v ⟨start % L, Nat.mod_lt _ hL0⟩) := by
    simp only [vs, List.head?_map, arcNodes_head, Option.map_some, fv, Nat.mod_mod]
  have hvs_last : vs.getLast? = some (v ⟨(start + s) % L, Nat.mod_lt _ hL0⟩) := by
    simp only [vs, List.getLast?_map, arcNodes_last, Option.map_some, fv, Nat.mod_mod]
  have hch1 : (z1 :: vs).IsChain G.Adj := by
    cases hvs : vs with
    | nil => exact (hvs_ne hvs).elim
    | cons a tl =>
      rw [hvs] at hvs_head hvs_ch
      simp only [List.head?_cons, Option.some.injEq] at hvs_head; subst hvs_head
      exact List.isChain_cons_cons.mpr ⟨ha1, hvs_ch⟩
  have hch2 : (z1 :: vs ++ [z2]).IsChain G.Adj := by
    have hgl : (z1 :: vs).getLast? = some (v ⟨(start + s) % L, Nat.mod_lt _ hL0⟩) := by
      cases hvs : vs with
      | nil => exact (hvs_ne hvs).elim
      | cons a tl => rw [hvs] at hvs_last; simpa using hvs_last
    have hc := List.isChain_append.mpr ⟨hch1, List.IsChain.singleton z2, fun x hx y hy => by
      rw [hgl, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]; exact ha2⟩
    simpa [List.cons_append] using hc
  have hring_ch : (z1 :: (vs ++ [z2]) ++ [z1]).IsChain G.Adj := by
    have hgl : (z1 :: vs ++ [z2]).getLast? = some z2 := by
      rw [show z1 :: vs ++ [z2] = (z1 :: vs) ++ [z2] from rfl, List.getLast?_concat]
    have hc := List.isChain_append.mpr ⟨hch2, List.IsChain.singleton z1, fun x hx y hy => by
      rw [hgl, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]; exact ha12.symm⟩
    simpa [List.cons_append, List.append_assoc] using hc
  obtain ⟨c, hc, hclen⟩ := exists_cycle_of_ring z1 (vs ++ [z2]) hmid_nd (by simp; omega) hring_ch
  exact ⟨c, hc, by simp at hclen; omega⟩

theorem cycle_split_card_ge_of_roots {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N fmask L d : Nat} {gt : RT} {rA rB : Nat}
    (hL3 : 3 ≤ L) (hL48 : 2 * L + 2 ≤ 48) (_hd1 : 1 ≤ d) (_h2d : 2 * d < L)
    (hforb_chord : ∀ s : Fin L, 2 ≤ s.1 → 2 * s.1 ≤ L →
      Nat.testBit fmask (s.1 + 1) = true ∨ Nat.testBit fmask (L - s.1 + 1) = true)
    (hforb_cn : ∀ s : Fin L, 1 ≤ s.1 → 2 * s.1 ≤ L →
      Nat.testBit fmask (s.1 + 2) = true ∨ Nat.testBit fmask (L - s.1 + 2) = true)
    (hforb_out : ∀ s : Fin L, 1 ≤ s.1 → 2 * s.1 ≤ L → s.1 ≠ d →
      Nat.testBit fmask (s.1 + 3) = true ∨ Nat.testBit fmask (L - s.1 + 3) = true)
    (ctx : Context G fmask)
    (hCL : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = L)
    (hrA : ∃ gb, gt.get rA = some gb ∧ decodeGoal gb = cycleRootA L d)
    (hrB : ∃ gb, gt.get rB = some gb ∧ decodeGoal gb = cycleRootB L d)
    (hrefA : Fintype.card V ≤ N → ∀ gb, gt.get rA = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0; ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False)
    (hrefB : Fintype.card V ≤ N → ∀ gb, gt.get rB = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0; ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False) :
    N + 1 ≤ Fintype.card V := by
  classical
  by_contra hlt
  have hN : Fintype.card V ≤ N := by omega
  have hL0 : 0 < L := by omega
  obtain ⟨w0, cy, hcy, hlen⟩ := hCL
  obtain ⟨v, hvinj, hvadj⟩ := cycle_to_func cy hcy hlen hL3
  -- Helper: cyclic distance decomposition for distinct i, j : Fin L
  have hdist : ∀ i j : Fin L, i ≠ j →
      ∃ (start s : Nat), 1 ≤ s ∧ 2 * s ≤ L ∧
        ((start % L = i.1 ∧ (start + s) % L = j.1) ∨ (start % L = j.1 ∧ (start + s) % L = i.1)) := by
    intro i j hij
    let d1 := (j.1 + L - i.1) % L
    have hd1_pos : 0 < d1 := by
      by_contra h0
      have hz : (j.1 + L - i.1) % L = 0 := by omega
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      by_cases hltij : i.1 < j.1
      · have : (j.1 + L - i.1) % L = j.1 - i.1 := by
          rw [show j.1 + L - i.1 = L + (j.1 - i.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : (j.1 + L - i.1) % L = j.1 + L - i.1 := Nat.mod_eq_of_lt (by omega)
        omega
    have hd1_lt : d1 < L := Nat.mod_lt _ hL0
    have hadd1 : (i.1 + d1) % L = j.1 := by
      by_cases hltij : i.1 < j.1
      · have hd1_eq : d1 = j.1 - i.1 := by
          dsimp only [d1]; rw [show j.1 + L - i.1 = L + (j.1 - i.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hd1_eq, show i.1 + (j.1 - i.1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
      · have hd1_eq : d1 = j.1 + L - i.1 := by dsimp only [d1]; exact Nat.mod_eq_of_lt (by omega)
        rw [hd1_eq, show i.1 + (j.1 + L - i.1) = L + j.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
    by_cases hhalf : 2 * d1 ≤ L
    · exact ⟨i.1, d1, by omega, hhalf, Or.inl ⟨Nat.mod_eq_of_lt i.2, hadd1⟩⟩
    · refine ⟨j.1, L - d1, by omega, by omega, Or.inr ⟨Nat.mod_eq_of_lt j.2, ?_⟩⟩
      have hadd2 : (j.1 + (L - d1)) % L = i.1 := by
        rw [← hadd1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i.1 + d1 + (L - d1) = i.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      exact hadd2
  -- 1. No chords in C_L
  have hno_chord : ∀ i j : Fin L, G.Adj (v i) (v j) → (i.1 + 1) % L = j.1 ∨ (j.1 + 1) % L = i.1 := by
    intro i j hadj
    have hij : i ≠ j := fun h => G.irrefl (h ▸ hadj)
    obtain ⟨start, s, hs1, h2s, hcase⟩ := hdist i j hij
    by_cases hs_eq1 : s = 1
    · subst hs_eq1
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h2
      · right; rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h2
    · exfalso
      have hs2 : 2 ≤ s := by omega
      have hch_s : G.Adj (v ⟨start % L, Nat.mod_lt _ hL0⟩) (v ⟨(start + s) % L, Nat.mod_lt _ hL0⟩) := by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simpa [Fin.ext_iff, h1, h2] using hadj
        · simpa [Fin.ext_iff, h1, h2] using hadj.symm
      rcases hforb_chord ⟨s, by omega⟩ hs2 h2s with hf1 | hf2
      · obtain ⟨c, hc, hcl⟩ := arc_exists_cycle_chord hL3 v hvinj hvadj start s hs2 (by omega) hch_s
        exact ctx.hnoCyc _ c hc (by rw [hcl]; exact hf1)
      · have hwrap : (start + s + (L - s)) % L = start % L := by
          rw [show start + s + (L - s) = start + L by omega, Nat.add_mod_right]
        have hch_rev : G.Adj (v ⟨(start + s) % L, Nat.mod_lt _ hL0⟩) (v ⟨(start + s + (L - s)) % L, Nat.mod_lt _ hL0⟩) := by
          simpa [hwrap] using hch_s.symm
        obtain ⟨c, hc, hcl⟩ := arc_exists_cycle_chord hL3 v hvinj hvadj (start + s) (L - s) (by omega) (by omega) hch_rev
        exact ctx.hnoCyc _ c hc (by rw [hcl]; exact hf2)
  -- 2. Unique outer neighbor w i for each v i
  have hex_w : ∀ i : Fin L, ∃ z : V, G.Adj (v i) z ∧ ∀ j : Fin L, z ≠ v j := by
    intro i
    let prev : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL0⟩
    let next : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ hL0⟩
    have hprev_next : (prev.1 + 1) % L = i.1 := by
      dsimp only [prev]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.1 + L - 1 + 1 = i.1 + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hp_adj : G.Adj (v i) (v prev) := by
      have := hvadj prev
      have heq : (⟨(prev.1 + 1) % L, Nat.mod_lt _ hL0⟩ : Fin L) = i := Fin.ext hprev_next
      rw [heq] at this; exact this.symm
    have hn_adj : G.Adj (v i) (v next) := hvadj i
    have hpn_ne : v prev ≠ v next := by
      intro h; have h1 : (i.1 + L - 1) % L = (i.1 + 1) % L := Fin.mk.inj (hvinj h)
      have h2 : (i.1 + 2) % L = i.1 % L := by
        have h3 : (i.1 + L - 1 + 1) % L = (i.1 + 1 + 1) % L := by
          rw [Nat.add_mod (i.1 + L - 1), h1, ← Nat.add_mod]
        rw [show i.1 + L - 1 + 1 = i.1 + L by omega, Nat.add_mod_right] at h3
        simpa [show i.1 + 1 + 1 = i.1 + 2 by omega] using h3.symm
      rw [Nat.mod_eq_of_lt i.2] at h2
      by_cases hsum : i.1 + 2 < L
      · rw [Nat.mod_eq_of_lt hsum] at h2; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
    obtain ⟨z, hza, hz_p, hz_n⟩ := exists_third_nbr (ctx.hdeg (v i)) hpn_ne hp_adj hn_adj
    refine ⟨z, hza, fun j hzj => ?_⟩
    subst hzj
    rcases hno_chord i j hza with h1 | h2
    · exact hz_n (congrArg v (Fin.ext h1.symm))
    · have hj_eq : j = prev := by
        apply Fin.ext; dsimp only [prev]
        have : (j.1 + L) % L = (i.1 + L - 1) % L := by
          by_cases hj1 : j.1 + 1 < L
          · rw [Nat.mod_eq_of_lt hj1] at h2; rw [Nat.add_mod_right, ← h2, show j.1 + 1 + L - 1 = j.1 + L by omega, Nat.add_mod_right]
          · have hjl : j.1 = L - 1 := by omega
            have hi0 : i.1 = 0 := by rw [hjl, show L - 1 + 1 = L by omega, Nat.mod_self] at h2; exact h2.symm
            rw [hjl, hi0, Nat.add_mod_right]; simp
        simpa [Nat.add_mod_right, Nat.mod_eq_of_lt j.2] using this
      exact hz_p (congrArg v hj_eq)
  choose w hwadj hwout using hex_w
  -- 3. All outer neighbors w i are pairwise distinct
  have hwinj : Function.Injective w := by
    intro i j hwij
    by_contra hij
    obtain ⟨start, s, hs1, h2s, hcase⟩ := hdist i j hij
    have hz1 : G.Adj (w i) (v ⟨start % L, Nat.mod_lt _ hL0⟩) := by
      rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩
      · simpa [Fin.ext_iff, h1] using (hwadj i).symm
      · rw [hwij]; simpa [Fin.ext_iff, h1] using (hwadj j).symm
    have hz2 : G.Adj (w i) (v ⟨(start + s) % L, Nat.mod_lt _ hL0⟩) := by
      rcases hcase with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [hwij]; simpa [Fin.ext_iff, h2] using (hwadj j).symm
      · simpa [Fin.ext_iff, h2] using (hwadj i).symm
    rcases hforb_cn ⟨s, by omega⟩ hs1 h2s with hf1 | hf2
    · obtain ⟨c, hc, hcl⟩ := arc_exists_cycle_one_ext hL3 v hvinj hvadj start s hs1 (by omega) (w i) (hwout i) hz1 hz2
      exact ctx.hnoCyc _ c hc (by rw [hcl]; exact hf1)
    · have hwrap : (start + s + (L - s)) % L = start % L := by
        rw [show start + s + (L - s) = start + L by omega, Nat.add_mod_right]
      obtain ⟨c, hc, hcl⟩ := arc_exists_cycle_one_ext hL3 v hvinj hvadj (start + s) (L - s) (by omega) (by omega) (w i) (hwout i)
        hz2 (by simpa [hwrap] using hz1)
      exact ctx.hnoCyc _ c hc (by rw [hcl]; exact hf2)
  -- Helper: checkWF for cycleRootA / cycleRootB
  have hwf_pairs : ∀ (k : Nat) (p : Nat → Nat → Bool) (needNe : Bool),
      checkPairsWF k needNe (lexPairs k p) = true := by
    intro k p needNe
    have hgo : ∀ (l : List (Nat × Nat)),
        (∀ q ∈ l, q.1 < k ∧ q.2 < k ∧ (needNe = true → q.1 ≠ q.2)) →
        checkPairsWF k needNe l = true := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons q rest ih =>
        intro hmem
        rcases q with ⟨a, b⟩
        have hq := hmem (a, b) (by simp)
        simp only [checkPairsWF, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, bne_iff_ne]
        refine ⟨⟨⟨hq.1, hq.2.1⟩, ?_⟩, ih (fun r hr => hmem r (List.mem_cons_of_mem _ hr))⟩
        cases needNe
        · exact Or.inl rfl
        · exact Or.inr (hq.2.2 rfl)
    exact hgo (lexPairs k p) (fun q hq => by obtain ⟨h1, h2, hlt, _⟩ := mem_lexPairs hq; exact ⟨h1, h2, fun _ => by omega⟩)
  -- 4. Split on whether any edge exists among {w 0..w(L-1)}
  by_cases hexE : ∃ i j : Fin L, G.Adj (w i) (w j)
  · -- Branch A: edge (w i, w j) => cyclic distance must be d => rotate cycle so w' 0 adj w' d!
    obtain ⟨i0, j0, hadj0⟩ := hexE
    have hij0 : i0 ≠ j0 := fun h => G.irrefl (h ▸ hadj0)
    obtain ⟨start, s, hs1, h2s, hcase⟩ := hdist i0 j0 hij0
    have hs_eq_d : s = d := by
      by_contra hsd
      have ha12 : G.Adj (w ⟨start % L, Nat.mod_lt _ hL0⟩) (w ⟨(start + s) % L, Nat.mod_lt _ hL0⟩) := by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simpa [Fin.ext_iff, h1, h2] using hadj0
        · simpa [Fin.ext_iff, h1, h2] using hadj0.symm
      have hne12 : w ⟨start % L, Nat.mod_lt _ hL0⟩ ≠ w ⟨(start + s) % L, Nat.mod_lt _ hL0⟩ := G.ne_of_adj ha12
      rcases hforb_out ⟨s, by omega⟩ hs1 h2s hsd with hf1 | hf2
      · obtain ⟨c, hc, hcl⟩ := arc_exists_cycle_two_ext hL3 v hvinj hvadj start s hs1 (by omega)
          (w ⟨start % L, Nat.mod_lt _ hL0⟩) (w ⟨(start + s) % L, Nat.mod_lt _ hL0⟩) hne12
          (hwout _) (hwout _) (hwadj _).symm (hwadj _) ha12
        exact ctx.hnoCyc _ c hc (by rw [hcl]; exact hf1)
      · have hwrap : (start + s + (L - s)) % L = start % L := by
          rw [show start + s + (L - s) = start + L by omega, Nat.add_mod_right]
        obtain ⟨c, hc, hcl⟩ := arc_exists_cycle_two_ext hL3 v hvinj hvadj (start + s) (L - s) (by omega) (by omega)
          (w ⟨(start + s) % L, Nat.mod_lt _ hL0⟩) (w ⟨start % L, Nat.mod_lt _ hL0⟩) hne12.symm
          (hwout _) (hwout _) (hwadj _).symm (by simpa [hwrap] using hwadj _) ha12.symm
        exact ctx.hnoCyc _ c hc (by rw [hcl]; exact hf2)
    subst s
    have hwd_adj : G.Adj (w ⟨start % L, Nat.mod_lt _ hL0⟩) (w ⟨(start + d) % L, Nat.mod_lt _ hL0⟩) := by
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa [Fin.ext_iff, h1, h2] using hadj0
      · simpa [Fin.ext_iff, h1, h2] using hadj0.symm
    let rot (t : Nat) : Fin L := ⟨(start + t) % L, Nat.mod_lt _ hL0⟩
    have hrot_inj : ∀ a b, a < L → b < L → rot a = rot b → a = b := by
      intro a b ha hb eq
      have h1 : (start + a) % L = (start + b) % L := Fin.mk.inj eq
      have ha' : (start % L + a) % L = (start % L + b) % L := by
        simpa [Nat.add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h1
      have hsm : start % L < L := Nat.mod_lt start hL0
      set m := start % L
      by_cases c1 : m + a < L <;> by_cases c2 : m + b < L
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at ha'; omega
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ha'; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at ha'; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ha'; omega
    let f (x : Nat) : V := if x < L then v (rot x) else w (rot (x - L))
    have hinj : ∀ ⦃a b⦄, a < 2 * L → b < 2 * L → f a = f b → a = b := by
      intro a b ha hb eq
      dsimp only [f] at eq
      by_cases ca : a < L <;> by_cases cb : b < L
      · rw [if_pos ca, if_pos cb] at eq; exact hrot_inj a b ca cb (hvinj eq)
      · rw [if_pos ca, if_neg cb] at eq; exact (hwout _ _ eq.symm).elim
      · rw [if_neg ca, if_pos cb] at eq; exact (hwout _ _ eq).elim
      · rw [if_neg ca, if_neg cb] at eq
        have := hrot_inj (a - L) (b - L) (by omega) (by omega) (hwinj eq); omega
    have hwfA : checkGoalWF (cycleRootA L d) = true := by
      unfold checkGoalWF cycleRootA
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, hwf_pairs _ _ true⟩, rfl⟩
    have rfA := goalLabelling_of_map ctx (cycleRootA L d) hwfA f hinj
      (fun p hp => by
        obtain ⟨hp1, hp2, hlt12, hpred⟩ := mem_lexPairs hp
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpred
        rcases hpred with (⟨⟨h1, h2⟩, hstep⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
        · dsimp only [f]; rw [if_pos h1, if_pos h2]
          rcases hstep with hstep | hstep
          · have hr : rot p.2 = ⟨((rot p.1).1 + 1) % L, Nat.mod_lt _ hL0⟩ := by
              apply Fin.ext; dsimp only [rot]; rw [← hstep]
              rw [Nat.add_mod start ((p.1 + 1) % L), Nat.mod_mod, ← Nat.add_mod,
                Nat.add_mod ((start + p.1) % L) 1, Nat.mod_mod, ← Nat.add_mod, show start + (p.1 + 1) = start + p.1 + 1 by omega]
            rw [hr]; exact hvadj (rot p.1)
          · have hr : rot p.1 = ⟨((rot p.2).1 + 1) % L, Nat.mod_lt _ hL0⟩ := by
              apply Fin.ext; dsimp only [rot]; rw [← hstep]
              rw [Nat.add_mod start ((p.2 + 1) % L), Nat.mod_mod, ← Nat.add_mod,
                Nat.add_mod ((start + p.2) % L) 1, Nat.mod_mod, ← Nat.add_mod, show start + (p.2 + 1) = start + p.2 + 1 by omega]
            rw [hr]; exact (hvadj (rot p.2)).symm
        · rw [h2]; dsimp only [f]; rw [if_pos h1, if_neg (by omega), show L + p.1 - L = p.1 by omega]
          exact hwadj (rot p.1)
        · rw [h1, h2]; dsimp only [f]
          rw [if_neg (by omega), if_neg (by omega), Nat.sub_self, show L + d - L = d by omega]
          simpa [rot] using hwd_adj)
      (fun _ hp => by simp [cycleRootA] at hp)
    obtain ⟨gbA, hgtA, hdecA⟩ := hrA
    have hA := hrefA hN gbA hgtA
    dsimp only at hA; rw [hdecA] at hA
    exact hA f rfA
  · -- Branch B: {w 0..w(L-1)} independent => w 0 has 2 fresh neighbors outside {v, w}
    push Not at hexE
    let z0 : Fin L := ⟨0, hL0⟩
    have hw0_nv : ∀ j : Fin L, j ≠ z0 → ¬ G.Adj (w z0) (v j) := by
      intro j hj0 hadj
      let prev : Fin L := ⟨(j.1 + L - 1) % L, Nat.mod_lt _ hL0⟩
      let next : Fin L := ⟨(j.1 + 1) % L, Nat.mod_lt _ hL0⟩
      have hprev_next : (prev.1 + 1) % L = j.1 := by
        dsimp only [prev]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j.1 + L - 1 + 1 = j.1 + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      have hp_adj : G.Adj (v j) (v prev) := by
        have := hvadj prev
        have heq : (⟨(prev.1 + 1) % L, Nat.mod_lt _ hL0⟩ : Fin L) = j := Fin.ext hprev_next
        rw [heq] at this; exact this.symm
      have hn_adj : G.Adj (v j) (v next) := hvadj j
      have hpn_ne : v prev ≠ v next := by
        intro h; have h1 : (j.1 + L - 1) % L = (j.1 + 1) % L := Fin.mk.inj (hvinj h)
        have h2 : (j.1 + 2) % L = j.1 % L := by
          have h3 : (j.1 + L - 1 + 1) % L = (j.1 + 1 + 1) % L := by
            rw [Nat.add_mod (j.1 + L - 1), h1, ← Nat.add_mod]
          rw [show j.1 + L - 1 + 1 = j.1 + L by omega, Nat.add_mod_right] at h3
          simpa [show j.1 + 1 + 1 = j.1 + 2 by omega] using h3.symm
        rw [Nat.mod_eq_of_lt j.2] at h2
        by_cases hsum : j.1 + 2 < L
        · rw [Nat.mod_eq_of_lt hsum] at h2; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
      have hmem := adj_eq_of_three_nbrs (ctx.hdeg (v j)) hpn_ne (hwout j prev).symm (hwout j next).symm
        hp_adj hn_adj (hwadj j) hadj.symm
      rcases hmem with h | h | h
      · exact hwout z0 prev h
      · exact hwout z0 next h
      · exact hj0 (hwinj h.symm)
    obtain ⟨u1, u2, hu1a, hu2a, hu1_v0, hu2_v0, hu12⟩ := exists_two_other_nbrs (ctx.hdeg (w z0)) (hwadj z0).symm
    have hu_out : ∀ z : V, G.Adj (w z0) z → z ≠ v z0 → (∀ i : Fin L, z ≠ v i) ∧ (∀ i : Fin L, z ≠ w i) := by
      intro z hza hzv0
      refine ⟨fun i hzi => ?_, fun i hzi => ?_⟩
      · subst hzi
        by_cases hi0 : i = z0
        · exact hzv0 (congrArg v hi0)
        · exact hw0_nv i hi0 hza
      · subst hzi; exact hexE z0 i hza
    have hu1_out := hu_out u1 hu1a hu1_v0
    have hu2_out := hu_out u2 hu2a hu2_v0
    let f (x : Nat) : V :=
      if h1 : x < L then v ⟨x, h1⟩
      else if h2 : x < 2 * L then w ⟨x - L, by omega⟩
      else if x = 2 * L then u1
      else u2
    have hinj : ∀ ⦃a b⦄, a < 2 * L + 2 → b < 2 * L + 2 → f a = f b → a = b := by
      intro a b ha hb eq
      dsimp only [f] at eq
      by_cases a1 : a < L <;> by_cases b1 : b < L
      · rw [dif_pos a1, dif_pos b1] at eq; exact Fin.mk.inj (hvinj eq)
      · rw [dif_pos a1, dif_neg b1] at eq
        split_ifs at eq with b2 b3
        · exact (hwout _ _ eq.symm).elim
        · exact (hu1_out.1 _ eq.symm).elim
        · exact (hu2_out.1 _ eq.symm).elim
      · rw [dif_neg a1, dif_pos b1] at eq
        split_ifs at eq with a2 a3
        · exact (hwout _ _ eq).elim
        · exact (hu1_out.1 _ eq).elim
        · exact (hu2_out.1 _ eq).elim
      · rw [dif_neg a1, dif_neg b1] at eq
        by_cases a2 : a < 2 * L <;> by_cases b2 : b < 2 * L
        · rw [dif_pos a2, dif_pos b2] at eq
          have := Fin.mk.inj (hwinj eq); omega
        · rw [dif_pos a2, dif_neg b2] at eq
          split_ifs at eq
          · exact (hu1_out.2 _ eq.symm).elim
          · exact (hu2_out.2 _ eq.symm).elim
        · rw [dif_neg a2, dif_pos b2] at eq
          split_ifs at eq
          · exact (hu1_out.2 _ eq).elim
          · exact (hu2_out.2 _ eq).elim
        · rw [dif_neg a2, dif_neg b2] at eq
          by_cases a3 : a = 2 * L <;> by_cases b3 : b = 2 * L
          · omega
          · rw [if_pos a3, if_neg b3] at eq; exact (hu12 eq).elim
          · rw [if_neg a3, if_pos b3] at eq; exact (hu12 eq.symm).elim
          · omega
    have hwfB : checkGoalWF (cycleRootB L d) = true := by
      unfold checkGoalWF cycleRootB
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hL48, hwf_pairs _ _ true⟩, hwf_pairs _ _ false⟩
    have rfB := goalLabelling_of_map ctx (cycleRootB L d) hwfB f hinj
      (fun p hp => by
        obtain ⟨hp1, hp2, hlt12, hpred⟩ := mem_lexPairs hp
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpred
        rcases hpred with (⟨⟨h1, h2⟩, hstep⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
        · dsimp only [f]; rw [dif_pos h1, dif_pos h2]
          rcases hstep with hstep | hstep
          · have : (⟨p.2, h2⟩ : Fin L) = ⟨(p.1 + 1) % L, Nat.mod_lt _ hL0⟩ := Fin.ext hstep.symm
            rw [this]; exact hvadj ⟨p.1, h1⟩
          · have : (⟨p.1, h1⟩ : Fin L) = ⟨(p.2 + 1) % L, Nat.mod_lt _ hL0⟩ := Fin.ext hstep.symm
            rw [this]; exact (hvadj ⟨p.2, h2⟩).symm
        · rw [h2]; dsimp only [f]; rw [dif_pos h1, dif_neg (by omega), dif_pos (by omega)]
          have : (⟨L + p.1 - L, by omega⟩ : Fin L) = ⟨p.1, h1⟩ := Fin.ext (show L + p.1 - L = p.1 by omega)
          rw [this]; exact hwadj ⟨p.1, h1⟩
        · rw [h1]
          rcases h2 with h2 | h2
          · rw [h2]; dsimp only [f]
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega), if_pos rfl]
            simpa [Nat.sub_self] using hu1a
          · rw [h2]; dsimp only [f]
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]
            simpa [Nat.sub_self] using hu2a)
      (fun p hp => by
        obtain ⟨_, _, _, hpred⟩ := mem_lexPairs hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ := hpred
        dsimp only [f]
        rw [dif_neg (by omega), dif_pos h2, dif_neg (by omega), dif_pos h4]
        exact hexE _ _)
    obtain ⟨gbB, hgtB, hdecB⟩ := hrB
    have hB := hrefB hN gbB hgtB
    dsimp only at hB; rw [hdecB] at hB
    exact hB f rfB

theorem g6c7_card_ge_of_roots {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N : Nat} {gt : RT} {rA rB : Nat}
    (ctx : Context G 0x00138)
    (hC7 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7)
    (hrA : ∃ gb, gt.get rA = some gb ∧ decodeGoal gb = cycleRootA 7 3)
    (hrB : ∃ gb, gt.get rB = some gb ∧ decodeGoal gb = cycleRootB 7 3)
    (hrefA : Fintype.card V ≤ N → ∀ gb, gt.get rA = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0; ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False)
    (hrefB : Fintype.card V ≤ N → ∀ gb, gt.get rB = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0; ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False) :
    N + 1 ≤ Fintype.card V :=
  cycle_split_card_ge_of_roots (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ctx hC7 hrA hrB hrefA hrefB

theorem g6c9_card_ge_of_roots {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N : Nat} {gt : RT} {rA rB : Nat}
    (ctx : Context G 0x001b8)
    (hC9 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 9)
    (hrA : ∃ gb, gt.get rA = some gb ∧ decodeGoal gb = cycleRootA 9 3)
    (hrB : ∃ gb, gt.get rB = some gb ∧ decodeGoal gb = cycleRootB 9 3)
    (hrefA : Fintype.card V ≤ N → ∀ gb, gt.get rA = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0; ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False)
    (hrefB : Fintype.card V ≤ N → ∀ gb, gt.get rB = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0; ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False) :
    N + 1 ≤ Fintype.card V :=
  cycle_split_card_ge_of_roots (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ctx hC9 hrA hrB hrefA hrefB

theorem g6c11_card_ge_of_roots {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N : Nat} {gt : RT} {rA rB : Nat}
    (ctx : Context G 0x003b8)
    (hC11 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 11)
    (hrA : ∃ gb, gt.get rA = some gb ∧ decodeGoal gb = cycleRootA 11 3)
    (hrB : ∃ gb, gt.get rB = some gb ∧ decodeGoal gb = cycleRootB 11 3)
    (hrefA : Fintype.card V ≤ N → ∀ gb, gt.get rA = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0; ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False)
    (hrefB : Fintype.card V ≤ N → ∀ gb, gt.get rB = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0; ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False) :
    N + 1 ≤ Fintype.card V :=
  cycle_split_card_ge_of_roots (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ctx hC11 hrA hrB hrefA hrefB

theorem g5_card_ge_of_roots {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N : Nat} {gt : RT} {rA rB : Nat}
    (ctx : Context G 0x00118)
    (hC5 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 5)
    (hrA : ∃ gb, gt.get rA = some gb ∧ decodeGoal gb = cycleRootA 5 2)
    (hrB : ∃ gb, gt.get rB = some gb ∧ decodeGoal gb = cycleRootB 5 2)
    (hrefA : Fintype.card V ≤ N → ∀ gb, gt.get rA = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0; ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False)
    (hrefB : Fintype.card V ≤ N → ∀ gb, gt.get rB = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0; ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False) :
    N + 1 ≤ Fintype.card V :=
  cycle_split_card_ge_of_roots (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ctx hC5 hrA hrB hrefA hrefB

/-! Root Family 3: Triangle + triangle-free neighbor split (tri_tf_ge_26) -/

def triTfRootA : DecGoal :=
  { k := 8,
    edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5), (3, 6), (3, 7), (4, 6)],
    nonedges := [(6, 7)] }

def triTfRootB : DecGoal :=
  { k := 10,
    edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5), (3, 6), (3, 7), (6, 8), (6, 9)],
    nonedges := [(4, 6), (4, 7), (5, 6), (5, 7), (6, 7)] }

private theorem no_c4_quad {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 0x10110) {p q r s : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (e1 : G.Adj p q) (e2 : G.Adj q r) (e3 : G.Adj r s) (e4 : G.Adj s p) : False := by
  have hnd : ([q, r, s] ++ [p]).Nodup := by
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, not_or, not_false_eq_true, or_false, and_true]
    exact ⟨⟨hqr, hqs, hpq.symm⟩, ⟨hrs, hpr.symm⟩, hps.symm⟩
  have hch : (p :: [q, r, s] ++ [p]).IsChain G.Adj := by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨e1, e2, e3, e4⟩
  obtain ⟨cy, hcy, hlen⟩ := exists_cycle_of_ring p [q, r, s] hnd (by simp) hch
  have hlen4 : cy.length = 4 := by simpa using hlen
  exact ctx.hnoCyc p cy hcy (by rw [hlen4]; decide)

private theorem list_nodup_getD_inj {α : Type*} (l : List α) (hnd : l.Nodup) (d : α) :
    ∀ ⦃i j⦄, i < l.length → j < l.length → l.getD i d = l.getD j d → i = j := by
  intro i j hi hj eq
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at eq
  have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) eq
  exact Fin.mk.inj this

theorem tritf_card_ge_of_roots {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N : Nat} {gt : RT} {rA rB : Nat}
    (ctx : Context G 0x10110)
    (htri : ∃ a b c u : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj a u ∧
      (∀ x y, G.Adj u x → G.Adj u y → ¬ G.Adj x y))
    (hrA : ∃ gb, gt.get rA = some gb ∧ decodeGoal gb = triTfRootA)
    (hrB : ∃ gb, gt.get rB = some gb ∧ decodeGoal gb = triTfRootB)
    (hrefA : Fintype.card V ≤ N → ∀ gb, gt.get rA = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0; ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False)
    (hrefB : Fintype.card V ≤ N → ∀ gb, gt.get rB = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0; ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False) :
    N + 1 ≤ Fintype.card V := by
  classical
  by_contra hlt
  have hN : Fintype.card V ≤ N := by omega
  obtain ⟨v0, v1, v2, v3, e01, e12, e20, e03, htf3⟩ := htri
  have h01 : v0 ≠ v1 := G.ne_of_adj e01
  have h12 : v1 ≠ v2 := G.ne_of_adj e12
  have h02 : v0 ≠ v2 := (G.ne_of_adj e20).symm
  have h03 : v0 ≠ v3 := G.ne_of_adj e03
  have h13 : v1 ≠ v3 := fun h => by subst h; exact htf3 v0 v2 e01.symm e12 e20.symm
  have h23 : v2 ≠ v3 := fun h => by subst h; exact htf3 v0 v1 e20 e12.symm e01
  have hn13 : ¬ G.Adj v1 v3 := fun h => htf3 v0 v1 e03.symm h.symm e01
  have hn23 : ¬ G.Adj v2 v3 := fun h => htf3 v0 v2 e03.symm h.symm e20.symm
  obtain ⟨v4, e14, h40, h42⟩ := exists_third_nbr (ctx.hdeg v1) h02 e01.symm e12
  have h41 : v4 ≠ v1 := (G.ne_of_adj e14).symm
  have h43 : v4 ≠ v3 := fun h => hn13 (h ▸ e14)
  obtain ⟨v5, e25, h50, h51⟩ := exists_third_nbr (ctx.hdeg v2) h01 e20 e12.symm
  have h52 : v5 ≠ v2 := (G.ne_of_adj e25).symm
  have h53 : v5 ≠ v3 := fun h => hn23 (h ▸ e25)
  have h45 : v4 ≠ v5 := fun h => by
    subst h; exact no_c4_quad ctx h01 h40.symm h02 h41.symm h12 h42 e01 e14 e25.symm e20
  have hn34 : ¬ G.Adj v3 v4 := fun h =>
    no_c4_quad ctx h03 h40.symm h01 h43.symm h13.symm h41 e03 h e14.symm e01.symm
  have hn35 : ¬ G.Adj v3 v5 := fun h =>
    no_c4_quad ctx h03 h50.symm h02 h53.symm h23.symm h52 e03 h e25.symm e20
  obtain ⟨v6, v7, e36, e37, h60, h70, h67⟩ := exists_two_other_nbrs (ctx.hdeg v3) e03.symm
  have h63 : v6 ≠ v3 := (G.ne_of_adj e36).symm
  have h73 : v7 ≠ v3 := (G.ne_of_adj e37).symm
  have h61 : v6 ≠ v1 := fun h => hn13 (h ▸ e36.symm)
  have h62 : v6 ≠ v2 := fun h => hn23 (h ▸ e36.symm)
  have h64 : v6 ≠ v4 := fun h => hn34 (h ▸ e36)
  have h65 : v6 ≠ v5 := fun h => hn35 (h ▸ e36)
  have h71 : v7 ≠ v1 := fun h => hn13 (h ▸ e37.symm)
  have h72 : v7 ≠ v2 := fun h => hn23 (h ▸ e37.symm)
  have h74 : v7 ≠ v4 := fun h => hn34 (h ▸ e37)
  have h75 : v7 ≠ v5 := fun h => hn35 (h ▸ e37)
  have hn67 : ¬ G.Adj v6 v7 := htf3 v6 v7 e36 e37
  -- Helper to submit Branch A given a symmetric relabelling (a1,a2,a4,a5,a6,a7) with G.Adj a4 a6
  have submitA : ∀ (a1 a2 a4 a5 a6 a7 : V),
      a1 ≠ v0 → a2 ≠ v0 → a4 ≠ v0 → a5 ≠ v0 → a6 ≠ v0 → a7 ≠ v0 →
      a1 ≠ a2 → a1 ≠ v3 → a1 ≠ a4 → a1 ≠ a5 → a1 ≠ a6 → a1 ≠ a7 →
      a2 ≠ v3 → a2 ≠ a4 → a2 ≠ a5 → a2 ≠ a6 → a2 ≠ a7 →
      a4 ≠ v3 → a5 ≠ v3 → a6 ≠ v3 → a7 ≠ v3 →
      a4 ≠ a5 → a4 ≠ a6 → a4 ≠ a7 → a5 ≠ a6 → a5 ≠ a7 → a6 ≠ a7 →
      G.Adj v0 a1 → G.Adj v0 a2 → G.Adj a1 a2 → G.Adj a1 a4 → G.Adj a2 a5 →
      G.Adj v3 a6 → G.Adj v3 a7 → G.Adj a4 a6 → ¬ G.Adj a6 a7 → False := by
    intro a1 a2 a4 a5 a6 a7
      n10 n20 n40 n50 n60 n70 n12 n13 n14 n15 n16 n17 n23 n24 n25 n26 n27 n43 n53 n63 n73 n45 n46 n47 n56 n57 n67
      ea1 ea2 ea12 ea14 ea25 ea36 ea37 ea46 ena67
    let lA : List V := [v0, a1, a2, v3, a4, a5, a6, a7]
    have hndA : lA.Nodup := by
      simp only [lA, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
        not_false_eq_true, or_false, and_true]
      exact ⟨⟨n10.symm, n20.symm, h03, n40.symm, n50.symm, n60.symm, n70.symm⟩,
        ⟨n12, n13, n14, n15, n16, n17⟩, ⟨n23, n24, n25, n26, n27⟩,
        ⟨n43.symm, n53.symm, n63.symm, n73.symm⟩, ⟨n45, n46, n47⟩, ⟨n56, n57⟩, n67⟩
    let f (i : Nat) : V := lA.getD i a7
    have hinj : ∀ ⦃i j⦄, i < 8 → j < 8 → f i = f j → i = j :=
      fun i j hi hj eq => list_nodup_getD_inj lA hndA a7 hi hj eq
    have hwfA : checkGoalWF triTfRootA = true := by decide
    have rfA := goalLabelling_of_map ctx triTfRootA hwfA f hinj
      (fun p hp => by
        simp only [triTfRootA, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ea1
        · exact ea2
        · exact e03
        · exact ea12
        · exact ea14
        · exact ea25
        · exact ea36
        · exact ea37
        · exact ea46)
      (fun p hp => by
        simp only [triTfRootA, List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; exact ena67)
    obtain ⟨gbA, hgtA, hdecA⟩ := hrA
    have hA := hrefA hN gbA hgtA
    dsimp only at hA; rw [hdecA] at hA
    exact hA f rfA
  by_cases h46 : G.Adj v4 v6
  · exact submitA v1 v2 v4 v5 v6 v7 h01.symm h02.symm h40 h50 h60 h70 h12 h13 h41.symm h51.symm h61.symm h71.symm
      h23 h42.symm h52.symm h62.symm h72.symm h43 h53 h63 h73 h45 h64.symm h74.symm h65.symm h75.symm h67
      e01 e20.symm e12 e14 e25 e36 e37 h46 hn67
  by_cases h47 : G.Adj v4 v7
  · exact submitA v1 v2 v4 v5 v7 v6 h01.symm h02.symm h40 h50 h70 h60 h12 h13 h41.symm h51.symm h71.symm h61.symm
      h23 h42.symm h52.symm h72.symm h62.symm h43 h53 h73 h63 h45 h74.symm h64.symm h75.symm h65.symm h67.symm
      e01 e20.symm e12 e14 e25 e37 e36 h47 (fun h => hn67 h.symm)
  by_cases h56 : G.Adj v5 v6
  · exact submitA v2 v1 v5 v4 v6 v7 h02.symm h01.symm h50 h40 h60 h70 h12.symm h23 h52.symm h42.symm h62.symm h72.symm
      h13 h51.symm h41.symm h61.symm h71.symm h53 h43 h63 h73 h45.symm h65.symm h75.symm h64.symm h74.symm h67
      e20.symm e01 e12.symm e25 e14 e36 e37 h56 hn67
  by_cases h57 : G.Adj v5 v7
  · exact submitA v2 v1 v5 v4 v7 v6 h02.symm h01.symm h50 h40 h70 h60 h12.symm h23 h52.symm h42.symm h72.symm h62.symm
      h13 h51.symm h41.symm h71.symm h61.symm h53 h43 h73 h63 h45.symm h75.symm h65.symm h74.symm h64.symm h67.symm
      e20.symm e01 e12.symm e25 e14 e37 e36 h57 (fun h => hn67 h.symm)
  -- Branch B: no edge between {v4, v5} and {v6, v7} => v6 has 2 fresh neighbors v8, v9
  have hn60 : ¬ G.Adj v6 v0 := fun h => by
    rcases adj_eq_of_three_nbrs (ctx.hdeg v0) h12 h13 h23 e01 e20.symm e03 h.symm with rfl | rfl | rfl
    · exact h61 rfl
    · exact h62 rfl
    · exact h63 rfl
  have hn61 : ¬ G.Adj v6 v1 := fun h => by
    rcases adj_eq_of_three_nbrs (ctx.hdeg v1) h02 h40.symm h42.symm e01.symm e12 e14 h.symm with rfl | rfl | rfl
    · exact h60 rfl
    · exact h62 rfl
    · exact h64 rfl
  have hn62 : ¬ G.Adj v6 v2 := fun h => by
    rcases adj_eq_of_three_nbrs (ctx.hdeg v2) h01 h50.symm h51.symm e20 e12.symm e25 h.symm with rfl | rfl | rfl
    · exact h60 rfl
    · exact h61 rfl
    · exact h65 rfl
  obtain ⟨v8, v9, e68, e69, h83, h93, h89⟩ := exists_two_other_nbrs (ctx.hdeg v6) e36.symm
  have h80 : v8 ≠ v0 := fun h => hn60 (h ▸ e68)
  have h81 : v8 ≠ v1 := fun h => hn61 (h ▸ e68)
  have h82 : v8 ≠ v2 := fun h => hn62 (h ▸ e68)
  have h84 : v8 ≠ v4 := fun h => h46 (h ▸ e68).symm
  have h85 : v8 ≠ v5 := fun h => h56 (h ▸ e68).symm
  have h86 : v8 ≠ v6 := (G.ne_of_adj e68).symm
  have h87 : v8 ≠ v7 := fun h => hn67 (h ▸ e68)
  have h90 : v9 ≠ v0 := fun h => hn60 (h ▸ e69)
  have h91 : v9 ≠ v1 := fun h => hn61 (h ▸ e69)
  have h92 : v9 ≠ v2 := fun h => hn62 (h ▸ e69)
  have h94 : v9 ≠ v4 := fun h => h46 (h ▸ e69).symm
  have h95 : v9 ≠ v5 := fun h => h56 (h ▸ e69).symm
  have h96 : v9 ≠ v6 := (G.ne_of_adj e69).symm
  have h97 : v9 ≠ v7 := fun h => hn67 (h ▸ e69)
  let lB : List V := [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
  have hndB : lB.Nodup := by
    simp only [lB, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
      not_false_eq_true, or_false, and_true]
    exact ⟨⟨h01, h02, h03, h40.symm, h50.symm, h60.symm, h70.symm, h80.symm, h90.symm⟩,
      ⟨h12, h13, h41.symm, h51.symm, h61.symm, h71.symm, h81.symm, h91.symm⟩,
      ⟨h23, h42.symm, h52.symm, h62.symm, h72.symm, h82.symm, h92.symm⟩,
      ⟨h43.symm, h53.symm, h63.symm, h73.symm, h83.symm, h93.symm⟩,
      ⟨h45, h64.symm, h74.symm, h84.symm, h94.symm⟩,
      ⟨h65.symm, h75.symm, h85.symm, h95.symm⟩,
      ⟨h67, h86.symm, h96.symm⟩, ⟨h87.symm, h97.symm⟩, h89⟩
  let f (i : Nat) : V := lB.getD i v9
  have hinj : ∀ ⦃i j⦄, i < 10 → j < 10 → f i = f j → i = j :=
    fun i j hi hj eq => list_nodup_getD_inj lB hndB v9 hi hj eq
  have hwfB : checkGoalWF triTfRootB = true := by decide
  have rfB := goalLabelling_of_map ctx triTfRootB hwfB f hinj
    (fun p hp => by
      simp only [triTfRootB, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact e01
      · exact e20.symm
      · exact e03
      · exact e12
      · exact e14
      · exact e25
      · exact e36
      · exact e37
      · exact e68
      · exact e69)
    (fun p hp => by
      simp only [triTfRootB, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact h46
      · exact h47
      · exact h56
      · exact h57
      · exact hn67)
  obtain ⟨gbB, hgtB, hdecB⟩ := hrB
  have hB := hrefB hN gbB hgtB
  dsimp only at hB; rw [hdecB] at hB
  exact hB f rfB

end RootEmbeddings

section H1Certs

private def g7_gt : RT := open RT in
(n (n (n (l 0x1b61855755655d51651c4d64de4994934a145a45446041941741f3da3d73dc39b39e35d3583192da29b25c21d1de19f15f1200e00a10610000962) (l 0x1b59859c55855755d51951651e4d94d74df49a4974a146045845941a3d03da39b35b31c2dc29d25d21e1de19f15f1200e00a106100008e2) e e) (n (l 0x1c6db61c5dd59759e55855f5195155204d94d64e249a4974a145a45846341a41941b3dc39d35d31e2de29f25f2201e01a11611220e20a306300009a4) e e e) (n (l 0x164d849349945445345a41541241b3d53d43dc3973943973563553162d72982582191d919a15a11b0db09c05c000079d) e e e) (n (l 0x1a5dc59759b55855655e51951751f4d94d84e049d4984a246145945a41b3d03dd39c39a35b31c2dd29e25e21f1df1a01601210e10a20620000963) e e e)) (n (n (l 0x1a55655c51651d4d74d64db49849449e45945545f4184174203d93d73db39a39835931a2db29c25c21d1dd19e15e11f0df0a006000008e1) (l 0x164944974554524584144134193d53d33db39a3933943553162d62972572181d819915911a0da09b05b000071c) e e) (n (l 0x1759a4d44db49549449c45645445941841341d3d73d53de3983953993563573182d929a25a21b1db19c15c11d0dd09e05e000085f) e e e) (n (l 0x1749449845445345941541241a3d53d33db39639339435630d3152d62972572181d819915911a0da09b05b000075c) e e e) (n (l 0x1a5dc59759d55955655e51851751f4d94d84e049b4984a246145945b41a41a3db39c35c31d2dd29e25e21f1df1a01601210e10a20620000923) e e e)) (n (n (l 0x1759b4d44dc49549449945845345a41641441d3d73d53de39839539a3593563172d829925a21b1db19c15c11d0dd09e05e000085f) (l 0xe2952542532122111d01cf18e18d14c14b10a1090c80c70860850440430020010000596) e e) (n (l 0x1c59759d55755e51851751f4d94d54e049949849b45a45846141a4164193db38f39a35b31c2dc29d25d21e1de19f15f1200e00a10610000922) e e e) (n (l 0x1959a55655d51751651e4d84d54df4984974a045b45746141c41841b3d93dc39a39935a31b2dc29d25d21e1de19f15f1200e00a10610000922) e e e) (n (l 0x1b55655c5175165194d84d54dd49849749e45a45646041f41741a3d93d839935a31b2db29c25c21d1dd19e15e11f0df0a006000008a1) e e e)) (n (n (l 0x1961855b51551d4d64de49749449f45645546041741641a3d93d33dc39a39739c35b3583192da29b25c21d1dd19e15e11f0df0a00600000921) e e e) (n (l 0x1b5dd59859e55755f5185155204d94d74e149949849c45a45646241a41941c3db3da39b35c31d2dd29e25e21f1df1a01601210e10a20620000963) e e e) (n (l 0x1c55655d51751651a4d84d54de4984974a045945745f41b4164183d938f39b35a35931a2db29c25c21d1dd19e15e11f0df0a006000008e1) e e e) (n (l 0x1859651a4d44db49549449945745345c41741541e3dd3d53d93983963573182d929a25a21b1db19c15c11d0dd09e05e000081f) e e e)))

private def g7_s0 : List Nat := [0x2525a923d6218486a11284620ca834a2889f290d2a9f2cb1229e888a022b07088c022629486954f9658914f4445011583844601131,0xd28a447ca434ac7cb2c48c7a442890c4430908f25226123d6219485a11284620cc891c0d28a447ca434ac7cb2c48c7a442890c4430908ea5216123d6219485a11284620cc9290d2b1f2cb1231f4c2a442890c4430908e90381a51488f9486958f9658918f488512188861211979f81b69c19961d5d64d55124503c938734c8482ca0400c2144000c9180d28a447ca434ac7cb2c48c7a442890c4430908cbcfc0db4e0ccb0eaeb26aa892281e41c39a64249650200610a200069486958f9658918fa6152214486221848464818,0x1d78c71b65a5d855441349158e3cd28b2091c614481f0400c2001d44b4831f108a423430c0c330662a25a418f8845211a18606198331,0x8866244f1962444f5946911844650e10cc944b2291f108cc1ca43090c4194a8964523e211983948612188329,0x10b0ca23088ca1c219d21122063e1692063e1484a23e1144923ca21248620e1211228e14c24489f28b2089f0b0d223088ca1c219f0e70a612244f9449044f8586911844650e10cf8638,0xdb4e3ce985b26a8aac830b9e7268a4f950c11c418408028849038c009920e86191844119833148b290878c42a8879103420c882407206fc098120e861918441198331489290878c22a8878903420c882407206fc483a186461104660cc40304342d07290c2431065adb4f38e96b9acaaa20c2272692c78653e64010a20201240e3001e19621a168394861218832d6da79c74b5cd6555106113934963c229f3200c51010092071800f309b41ca43090c41968458a18606189398335,0x148d2441f2c82241e8c0cb030c0d103240c710451463e2469223e1641123d22115862218484648224421f0b20c21f1230421e9108818ac3110c2423c10c190e92596468918933d,0x8525884f8845a0e521848620ce9108b41c90b290c2431067421c252594861218939838833d,0xa43308c422086541486611884410ca8428530a290cc23108821950650a61452198462110432a08a0490c24310662e32db0d16f98ba89aab2091e89a74254503ce8a21240610e3020003f0980921848620cc5c65b61a2df3175135564123d134e80a8a179d1442480c21c6040007c490c243106630183edb4cb05b8baaa26b248a079c69809403ce9240e30a206143000360983edb4cb05b8baaa26b248a079c6980140bce9240e30a2061430003601832db8c16fb4614a26baa81ab2479c8c710a24303ce9240200610e300269846211a13913043291243090d09c89c4198946046068919246181a437d6dc6992df6155d44d259135038f24a30881e7471851010030800725f08c0d123248c303486fadb8d325bec2aba89a4b226a071e41461303ce8e30a2020061000e46068919246181a437d21f0a90ca433071066adb85b2c34aae6a89a48ac81c78a51821240e33ce820061002e29a36e16cb0d2ab9aa26922b2071e21460a49038cf3a08018400b88685486521848660e20cb5b71960b6955cd51349141638f15e28c11d2481c60400c2002cc40901ca433071066a296152194861219838832d6dc6582da5573544d245058e3c474a3057892071810030800b309ca43090cc1c41969841103948660e20cd442c,0x36d32c2eb1aaa6a248a079c616e1449038c288184080011924e491893a4335,0x52c424a7c42824a7acc3307290c24310664a588494f598620594861218833288c14b12929f10a2929eb30ca43090cc1c419aa9625253e2145253d661948612198388335,0x103eebce32d9ed2eb26c2a92882269c5c251849028838c18408001591258496891893a433d,0x16614439486121448660e20cd94b10a49f2891089f0891089e8891089eb12c24b1267c21a11918495125964619199389341,0x598652184851219838833252a30b4fc242c247a242c247cc1ca43106840941448f9482518f8522248f4522248f588620c92184848a34014c0b30ca43090a243307106626139839486121448620cc83282891f290ca31f0a42491e8a42491eb10c419243090914660a546129f8484848f4484848f948660e20d044308a181f75b69e7196165d455349130940d20f38b2871851030810003324c228607dd6da79c6585975154d244c2103493ce2ca1c61440c204000cc830,0x81f79c6dd39a6575936125544503cd32284718b289205103081000372243290c24310672fbce3adc0d1ccaeb26c2a9288a07826c260059438c49028818401582704486521848620ce5f79d71b6998185d65544d24113803c134c2ca2481c61440c200bc03881e75c6da65f61759551349044e0cf08d30b2892071851010002f0ce2079d71b6997d85d65544d24113823c334c2ca2481c614404000bc238,0x79d35c6da6195d55134914163ce30a2c92071851207c30810003b2a22b07288c222888ca1c219a960e511844511194384335,0x4303ee3cdbad20c2eca8b26aa489f11c49069838c59428818408001ba1254496891893a4341,0x1290c2428908c1c4195252184851211838832a00a1290c242890d098c1c419506509486121448684c60e20ca8228410a842ca43090a242307106543942085421652184851211838832a18a1290c242890c419abae34cb0bacd9aaa6a248a079c60310059449038c288184fbd0c001b82689486121448620cd5d71a6166576d455344f49038c34004920510b28718309f7a18004300d1d71b61665769455344f49038c34308920510b28718101f7a1800430cd1d71b61665769455344f49038c3420c920510b28718101f7a18004308d0c20d083020a083407206eadb4e30caeeaca26aa27a481871669501240a20e33ef06102000765ba1841a106041410680e40dd5b69c6195dd5944d544f49030e28d2e02481441c67de0c204000ecc27420c082820d01c81ba94e861068418105041a03903716da6195d67143135513d240e2dd35e2892051071830810003f2dc0c20d083020a083407206e2db4c32bace28626aa27a481c53a6bc59240a20e3061020007e613a106041410680e40dc4a70241ca4310662d30b32bb66289aa89e9207026b801240a21650e30610046098120e521883316985995db5154d13d240e3003412481442ca1c60c2009c0306d85995da5154d13d240e3033422481442ca1c6040009c3306d85995da5154d13d240e3023432481442ca1c6040009c230,0x24814759710600e2820433cb6da65845034c4d2554011d400b003000c01aea80160060018035d5002c00c803006b2a005801900600d65402b00b02672a01580581329]
private theorem g7_ok0 : verifyRange 36 65912 g7_gt 0 g7_s0 = true := by decide +kernel

private theorem g7_all {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 65912) (hN : Fintype.card V ≤ 36) :
    ∀ eid < 19, ∀ gb, g7_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE g.edges 0 0 0
      let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := by
  have h0 : ∀ eid < 0, ∀ gb, g7_gt.get eid = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := verifyRange_sound ctx hN 0 g7_s0 h0 g7_ok0
  exact h1

private def g6c7_gt : RT := open RT in
(n (n (n (n (n (l 0x134534123d239139434f3543103152ce2cc2d629028f29725124d25921521321a1d71d21db19619419a15815515911811611b0d80d70d909a05b00009dc) (l 0x175984d54544124163d03d839139935135a31230d31b2ce2da29428b29925324f2572152122141d31db1951961571180d909a05b00008dc) (l 0x144d54964574114183d23d03d939339139a3533523553143142d52962562171d71981581190d909a05a000071b) e) (n (l 0x134944524554134143d539635234e35830f30e3192d32cf2d729629029a2572512592182141d51961571180d909a05a000081b) (l 0x165554d34594193d13da39239139b3523503573143123182d62cf2d829729029425325a2142151d61971581190da09b05b000085c) e e) (n (l 0x185544534524564153d739238f39635334f35931231031a2d42d02db29729329925425a2182151d61971581190da09b05b000085c) (l 0x134193d23d03da3923913943533513563153113172d62d22d82972902952532552142181d41d61971581190d909a05a000081b) e e) (n (l 0xf39034e30d3112cf2d229028b29325124c24d20e1cf1901511120d20930530000554) (l 0x144d54534163d03d838f39935135035531230e3172d42d12d62922972522532141d51961571180d8099059000075a) e e)) (n (n (l 0x134524153d13d03d73943903963533523563153143192d12d829228b29a25425325b21721521a1d91db1981961571180d909a05b00008dc) (l 0x154d74924534143d538f39835034f35a3113103162d42d12d929628e2932522572142191d81d51961571180d909a05a000081b) (l 0x155164d44984564173d03d939239139a35134f35b3123103172d32d829528b2942532592152161d719815911a0da09b05b000085c) e) (n (l 0x165164d74914153d13d539834e3573103192ce2cc2da29028d29325225125821420f2141d21d519319a1591561170d809905a000089b) (l 0x165574d74554183d03d939238f39b35235135431331231a2d42d02d829629129a2532592142151d61971581190da09b05b000085c) e e) (n (l 0x165154134124163d13d839238f39a3533513573153113192d42d22db2972932982542592152161d719815911a0da09b05b000085c) (l 0x124534143d538f39634f35231030d3172d12ce2d42902932512522131d41951551160d60970570000698) e e) (n (l 0x154d44944564173d13d938f39835135035a31230e3162d32d22d72952902932542092191d81d51961571180d909a05a000081b) (l 0x134944554133d13d03d739039635135930d3142d22ce2d829528c2962522582172131d41951561170d8099059000079a) e e)) (n (n (l 0x144554124114173d839438f39735335135831331231a2d22cf2d929529329b2562542562152191d61d719815911a0da09b05b000089c) (l 0x144d54984543d03d13933523103162d02cd2d728e28c29924e24d25721520f2131d11d61941961551581121170d8099059000085a) e e) (n (l 0x144944564114173d33d23d939139b35334e35a3133103182d62d22d82972952952542592152161d719815911a0da09b05b000085c) (l 0x144d34964574183d03d939138f3953523513553143103122d628b2932542151d61971571180d8099059000071a) e e) (n (l 0x175134944524554153d23d838f39835335931331a2d02cc2db29028d29725624e2592162112151d41da1961971581190da09b05b00008dc) (l 0x1545841341241a3d23d13d539439339735635235931631131b2d72d32d82942992542552161d719815911a0da09b05b000081c) e e) (n (l 0x165575184d345245441241a3d23d939139b34e35a31530d3172d62cf2d929829029325b2092141d51961571180d909a05b000085c) (l 0x144d54944564124114173d839138f39935335235a31530f3162d32d42952562171d71981581190d909a05a000075b) e e)) (n (n (l 0x185184d94954153d339138f39635135035a30f3172d62cc2d729429129b2522502562122171d51d919419a1531581190da09b05b00008dc) (l 0x165134944524564173d33d838f39935235035a31030e3172d52d12db2952932992542582152161d719815911a0da09b05b000085c) e e) (n (l 0x103d139435130f30d3132d22cd2d229028e29525324e24f2101d11921531140d40950550000616) (l 0x165574173d13d439339239535335135831231131a2d22d02d929628f29925825325b2142102141da1871971551581161190da09b05b000091c) e e) (n (l 0x175554d64964544133d23d03d839039a35134e35931431131b2d72d22d329424a2562152191d81d719815911a0da09b05b000085c) (l 0x154d34163d13d03d839139735235135a3123103162d42d22d929528e2942532592142181d71d51961571180d909a05a000081b) e e) (n (l 0x90c40d13d03d239534e3533103132d12cd2d429228c28e25420920f1d01911521130d40950550008616) (l 0x144934934544163d539139039734f35831030d3192d12cf2d52922962532542151d61971571180d8099059000075a) e e))) (n (n (n (l 0x195134524564114163d539339535235731230f3182cd2da28f28e29b25324b2572142102161d51d819419815715a1191190da09b05b000091c) (l 0x154d449645941241a3d23d13db39635434e3573133103182d52ce2d829729129425325a2192151d61971581190da09b05b000085c) (l 0x155184d44554163d739239139835235931231031a2cf2cd2db29028f2992532512562132161d41d719519a1571581190da09b05b00008dc) e) (n (l 0x165544114153d23d03d639139735335135931230e31a2d32d22db29429329825725425821521a1d91d61971581190da09b05b000089c) (l 0x144d54954534173d03d939238f39a3513503563143113182d62d22d82972932542151d61971581190d909a05a000079b) e e) (n (l 0x1245139434f34e35331030e3162cf2d729028f29325224b2552142102151d11d71961921531140d50960570000758) (l 0xa1544554133d638f39734f35231130d3142d02ce2d22932502552112131d21ca1941551160d609705700046d8) e e) (n (l 0x175184d949a4564153d03db39535434e35631330e3172d12cf2d82922902962512552122141d31da1991971581190da09b05b000089c) (l 0x1449645345a41141b3d33d23d73943903983553523593153133192d62d82972942552161d719815911a0da09b05b00007dc) e e)) (n (n (l 0x134914153d23d03d63943903973513583133113182d52d42da29228d29b2542532592162152171d61d919719815911a0da09b05b00008dc) (l 0x144564114183d33d23da3923913963553523573143133192d52d32db2972902992542582152161d719815911a0da09b05b000085c) (l 0x155164d44d749845941241141a3d33d13db39439239535630d3152d62972572181d819915911a0da09b05b000075c) e) (n (l 0x165154574183d33d23d939239039b35235135a3133113172d42d32d82962902952542592152161d719815911a0da09b05b000085c) (l 0x144d54934554173d838f39935034f3563113103162d42ce2d22912972522532141d51961571180d8099059000075a) e e) (n (l 0x114113d538f39435234f3533123103162d32ce2d72942902912522131d41951551160d60970570000698) (l 0x155164924133d13d03d439535631130d3172d12ce2d929028d29825324e2582122171d31d41951561170d809905900007da) e e) (n (l 0x155144554134124163d33d639735235135931230e31b2d32d12d829728e29a25824f25921421a1d51d61971581190da09b05b000089c) (l 0x144d34954524564124183d03d739139a34e35531430f3192d62cd2d329724a2592182141d51961571180d909a05a00007db) e e)) (n (n (l 0x124534133d139534f34e35431030e3162cf2d429228b2972552502512131d21c81941551160d60970570000718) (l 0x155134984514133d639734f34e35931030f3142d22ce2d62952902932512572122141d51961571180d8099059000079a) e e) (n (l 0x165565144524554134124173d739239834e35931330f31a2d32cd2db29128f2982542592152161d719815911a0da09b05b000085c) (l 0x154d54974584124114193d13da39338f39635435235b3163133172d42d82942952562171d819915911a0da09b05b00007dc) e e) (n (l 0x175565134524544114163d23d839735831230d3192d32cd2da29028e29b25324e25921520f21b1d41da1951961571180d909a05b00008dc) (l 0xb0cb09551449545941341141a3d33d23d739639339835635135b3173123142d828b2952562171d819915911a0da09b05b00087dc) e e) (n (l 0x40d44934514153d839635034f35531230e3162d32ce2d729428f2972502512121d31941551160d70980580004719) (l 0x155164d43d03d339239039634f3573113103182cd2da29128b2992522512572152122141d31d819519a1591561170d809905a000089b) e e)) (n (n (l 0x134534153d23d03d639239139735035631430d3182d42d22da2992912942532572152181d51d61971581190d909a05a000081b) (l 0x164d34544124114153d739239735134f3583192d22cf2da28e28c29625424c2552142191d31d81951961571180d909a05a000085b) e e) (n (l 0x175534544124114163d33d63923983523593143172ce2d829128b29a25324c25b21420f2191d51cd1d619519b15a1571180d909a05b000091c) (l 0x175544d34564163d23d53923913983503583172cf2cc2d929128c29925425225b21320d21a1d41d01d619519b15a1571180d909a05b000091c) e e) (n (l 0x165574d44594193d23d839239139b3513503553133123172d62cf2da29829029425325a2142151d61971581190da09b05b000085c) (l 0x165144954534524584173d03d739835334e35a30e3192d32cf2db29228c29625525025a2142191d51d61971581190da09b05b000089c) e e) (n (l 0x155174d13d03d439334f3563103152d22d02d629229129925820d2092171d11c91d818e18c19915214e1551131160d40d709805900008da) (l 0x134524544134143d539139635234f3573123172cf2ce2da29824c24a25921320a2161d51d01da1941991551581161170d809905a00008db) e e))) (n (n (n (l 0x134524544114143d539239535335631230f3172ce2d929328b29824f24d25a2162102151d41d71961991581571180d909a05a000089b) (l 0x90d75934934584183d23da39139039935435135b3143123162d52cf2d929729029325a2092151d41db1951961571180d909a05b000489c) (l 0x155164d54974564114183d23d03d939a35134e35b31230e3172d32d829428b29925425a2132151d61971581190da09b05b000085c) e) (n (l 0x165565144153d13d739038f3983523513573133123192d32d12db29229029a25825325921521a1d41d61971581190da09b05b000089c) (l 0x144d54964524173d839038f39935135035631330f3152d42d12d22932542151d61971571180d8099059000071a) e e) (n (l 0x165555164524544134124183d739339935235931330f31a2ce2cd2db29128f2942572152181d61d819718915911a0da09b05b000089c) (l 0x134143d23d13d639635235035831130e3152d32ce2d729429029925525125a21721221a1d31d91941981551561170d809905a000089b) e e) (n (l 0x175985154544153d23d03d639735135931130e3192d32d02d829329229b25224d25a21320e21a1d41db1951961571180d909a05b00008dc) (l 0x155164d44974584124114193d33d23da39639139b3553533543152d62972572181d819915911a0da09b05b000075c) e e)) (n (n (l 0x133d339239039434f3553113103142d22d12d629028d29725124f2582152122161d31d41951561170d70980580000799) (l 0x134543d13d639339039535435235731030f31a2d22d02d829529129b2562522592172132191d81d41db19519a1561571180d909a05b000091c) (l 0xc04c0155164d749845245941341141a3d43d23db39439339535630d3152d62972572181d819915911a0da09b05b000875c) e) (n (l 0x154d84944114163d13d639934e35a31030d3132d22d12d729428e29725524f25421221a1d31d91981951561170d809905a000085b) (l 0x175565174d54524534124143d23d838f39a34e35931031b2cd2cc2d82962912932542092191d51da1961971581190da09b05b000089c) e e) (n (l 0x165565144524554134124173d23d739339934f35830e31a2d12cc2db29328d2982542592152161d719815911a0da09b05b000085c) (l 0x155144153d639138f3973513503533123113192d22cf2d82932902962522572132141d51961571180d8099059000079a) e e) (n (l 0x175174d84944133d13d639139235631030d3152d12cd2d928e29925024f25a20a2181d51c81d419219515315a1161170d809905a00008db) (l 0x134944554124163d23d13d739339935035a31130e3182d42d32db29728d2982562552552142191d61d719815911a0da09b05b000089c) e e)) (n (n (l 0x184934544163d13d03d939435334e35631530e3172d22d02da2952912932522552142171d61d71981581190d909a05a000081b) (l 0xa1155144524133d738f39835034f35631130e3162d52d02d229325125321220a1d41951561170d70980580004719) e e) (n (l 0x144d54944554114163d03d739139835234e35931330f31a2d32d22d72962942552161d71981581190d909a05a000079b) (l 0xa10510a04a0124114133d538f39435135431230e3162d32cd2cf28a2502111d21931541150d50960560010617) e e) (n (l 0x165154d73d839139039735235135931231031b2d02cf2d429329129625525225a21820f2171d31d819419915515a1161190da09b05b000091c) (l 0x155164924133d13d739435135630f30e3172d12d02d828e28d2992552502532122181d31d41951561170d809905900007da) e e) (n (l 0x165174d94954114183d13d639039a34e35331230f31b2d42d12d829728d29525225521421b1d31da1991961571180d909a05b000089c) (l 0x165575194d44524534124183d739039635234f35a30e31b2cf2cc2d829529129425325a2192151d61971581190da09b05b000085c) e e)) (n (n (l 0x91934143d03d639335134e35431230e3152d12cf2d72922902952522112091d31941551160d609705700046d8) (l 0x154d84114173d23d13da39b35034e3563143123172d42ce2d929329129925825225521421b1d31d619519a1561571180d909a05b00008dc) e e) (n (l 0x165554d44133d439238f39735134f35831231131a2d12d02d72962922992582502532141c81d91951961571180d909a05a000085b) (l 0x184d64114163d739239139a35234f3543133113152d42d22db29528f2992582502562132171d41da1951991571581190da09b05b00008dc) e e) (n (l 0x165554d34944574124173d839239139a35134f35931830f31b2d62d02d42932992542552161d719815911a0da09b05b000081c) (l 0x155144564124114173d23d839339239b35335135931530f31a2d62d32d829729a2592542151d61971581190da09b05b000081c) e e) (n (l 0x164d24114143d339435235531130e3162d728d28b29825124b25721020f2191cf1ce1d81951921941531591151160d7098059000089a) (l 0x134944524584124163d33da38f39935035b30e30d3172d52d32d729629129825525425921421a1d51d61971581190da09b05b000089c) e e))) (n (n (n (l 0x1551238f3933503533123113142cf2cd2d529028e29625124f2572112102181d61d21d91971931981551591141160d7099058000089a) (l 0x144d64574124133d13d539238f3983513503553143192d62d22da29728c2992582532141d51961571180d909a05a00007db) (l 0x165154d84974554114163d23d938f39a35034e35b3123113172d32d829428b29925325a2142151d619715811a0d909b05b000085c) e) (n (l 0x174534524564144134183d23d939439239635534f35a31531331b2d72d42d529824a2562171d819915911a0da09b05b000081c) (l 0x165574d74554183d03da39238f39935235135431331231b2d42d02d829629129925325a2142151d61971581190da09b05b000085c) e e) (n (l 0x134124153d03d639139735235135930f30e3142d32d12d82942922972562582152131d41951561170d8099059000079a) (l 0x134934554143d13d639039735034f35930e3142d22cc2d82952912962522582172131d41951561170d8099059000079a) e e) (n (l 0x134954544163d738f39835631030d3172d12cd2d529228e29425324f2512102121d31941551160d70980580000759) (l 0xa20a1d141338f39434f35231030d3152d12ce2cf29224a2502111d21931531140d409505500085d6) e e)) (n (n (l 0x175544524114153d03d639439635335235830e3182d32d12d929228c29b25324f25a2172142191d51da1961971581190da09b05b00008dc) (l 0x164554153d23d13da3933903993533523583143123172d42d32d729629029b25825125921421b1da1d51961571180d909a05b000089c) (l 0xd28d24c24c20b20b1ca1cf1ce1cd18c14614b10510a0c40c9083088042047006001001c410) e) (n (l 0x134524544143d539234f34e35730e3182d02cc2d629328f2962552502572112121d31941551160d70980580000759) (l 0x1759851551349545245941a3d03db39138f3963533503583173123132d928b2942552161d719815911a0da09b05b00007dc) e e) (n (l 0x175955134524544124183d639139835335931030d31a2d22cf2db28f28e29725525325a2142191d51d61971581190da09b05b000089c) (l 0x1545741341241a3d23d13d639439239b3543533583163113192d52d32d72942992582552161d719815911a0da09b05b000081c) e e) (n (l 0x144534524574163d23d03d939239b35035831430d3172d52ce2d629529329a25825325921421a1d51d61971581190da09b05b000089c) (l 0x195534954564134143d23d739239139835a3133192cf2cd2db29028d29725424c25a2162112141d81871971561581151190da09b05b000091c) e e)) (n (n (l 0x175534524554114163d639439339834f35731230f3182d42d22d929429a25324d25b21020a2191d51da1961971581190da09b05b00008dc) (l 0x154d44924133d439635134e35631030f3172d12cf2d928e29825125025721520a2191d21d81931941551160d7098059000081a) e e) (n (l 0x165544d44974574134163d23d13d839239a35135b31330d3192d02ce2d52942982552562171d819915911a0da09b05b000081c) (l 0x164514153d739038f39834f35331230d3142d32d02d92942922952512552122161d31d71941961571180d809905900007da) e e) (n (l 0xa2554d54964544574124183d23d13d939439039a35435335b3163133172d828b2952562171d819915911a0da09b05b00047dc) (l 0x154d44924564133d738f39635134e35831030f3172d42d02d92952912922532141d51961571180d8099059000075a) e e) (n (l 0x154124114193d13d739338f39735435235831631131b2d82d22da2942932952542562132191d51da1961971581190da09b05b000089c) (l 0x154134183d23d03da39239139b3533513573143113192d42d22d729629329a2542562152191d51d81961971581190da09b05b000089c) e e)) (n (n (l 0x123d03d339039335430f30d3152d12d02d729128d29825225125621420e2161d51d21d81971931541150d609705800007d9) (l 0x154d44924574133d03d639138f39835931030d3162d42cd2d72952912922532141d51961571180d8099059000075a) e e) (n (l 0x144554124143d33d639339239735034f3593123113182d52d32da2962912982572542151d61971581190d909a05a00007db) (l 0x164d94934163d739138f39835135035431230f3152d42d12da2952902932522572142181d51d61971581190d909a05a000081b) e e) (n (l 0x154524163d239138f39435334f3573133103182d42d02d62952912522131d41951561170d709805800006d9) (l 0x155144d64964574134114193d13da39339239835534f35b3173123142d828b2952562171d819915911a0da09b05b00007dc) e e) (n (l 0x165544134114173d539934e35831130d3172d22ce2d629229129825325225a21320f2191d41cf1da1941951561170d809905a000089b) (l 0x164d54d44954524564124173d03d839934f34e35a31130e3142d728b2942532552161d71981581190d909a05a000079b) e e)))) (n (n (n (n (l 0x1a65b5914133d439139335234e35531430f3152d22d02d729028f29825125a21321b1d41c81d91921891971561551581161180d70d909a05b000099c) (l 0x164944554114173d03d939139a35631330d3172d42cd2d829228e29825324f2542122151d31d91951961571180d909a05a000085b) (l 0x144954564114173d23d03d83933913993533523533142cc2d42952552161d61971571180d809905900006da) e) (n (l 0x144d23d13d338f39534e3563113103192d02cd2d82922902952542512572162122171d31d91981941551160d7098059000081a) (l 0x144d54964534173d839038f39935135035631230f3152d42d12d229724a2532141d51961571180d8099059000075a) e e) (n (l 0x144534524554163d23d539339735235035830f30e3192d42d02da2962932972542552161d71981581190d909a05a00007db) (l 0x164d44d54193d23d13da3923903983543513563153113182d72d22db2972902952542592132161d719815911a0da09b05b000085c) e e) (n (l 0x1649545741039334f35430f30e3152cd2d828e29325124a25621420b2171d21cf1d11901931521581141150d60970580000819) (l 0x144d54954534163d03d739139039835234f3593143113122d628b2932542151d61971571180d8099059000071a) e e)) (n (n (l 0x134543d33d03d639039535134e3573123103152d42d22d829229129925625325a2172142191d81d51961571180d909a05a000085b) (l 0x164514143d738f39935034f35331230e3152d22d02d82952932942512542132161d21d81971951561170d809905900007da) (l 0x165174d54964574183d03d939138f39a35235035b3123113182d42d32d52932952542562171d819915911a0da09b05b000081c) e) (n (l 0x165154d24114173d13d739335035930e30d3182d22ce2d829628f2952542512522191c81d31941551160d709805900007da) (l 0x134524554163d738f39835034f35431230e3142d32d02d62952912522131d41951561170d709805800006d9) e e) (n (l 0x164114173d23d13d43933923983533503553143113192d52d22d329624a2542151d61971571180d8099059000075a) (l 0x185d34524554144114163d23d63943973523583133192d32ce2d929528f29a25424c25b21520d2161da1871971581190da09b05b00008dc) e e) (n (l 0x144d44964564124173d33d939239b34f34e35a3133113182d52d02d82972912952542592152161d719815911a0da09b05b000085c) (l 0x144d64934153d13d03d739139635831130d3192cd2d429228e29a25524b2582172102151d41d919219a1531561170d809905a000089b) e e)) (n (n (l 0x144124114153d638f3953533513563133123172d12ce2d829228f2992542532542171c81d51961571180d809905900007da) (l 0x124533d13d539038f39735235035831431331a2d42d02d829629129925525225921621321b1d71d41d619519a1571581190da09b05b000091c) e e) (n (l 0x124524133d539138f39734f35831030d3142d32d02d62942912962552522131d41951561170d70980580000719) (l 0x155174d649945841a3d13d03db3923903943533523563153113182d32d92972942552161d719815911a0da09b05b00007dc) e e) (n (l 0x154d44d64564143d23d739239535235135a31030e3192d02cf2d82972912982532542151d61971581190d909a05a00007db) (l 0x155144954584134124193d33d13d739639339b35635135a3173123142d828b2952562171d819915911a0da09b05b00007dc) e e) (n (l 0x40d44d54924564173d13d03d939635334e35831730e3152d42d02da29829129a2592522131d41951561170d809905a00047db) (l 0x134554163d13d739139039435234f3583123103142d32d22932542151d51961561170d70980580000699) e e)) (n (n (l 0x174944534114163d03d939535334e35631430e3182d52cf2da2922912932522552142181d71d61971581190d909a05a000081b) (l 0x154524564134124193d839138f39535435335b3143123172d62cf2da29729329825425a2192151d61971581190da09b05b000085c) e e) (n (l 0xf39034f30d3132ce2d129028b29225124c24d2121ce1c818f1501110d20930530000594) (l 0x134143d03d63933923983513503593123113162d52cf2d729429129a25725225b2152132181d41d819519a1561591171190da09b05b000091c) e e) (n (l 0x164d54d44944574153d23d03d839039a35134e35931731131b2d62d22d42932992582552161d719815911a0da09b05b000081c) (l 0x165174124173d33d13da39139935335235b3123113152d42d02d829529329825624e25a2142191d51d61971581190da09b05b000089c) e e) (n (l 0x174913d03d23933543152d02d329128c29424f24d25621020e2171cc1cb1d818e18d1961551511531121150d40d80960970580000899) (l 0x165554584114193d23d03da39339139b3533523573143123172d62d32d82942992542552161d719815911a0da09b05b000081c) e e))) (n (n (n (l 0x196175924534143d13d539039335235531430d3162d02cf2d729128e29825325921221a1d41c81db19518919a15615b1171180d909a05b000095c) (l 0x144954534573d639834f34e35231030e3132d02cf2d629429725524a2582102111d21931541150d60970580000759) (l 0x155164d74954564183d938f39735034e35a31130f31b2d12d02d829429229925325225b21321a1d41d51961571180d909a05b000089c) e) (n (l 0x155134124143d03d638f39735235135a31130e3192d32d12d62952922982572532582142151d61971581190d909a05a000081b) (l 0x154d44d64564153d23d939138f39a3523503573143123182d72d02db29829129a2532592142151d61971581190da09b05b000085c) e e) (n (l 0x1538f39635034f35331130f3122d12d02d429228e2972532502542112161d51d21931541150d60970570000718) (l 0x124133d139534e35630e3122cf2cc2d429028d29124f2532102141d11d21931541150d50960560000697) e e) (n (l 0x114123d03d63913973523573133103162d42cf2d829429129825525325a20e20d2191d31d21db19519419a15915515711611b0d80d909a05b000099c) (l 0x144d54934584193d13d03da3923913963553503573143123172d62d32942552161d71981581190d909a05a000075b) e e)) (n (n (l 0x144954144114173d13d639238f3983533513563153133192d32d22da29729429b2582552562171d819915911a0da09b05b000085c) (l 0x174924554183d03d939139039435334f35631431131a2d62d32d52922952532572142161d71981581190d909a05a00007db) (l 0x165154d44d54964574183d23d13d939039a35134e35b3123103172d32d82942952562171d819915911a0da09b05b00007dc) e) (n (l 0x144d24114153d139235630e30d3172cf2cd2d529428e29625324f2502111d21931541150d609705700006d8) (l 0x175955144d24554114183d939039a34f34e35631230f3172d32d12d229824a2592132141d51961571180d909a05a00007db) e e) (n (l 0x103d139135230f30e3132d22cd2d429028d29525324e24f2101d11921531140d40950550000616) (l 0x195923d439339139835035631030f3182d52cf2d729329029725225125a21420d2191d31d21da19519119b15515415711611b0d80d909a05b000099c) e e) (n (l 0x154534524564134163da39238f39735435235b3143133182d72cf2d92982902952542592152161d719815911a0da09b05b000085c) (l 0x134944534153d13d03d839935034e3563123113172d42ce2d52922972562532141d51961571180d8099059000075a) e e)) (n (n (l 0x194d44554143d639039535234f3563123113172cf2ce2da2912902982532522542132171d51d81961971581190d909a05a000085b) (l 0x155164d34183d739139039635235135931130f31a2d22d02d729428f2982552522592132141d51961571180d909a05a000081b) e e) (n (l 0x154534524564173d23d639439239a3543583133103192d42d32db29028f29725524d25821521a1d91d61971581190da09b05b000089c) (l 0x155164d749845941241141a3d33d13d639439239b3553533543172cc2d52962572181d819915911a0da09b05b000079c) e e) (n (l 0x165154534524574163d739238f39835334f35931231b2d32d02d829428c29a25525025a2142191d51d61971581190da09b05b000089c) (l 0x155164974534183d03d939039435134e35531230f3132d12d32922942552161d61971571180d8099059000071a) e e) (n (l 0x164d54924133d439138f39735135035830f3192d42d02d729528c29a25625125921321a1d21d81941951561170d809905a000085b) (l 0x185575164114143d23d13d939239835731030d3192d32d12da29328d29b25325225621520e2161d41da1951971581190da09b05b00008dc) e e)) (n (n (l 0x154554144124163d13d639439339835234f35931331231a2d32d12db2972942972552592182161d719815911a0da09b05b000085c) (l 0x175144954534524564183d33d839239039934f35a31331031b2cd2d729528b2962592092161d51da1941971581190da09b05b000089c) e e) (n (l 0x175944534524554153d23d839239634f35831330d3192d32d02db29429029a25724e25a2192142151db1871961571180d909a05b00008dc) (l 0x144d649645741439834f34e35930e3152d02cc2d329228f29525124f2542102151d21d71911981531561170d8099059000081a) e e) (n (l 0x165575184584124193d33d23db39339139535435035731631231a2d92d12d329a24a2542151d71961581190da09b05b000081c) (l 0x134964564173d23d03d839039934e35a3123113152d32cd2d72942912942532552142181d51d61971581190d909a05a000081b) e e) (n (l 0x164d33d43903953523503543123113172d828f28e29725124f2562112102191d21cb1d819518b1941531591151160d7098059000089a) (l 0x124554114143d13d739239834e35930f31a2cd2cc2d62932922972532502562152142141d31d91951981561571180d909a05a000089b) e e))) (n (n (n (l 0x185944534114153d23d339535434e35631030f3172d22ce2d829229129925325b21420921a1d71d51da1961991571581190da09b05b000091c) (l 0x1655751849845941a3d13d03d539339039435335135931631231b2d72d22d329a24a2542151d61971581190da09b05b000081c) (l 0x155164d54974564124114183d13d939239b34e35a30f30d3172d42d32d82932992542552161d719815911a0da09b05b000081c) e) (n (l 0x154564134124153d43d33d739139835235135931431231b2d32ce2da29629429925825a2172151d61971581190da09b05b000085c) (l 0x134924554163d739039835034f35431130e3142d32cf2d52912922532141d51961561170d709805800006d9) e e) (n (l 0x144554124163d23d63933913973533583133123192cf2cd2da2912902952542572142181d51d61971581190d909a05a000081b) (l 0x144564163d33d13d739339239935235035531431031b2d52d22d829729129a25825325a2142191d51d61971581190da09b05b000089c) e e) (n (l 0x134944153d03d439535830e30d3162d12cd2d729128e29625224f2572132102181d11d21931541150d70960580000799) (l 0xb0cb0934954544163d03d739039235134e35831330f3142d12d22932542151d51961561170d70980580008699) e e)) (n (n (l 0x155134113d03d438f3963533563123113172cd2d729229029925124b25821220e21a1d51d31d919419815515a1161170d809905a00008db) (l 0x155194d24114133d639435034e35731230f31a2cf2ce2d629529129825725125b2182122161d31db19419a1551591171180d909a05b000091c) (l 0x155164d749845245941341141a3d43d23db39439339535630d3152d62972572181d819915911a0da09b05b000075c) e) (n (l 0x165134944524554134173d23d739835034e35930e31a2d32cc2db29529129825624f25a2142191d51d61971581190da09b05b000089c) (l 0x165574d54584124173d23d13da39039935135b30e30d3162d42d22d829429329925325a2142151d61971581190da09b05b000085c) e e) (n (l 0x144934954544114163d03d739339139835235931330f31a2d52cd2d72962942552161d71981581190d909a05a000079b) (l 0x164934953d13d03d839a35034e3583133113162d42d12d729429029925724e2552122151d41d91931961571180d909a05a000085b) e e) (n (l 0x155134524544173d13d639239039934f35a3123182d32d02d829728c29625524d2592132141d51961571180d909a05a000081b) (l 0x144934964534574183d13da39239039535434f35931531331b2d62d02d429724a25a2152191d81d61971581190da09b05b000085c) e e)) (n (n (l 0x175985534114123d13d539039635235731430f3182d12d929428b29925325225a21421321b1ce1cd1d619519a1571581190da09b05b000091c) (l 0x134924113d539634f35730f30e3142d02cd2d429328e2912502552112121d31941551160d609705700006d8) e e) (n (l 0x175585134524544114163d23d939039a3583133172cf2d929228d29a25324b25b20d20c2161d51ce1d619419b1551571180d909a05b000091c) (l 0x818718f3913503523103132ce2cc2d428f28d29225124e20f1d01911521130d30940540008595) e e) (n (l 0x154d44d64153d639238f39735235135931130f31a2d12d02d829429229b2572502562142181d51d819719915315911a0da09b05b00008dc) (l 0x185d95514123d439038f39535334f3563123113162d42d32d729029b25224a25a2132112191d81d41db19519a1561571180d909a05b000091c) e e) (n (l 0x144d64554524173d539039635034f35930e3172d32cc2d829428f2922512582122131d41951561170d8099059000079a) (l 0x144d54944153d639138f39735135035830f3192d02cc2d32922912962522572132141d51961571180d8099059000079a) e e)) (n (n (l 0x103d239435231030d3132d12cd2d328f28e29525124e24f2111d01c81921531140d40950550000656) (l 0x144d34554124163d23d13d839039a34e35631430d3172d52d12d92972922992582532141d51961571180d909a05a00007db) e e) (n (l 0x175944143d33d23d839239139935335135b3113103162d52d22d829729329a25925025521421a1d51d61971581190da09b05b000089c) (l 0x144974534103d239634f34e35830e3132d12cc2d529428f2902552092121d11d51931961541561170d70980580000799) e e) (n (l 0x144d34954554173d13d639238f39935235035a31631031b2d82d12d829729429a2532592142151d61971581190da09b05b000085c) (l 0x144d54934554163d13d03d939039a35235135731430e3182d62d22d82972932542151d61971581190d909a05a000079b) e e) (n (l 0x165134524544153d539339635730e30d3182d22cd2d729128f29925225025a21020f2191d81d31d51941961571180d909a05a000089b) (l 0x154d44d54564124173d23d13d939039a35135b30e30d3182d42d22d829729629a2532592142151d61971581190da09b05b000085c) e e))) (n (n (n (l 0x134143d03d539339139535435235631130f3182d22d02d929229129a25625325821721421b1d91d51d719619a1571581190da09b05b000091c) (l 0x134954143d639038f39235134f3573113103142d32d829528b2962512522131d41951561170d70980580000719) (l 0x155164d54964574114183d939238f39a35134f35b3123103172d42d32d82932992542552161d719815911a0da09b05b000081c) e) (n (l 0x164534524554144134183d23d939439239735534f35a31731331b2d62d42d52962572181d819915911a0da09b05b00007dc) (l 0x155164d74564183d23d03d939239139a35335235731431031b2d52d12d829329a2592542151d61971581190da09b05b000081c) e e) (n (l 0x153d03d63913903943523503533123113172d32cf2d82942912962552522131d41951561170d70980580000719) (l 0x155144524564134124183d739834e35731330f31a2d12cd2db29228e29925624f2592152132161d41da1951971581190da09b05b00008dc) e e) (n (l 0x144544124153d13d639238f39a35035931331231b2d32cd2d82952932982572512562142171d51d719619a1591581190da09b05b00008dc) (l 0x124544153d639038f39735134f3533123103112d328b2922532141d41951551160d60970570000658) e e)) (n (n (l 0x195194d54d23d639735034f35631130f31a2d22ce2da29129029b25024e2572152112181d41d21d619419815515811711b0d30d909a05b000095c) (l 0x144953d739139039935034f3553123113162d32d02d829329129625424f2582122171d31d41951561170d809905900007da) e e) (n (l 0x155144924114133d13d739039735630f30d3182cd2d929128b29625524e2532122181d31d41951561170d809905900007da) (l 0x175164d54524584124163d739138f39a34f35b31030d3152d32d929429229925824b25521421a1d31d61971581190da09b05b000089c) e e) (n (l 0x165154524574163d13d739338f39835335235931231031b2d32d529428b29a25825025a2142191d51d61971581190da09b05b000089c) (l 0x155144554173d23d03d839239139635335235931331031a2d62d12d72932942552161d71981581190d909a05a000079b) e e) (n (l 0x154944534523d739634f35331030d3142d02ce2d629528e28f2502092111d21931541150d609705700006d8) (l 0x165174d54524564114183d23d739935234e35a30e3142d32cf2db29528c29925825025521421a1d31d61971581190da09b05b000089c) e e)) (n (n (l 0x175134944524554124153d839338f39934f35a31031b2d12cd2d829628c2972562532562152191d41d719815911a0da09b05b000089c) (l 0x144d24114133d03d738f39635235830d3192ce2cc2d729429129625525125a21521221a1d31d91941981551561170d809905a000089b) e e) (n (l 0x155154d64964534574144124183d13d939239a35334e35b31430f3152d728b2962572181d819915911a0da09b05b00007dc) (l 0x165154d94934153d13d739435134e35831131031a2ce2d829228b29725624f25b2192102171d21d419319815515a1161190da09b05b000091c) e e) (n (l 0x134934544153d03d639138f3973523503583143113192d52d22d32942552161d61971571180d8099059000071a) (l 0x134944524153d439038f39634f3573103152d12cc2d829328d2962512522131d41951561170d70980580000719) e e) (n (l 0x165544524554114193d03d839339239835734f35a31631231b2d72d32d42932992542552161d719815911a0da09b05b000081c) (l 0x165544d34554173d03d839239139935134f35a3123103162d42d22d329724a2582142151d61971581190d909a05a00007db) e e)) (n (n (l 0x134114143d13d439535034e3563123113182d22ce2d929329229725524f2572162132141d51961571180d809905900007da) (l 0x134944554143d639038f39735830f30d3122d12d02d529328d2962512522131d41951561170d70980580000719) e e) (n (l 0x184934534153d03d439139634f34e3593103142d22cc2d72952912932522572162141d51961571180d8099059000079a) (l 0x134944574133d439534f34e35830f3112d02cc2d629228e2932502562112151d21d41951561170d70980580000759) e e) (n (l 0x134934564124153d43d03d839439139935535135a3173123172d62d32942552161d71981581190d909a05a000075b) (l 0x144d54924564133d13d03d739039835135631430d3192d52ce2d22932542151d61971571180d8099059000071a) e e) (n (l 0x165574554193d03d839338f3973523503563133123182d42d22da29429329b25425125a2192112151d61971581190da09b05b000089c) (l 0x154d44d44954564124114173d838f39935134e35a31230f3162d32d42952562171d71981581190d909a05a000075b) e e)))) (n (n (n (n (l 0x195513d239435134e35331230f3142d32d02d629028f29725024e25821121a1d21c81d61951931991571541581151180d60da09709905a000095b) (l 0x175164d54944564114193d739238f39835134f35a31031b2d22d829328b29925524c25521321a1d41d61971581190da09b05b000089c) (l 0x155134114173d73963513553113182d22cc2da29328e29625224f25921221021b1ce1cd1da19918f19815415315a1141190d60d809709b05505b00009dc) e) (n (l 0x134143d33d13d639039535235035731130e3182d22d12da29429229925725325b2182142191d61d51da19519b1561571180d909a05b000091c) (l 0x144d34954554173d13d839238f39a3523503563143103192d62d12d329724a2592182141d51961571180d909a05a00007db) e e) (n (l 0x154974534554144163d43d33d839139039935335235a31631231b2d72d42d52962572181d819915911a0da09b05b00007dc) (l 0x155184d44554193d23d03da39239139735335035731631231b2d62d12d42932992582552161d719815911a0da09b05b000081c) e e) (n (l 0x165174d84914123d03d539139635730e30d31a2cf2d929028d29525324b2582142112131d21d519419a1591561170d809905a000089b) (l 0x144564173d23d03da3923913953533523583143103192d52d12d62932972532592182141d51961571180d909a05a00007db) e e)) (n (n (l 0x124114133d03d339435235631130e3172ce2cd2d529429129825525225921620f2141d31d81971951561170d8099059000081a) (l 0x155194d84944524153d338f39635134e35a31030f3172d62d02db2972912952522542132181d61da1991971581190da09b05b000089c) (l 0x155164d44d64954524574183d939038f39a35134f35b3123103172d32d82942952562171d819915911a0da09b05b00007dc) e) (n (l 0x155164564124153d739339239935234f35a31330f31b2d32d12d829429029825725125921421b1da1d51961571180d909a05b000089c) (l 0x155174d64d24564114183d938f39a35034e35431230f3172d52d12d229824a2592132141d51961571180d909a05a00007db) e e) (n (l 0x144534574114163d33d23d939039a35234e3553143123182d52d32d429624a2582172151d61971581190d909a05a00007db) (l 0x133d13d03d63953513553123103182d02ce2d929229129725424d25721320e2161d41d21d81931991541551160d7098059000085a) e e) (n (l 0x91934934544124143d839138f39735534f35631531131a2d72d02d929629229325820921a1d91d41951561170d809905a000481b) (l 0x185d44d445541241141a3d23d739935234e35b30e3162d52cc2d829328f29a25925125621b1c81d51931961541571180d909a05b00008dc) e e)) (n (n (l 0x175534544114163d639239039735135831430f3182d32d22d929228d29b25324f25a2152142191d51da1961971581190da09b05b00008dc) (l 0x155164d84954114143d239335135730e30d3192d12cf2da28f28e2972562502542122181d31d91951961571180d909a05a000085b) e e) (n (l 0x165524554114163d33d23d739239935435135831431331a2d42ce2db2932902972552592182161d719815911a0da09b05b000085c) (l 0x144d54964584193d13d03da3923913953533503573143123172d62d32942552161d71981581190d909a05a000075b) e e) (n (l 0xa1965555144934974524574163d33d839339b35034e35a31030f3192d82d12d429924a2552161d719815911a0da09b05b000481c) (l 0x154d44d64193d23d13db3913903963543523573153123182d72d12da29829029925325a2142151d61971581190da09b05b000085c) e e) (n (l 0xa11655751349445841241141a3d539338f39935834f35731631231b2d92d12d329a24a2542151d61971581190da09b05b000481c) (l 0x144534524574163d23d839339635435035930e31a2cf2cc2db2922902972552532582152142191d51db19a1961571180d909a05b00008dc) e e)) (n (n (l 0x124544114153d03d739435334e35531230e3182d32cf2d92962912932522562142151d61971571180d8099059000079a) (l 0x134944524153d438f39635034e35730f3182cc2d529129029625324b2572112121d31941551160d70980580000759) e e) (n (l 0x185575544114133d23d03d63933963513593143182d12d929228b29725224d25b21320c21a1d41ce1d619519b15a1571180d909a05b000091c) (l 0x144d54153d13d83923913993523503563133113172d62d22db29428f29a2572502552132181d41d819619915715911a0da09b05b00008dc) e e) (n (l 0x154944934534143d03d739638f39835535035a3163113192d72d12d32922942552171d61981581190d909a05a000079b) (l 0x155164124114183d33d23da39139b3533513573143123162d52d32d929728e2982542592152161d719815911a0da09b05b000085c) e e) (n (l 0x174d24114133d53943563113152d22cd2d429028e29724d24c25821120f2191cf1ce1d81961921951531561141170d8099059000089a) (l 0x165575144954584114193d23d03da39339139b3533523573163133142d828b2952562171d819915911a0da09b05b00007dc) e e))) (n (n (n (l 0x165524123d338f3943513543133103152cf2cd2d629128e2972512502582122191d31c81da19719419915615a1151180d70d809905a000091b) (l 0x165574d34544124114183d539835134e35a31230f31b2d42ce2d929628f29925725225b21321a1d41d51961571180d909a05b000089c) (l 0x155164d54964574114183d23d03d939a35134e35b31230e3182d32d729428b29925425a2132151d61971581190da09b05b000085c) e) (n (l 0x144134124163d23d13d839139935335135531430e3172d52d22da2962932972542552161d71981581190d909a05a00007db) (l 0x154954584124193d33d03da39339139635435335731631131b2d72d22d82942992542552161d719815911a0da09b05b000081c) e e) (n (l 0x134923d539038f39435134f3573103182d12d02d429328c2962552512562122131d41951561170d70980580000759) (l 0x185154554124163d33d739339239935035a3123182cf2d929128b29b25325125621420c21a1d71cd1d51941971561581190da09b05b000091c) e e) (n (l 0x114123d03d839735134e35631230e3172d32cf2d629429029a2532512592142122191d51d31db19519419a15815515711611b0d80d909a05b000099c) (l 0x154974584134114193d33d23d639439339a35535135b3163123172d42d82942952562171d819915911a0da09b05b00007dc) e e)) (n (n (l 0x113d139335034f35431030e3162ce2d329228b29525225025721420f2121d11d51931941551160d60970570000758) (l 0x165154d24114173d13d339935431030d3182d12ce2da28e28d29925625225821721221b1d51cf1d919319715415811511a0d60da09b05b000095c) (l 0x155164d44d54964574183d13d939038f39a35235035b3123113172d42d82932952562171d819915911a0da09b05b00007dc) e) (n (l 0x114123d339434e35530e3162cf2cc2d229028d29325124f2552142101d11921531140d50960560000697) (l 0x164d74944114163d839139735034f35930e31a2cf2cc2d429329525225125821520a2141d21da1931991551561170d809905a000089b) e e) (n (l 0x144534114133d23d538f39635035731230d3182d22d12d929428e2972552582162131d41951561170d8099059000079a) (l 0x165154134114173d839239139935134f35a3133123172d42d22db29528f29825625325a2142191d51d61971581190da09b05b000089c) e e) (n (l 0x51134924544153d739535034e35631130e3162d32cf2d829428f2912502522131d41951561170d70980580004719) (l 0x144954574183d13d939139039335234f3563133103152d22d62942932542151d61971571180d8099059000071a) e e)) (n (n (l 0x175194d54564153d639238f39835035831231131a2cf2cd2db2912902942532522552132161d41d919719a1571581190da09b05b00008dc) (l 0x155164183d23d13d939139039735335135a3133123172d42d02d62952922982532542151d61971581190d909a05a00007db) e e) (n (l 0xa2185544d44954564163d23d13d939239735335035a31331131b2d02ce2d429724a25921521a1d81d61971581190da09b05b000485c) (l 0x144934964574183d03d939138f3953533503553143113122d32942552161d61971571180d809905900006da) e e) (n (l 0x165154534524574163d23d739339834f34e35a3123103192d42d32db2952902982542592152161d719815911a0da09b05b000085c) (l 0x134954113d638f39734f35231030d3142d32ce2d12902942512522131d41951551160d60970570000698) e e) (n (l 0x155164974114163d938f39a35134f3583123113142d32d02d729528e29325225821321a1d91d41951561170d809905a000081b) (l 0x144d54924114133d13d639039635530f3172d12cd2d828c29924d24a25721420e2131d21d81941951561170d8099059000081a) e e)) (n (n (l 0x144934564124114173d439338f39635534f35831531131a2d92d22d329724a2552142161d71981581190d909a05a00007db) (l 0x155144964534564124173d33d23d939a35035831330d31b2d12ce2d729528e29825425a2192151d61971581190da09b05b000085c) e e) (n (l 0x165155134124114153d739835134e35931130f3172d32cf2da29228e29825625225b21921321a1d41db1951961571180d909a05b00008dc) (l 0x175154114153d439339139635335235831231131a2d22cf2db29628f2992572502592182132151d41da1961971581190da09b05b00008dc) e e) (n (l 0x175955144534124114183d23d839935134e35631531231a2d32ce2db29728f29325920921a1d41db1951961571180d909a05b000089c) (l 0x165154934984564124173d13d739835334e35a30e3192d32cf2db29028c29525425125a2142191d51d61971581190da09b05b000089c) e e) (n (l 0x175554163d13d43933913963533523583192d02cf2d829229029725225125a21320c2191d41cc1d419a1461561151170d809905a00008db) (l 0x175134944564124153d33d13d939239735831330d31a2cd2db29028b29825524e2592162112161d51da1941971581190da09b05b00008dc) e e))) (n (n (n (l 0x144914153d43d03d73933903963523513563153133182d12d929329229a25424b25b2172152191d61d819719815911a0da09b05b00008dc) (l 0x40d34954544574163d939038f39635235731430d3182d32cf2d82952902912522131d41951561170d8099059000475a) (l 0x165154d44d54964524574114183d23d939a34f34e35b31030e3172d32d82942952562171d819915911a0da09b05b00007dc) e) (n (l 0x154124114143d33d23d739139835335135631430e3192d62d22da2952932982572542151d61971581190d909a05a00007db) (l 0x165154534524584163d739039734f35831230d31a2d22ce2db29328f29925525025921421321b1d41da1951961571180d909a05b00008dc) e e) (n (l 0x165155154524574124173d33d639339239934f35831331a2d02cc2db29128d2982542592152161d719815911a0da09b05b000085c) (l 0x144534524564173d639338f39935235035831430f3172d52d02da29529229b25825325a2142191d51d61971581190da09b05b000089c) e e) (n (l 0x144d54964524554163d738f39835035930e30d31a2d02cf2d729329129825425225a2192131d41951561170d809905a000081b) (l 0x134954544163d03d739039235134e35831330f3142d12d22932542151d51961561170d70980580000699) e e)) (n (n (l 0x175544534114163d43d639339239834f3573103182d22d12d929228c29b25324d25a2152142191d51da1961971581190da09b05b00008dc) (l 0x164d33d23d839139039735235035a31130f3152d42d02d62942912992552522592132181d41d71951961571180d909a05a000085b) (l 0xa0ca0924534143d539038f39635134f3573123103112d22932532141d41951551160d60970570008618) e) (n (l 0x144d54554124143d639238f39935134f35a3123172d32cc2d82972902982562512592132141d51961571180d909a05a000081b) (l 0x165574d44d54574124183d03d939239139a34f35b31130d3162d42d22d92932982542552161d719815911a0da09b05b000081c) e e) (n (l 0x165544974524574134163d33d23d839339a35035931130e31b2d42cd2d52942982552562171d819915911a0da09b05b000081c) (l 0x165554d74193d23d13db3913903973533523563143123182d42d12da29829029a2532592142151d61971581190da09b05b000085c) e e) (n (l 0x134944183d539138f39635135035431230f3172d32d02d92962952972512592182121d31941551160d7098059000079a) (l 0x154934964534584114173d23da38f39535435035931431331b2d62ce2d72942992582552161d719815911a0da09b05b000081c) e e)) (n (n (l 0x154554134124163d43d23d73913973543533593133182d22ce2da29429129b25624c2592152181d61d719815911a0da09b05b000089c) (l 0x134923d13d639735134e35831030f3192d02ce2da2932902952542512572152122181d41d31d619419615515a1191170d809905a00008db) e e) (n (l 0x165575134524544114153d23d83973533583133192d22ce2da28f28c29b24e24d2592162102151d41da1961971581190da09b05b00008dc) (l 0x154964514123d339534e35830f30e3172d02cf2d429329029925424d2522112161d31d71941991581551160d7098059000081a) e e) (n (l 0x144544134153d33d23d839039935234e35a31231131b2d52d12d72962932972542562152181d61d819719915911a0da09b05b000089c) (l 0x185d24544114163d539438f3963533503553133123172d12d929228f29b25324b25a2182142191d51da1961971581190da09b05b00008dc) e e) (n (l 0x155194d74964934584163d13d739139039a34f35831430d31b2d52d02d329229a2592542151d61971581190da09b05b000081c) (l 0x165554183d03d939138f39735235135a3123103142d32d12d62932922972532582142191d41d51961571180d909a05a000081b) e e)) (n (n (l 0x175565524503d439238f3963513503593103172d32d12d829328f29a25224c25b2142132191d81d41db19519a1561571180d909a05b000091c) (l 0x155134524544114173d33d639039934e35b30f30d3162d52d22d829729229a25825325a2142191d51d61971581190da09b05b000089c) e e) (n (l 0x165534143d13d03d539039834e3593123113172d42d22da29128d29b2532522572162132191d81d41db19519a1561571180d909a05b000091c) (l 0x155194da4944183d13d03db39039635334e3553123113172d62d12d72942532562122181d51d919719a15814a1190da09b05b000089c) e e) (n (l 0xb2165155174974554124183d33d03da39339139935835135b3163123132d928b2942552161d719815911a0da09b05b00047dc) (l 0x154d44d64564183d23d03d939239139b3503573143123172d52cd2da29829129a2532592142151d61971581190da09b05b000085c) e e) (n (l 0x134924114153d43d13d839935731030d31b2d12ce2d729328e29a25424d25b2152122191d61d31d819619419a1561551571180d909a05b000095c) (l 0x144d64954934554114163d13d738f39835035930d31a2ce2cc2d32922972542582142151d61981571190d909a05a00007db) e e))) (n (n (n (l 0x165543d03d339139435335235531030e3162d12cf2d829229029725225125921721321a1d81d41d91951961571180d909a05a000089b) (l 0x71944d64934554114173d13d839239039935234f35531431a2d62cc2d82972932542151d61971581190d909a05a000479b) (l 0x155164d54964574114183d939239039b35134f35a31230f3172d42d32d82932992542552161d719815911a0da09b05b000081c) e) (n (l 0x134924544143d639138f39535135035730f3152d32cc2d82962902922492131d41951561170d70980580000719) (l 0x134524554144143d539734f34e35830e3162d22cc2d629328f2972502512121d31941551160d70980580000719) e e) (n (l 0x134143d23d03d639139835034e3593123113152d42d12d72952922962532572132141d51961571180d8099059000079a) (l 0x144d64954574153d23d439039835134e35931030f3162d32d12da2972922982532542151d61971581190d909a05a00007db) e e) (n (l 0x165154114143d13d739338f39a35235135b3133123182d52d22d729629029925825325921421a1d51d61971581190da09b05b000089c) (l 0x194944534543d639038f39735831030d31a2cd2d629228b29525325025821520f2161d11d419219715315711511a0d90d809905a00008db) e e)) (n (n (l 0x195965174143d13d539239139735335135831030f3182d32d22db29229029a2552532542151c81d719619a1591581190da09b05b00008dc) (l 0x155164564124153d23d739339b34f34e35a3133113192d32d22d829429029825725125921421b1da1d51961571180d909a05b000089c) e e) (n (l 0x155164d24574124173d838f39635134e35931131a2cf2cc2d42932922982552502592132141d51961571180d909a05a000081b) (l 0x155164d54524574124163d13d938f39b34e35a31030d3182d32d22d82972942952532592142161d719815911a0da09b05b000085c) e e) (n (l 0x155144524564163d33d739339239935134f35831231031a2d52d32db2972902982542592152161d719815911a0da09b05b000085c) (l 0x155134974524143d639038f39835035531130d3192d32cf2d22912962532542151d61971571180d8099059000075a) e e) (n (l 0x155134964523d03d639039835035730f3192cc2d429128d29725324e25821520b2121d11d91931941551160d7098059000081a) (l 0x154934974534584114193d23da38f39635435335631531031b2d72ce2d82942992542552161d719815911a0da09b05b000081c) e e)) (n (n (l 0x144944564134114173d33d23d939239a35135731530d3182d52d32db29628e2952542582162171d819915911a0da09b05b000085c) (l 0x165134124114173d23d839139b34e35a30f30d3192d42d12d629529229725525325921821321b1d41da1951961571180d909a05b00008dc) e e) (n (l 0xb04b0155154d64964534574114183d23d939338f39a35435035b3143123152d728b2962572181d819915911a0da09b05b00087dc) (l 0x144974133d13d235630e30d3182cd2d529028b29425324e25521120e2121d01d519319614f1561141170d10d70980580000819) e e) (n (l 0x113d439235034e35531030f3132d12ce2d629228f2932502512121d31941541150d50960560000657) (l 0x155174d34163d13d738f39835135035931231031b2d22d12d829529229a25424e2552132161d41db19619a1591571180d909a05b00008dc) e e) (n (l 0x51154944534564183d639238f39735334f3573143103192d52d02d12922532141d51961571180d8099059000471a) (l 0x165554584134173d33d23da39139039b3523513563143123192d42d32d72942992582552161d719815911a0da09b05b000081c) e e)) (n (n (l 0x124534114143d13d53923943553103182cd2cc2d929228d29625324e25721620f2171d31d91981941551160d7098059000081a) (l 0x165524153d23d73913963513503573133103182cf2ce2d929329129a25425225b2142132191d81d41d719519a1561581190da09b05b000091c) e e) (n (l 0x155133d23d539138f3963533503583123103192d12d02d729629129b25425225a2182132171d41da19519915615b1171180d909a05b000091c) (l 0x144924143d739139039835134f3553133113192d32d02d629528f2962522572132141d51961571180d8099059000079a) e e) (n (l 0x154d54974534564144114183d43d23d939639239b35a3533543172cc2d52962572181d819915911a0da09b05b000079c) (l 0x134944524143d539038f39634f3573113103182d32cd2d52912922532141d51961561170d709805800006d9) e e) (n (l 0x154534564134124153d43d23d73983513573143192cd2cc2da29228e29b25425325821620e2191d51da1961971581190da09b05b00008dc) (l 0x165554974584134114193d13da39238f39b3533523563143133172d42d82942952562171d819915911a0da09b05b00007dc) e e)))) (n (n (n (n (l 0x124114133d03d33943523543113152d12ce2d628c29825224a25920e20d2171d51cf1d41931961551571161190d80d7098059000089a) (l 0x144934954564153d23d938f39b35335035a3133113172d42d02d829728e29825625125921421b1da1d51961571180d909a05b000089c) (l 0x185154554163d63933913973533523593103182d22cc2da29228f29b25024f25921721121a1d41d31d51941971561581190da09b05b000091c) e) (n (l 0x133d23d13d53913903973503583123103142d32cd2d62942912992552522562132181d71d41951561170d809905900007da) (l 0x154d44d44524564163d939238f39b35135035831730f3172d52d22da29829029925325a2142151d61971581190da09b05b000085c) e e) (n (l 0x174d44944564114153d23d839139935034f35531330e31a2d62d22d42932952562171d71981581190d909a05a000079b) (l 0x144954564133d738f39834f35231030d3142d12ce2d32902932512552122141d51961561170d70980580000719) e e) (n (l 0x174d64954544153d03d839039935431130d3182d22cd2d629328e29a25724f2522112141d31da1991951561170d809905a000085b) (l 0x144d34954564193d23d03da3923913983553503573143113132d628b2982572542151d61971581190d909a05a000079b) e e)) (n (n (l 0x134543d33d03d539139535435235631030e3172d22d02d829229129925625325a2172142181d51d61971581190d909a05a000085b) (l 0x144d74944524133d539139834f34e35931030f3162d52d02da2962912932522582142171d51d61971581190d909a05a000081b) (l 0x155154d64974534584193d13d03da39239039b3533523563143172d42d52962572181d819915911a0da09b05b000079c) e) (n (l 0x144d64153d23d13d83913903953533503563143123192d72d12da2972922992582532141d51961571180d909a05a00007db) (l 0x155174d64d64524574124183d539238f39a35930f30d31b2d02cd2d829429129a2532592142151d61971581190da09b05b000085c) e e) (n (l 0x144534564114183d03d939238f39a3533523553143123172d52d32d72962942552161d71981581190d909a05a000079b) (l 0x175955184d24114133d03d439535630f30d3182d12cd2d929128e29a25224e25921721221a1d31d41951561170d809905a000085b) e e) (n (l 0x81d34944524534143da39038f39635534f3573153103182d62d12d92972922992582532141d51961571180d909a05a00047db) (l 0x165565144534124114173d23d939a34f34e35831531231b2d32ce2d829729129325920921b1d41da1951961571180d909a05b000089c) e e)) (n (n (l 0x124123d539138f39435135035630f3142d32cc2d72932912982552502532122141d51961561170d70980580000759) (l 0x144564114183d23d03d939339239535435235a3153133172d62d32db2972912982542592152161d719815911a0da09b05b000085c) e e) (n (l 0x155144564163d23d13d539339239735235a31030d3182d32d02d92932912972542552161d71981581190d909a05a00007db) (l 0x154d44d64964554114183d03da38f39b35234e3573143113192d72d22d92932982542552161d719815911a0da09b05b000081c) e e) (n (l 0x134944544153d23d639239139735034f3583133103192d52d12d329624a2542151d61971571180d8099059000075a) (l 0x1545a41241141b3d33d23d53943933973563523593163113182d72d32d82942992542552161d719815911a0da09b05b000081c) e e) (n (l 0x155164d34554124163d23d739039835235135a30e3172d42cf2d929828c29b25925125521321a1d41d61971581190da09b05b000089c) (l 0x154d44924114143d639535134e35730e3182d12cf2d928f28c2962532502582122171d31d41951561170d809905900007da) e e)) (n (n (l 0x144143d33d13d53923913963503563133123182d12cd2d929229029a2572532572142181d51d91951961571180d909a05a000085b) (l 0x144924163d13d539139039834f35930d3172d32d12d529428c2972562502532122181d31d41951561170d809905900007da) e e) (n (l 0x144524554134114163d23d63933973543573153182d22cc2d929328d29a25424e25b21520f21a1d91db1981961571180d909a05b00008dc) (l 0x1649645339734f34e35831030f3142d12d02d329229029525424f25921520e2131d11d91921981541571151160d7098059000085a) e e) (n (l 0x165544d34574173d23d539239935235135a3113103182d42ce2d829628f29b25925025b21321a1d41d51961571180d909a05b000089c) (l 0x144924554153d639138f39834f3593113103162d32d02d729428d2932522572132141d51961571180d8099059000079a) e e) (n (l 0x134974553d239435530d3132d02cc2d629028e29425024f25720e20d2181cf1d61911871951511541121160d30d70980580000859) (l 0x134944554163d03d739138f3983523503593123113142d32d52932942552161d61971571180d8099059000071a) e e))) (n (n (n (l 0x124534153d13d03d639439039735335235731531431a2d12d829328b29925425225b2162152181d61da1991971581190da09b05b00008dc) (l 0x175164d54944554163d03d839039835931130d31a2d22d12db29228d29925324e25a21720f2151d31db1941961571180d909a05b00008dc) (l 0x155164d54974564124114183d939139a34f34e35b31230f3172d42d32d82942992532552161d719815911a0da09b05b000081c) e) (n (l 0x154d33d03d73913903963523513583123103162d42cf2da2942912992572522552142181d31d91951961571180d909a05a000085b) (l 0x155144d64964584124193d33d03da39339139735535135b3173123142d828b2952562171d819915911a0da09b05b00007dc) e e) (n (l 0x175975134544114153d23d639239139a35235831330d3192d32cf2db2952902942552092181d61da1991971581190da09b05b000089c) (l 0x175134964524554124183d33d739835034e35931330e31a2d12db28f29625524a25921420b2161d41da1951971581190da09b05b00008dc) e e) (n (l 0x195534143d03d539735134f35631231031a2d12ce2d929329129a25425225b21220e2181d71d31d81961941981551571161190da09b05b000095c) (l 0x155144d64974584134114193d33d23da39639139b3553523543172cc2d52962572181d819915911a0da09b05b000079c) e e)) (n (n (l 0x144d238f39335034e35430f3152d02cc2d629128f2952522512582112102171d61d21d71931941551160d709805800007d9) (l 0x1141239039434f34e35731130f3162d32d22d929328f2962552502582142112181d51d21da19719319515415a1161190d70d809905a000091b) (l 0x155154d64974584114193d23d03da39339139b3533523563143172d42d52962572181d819915911a0da09b05b000079c) e) (n (l 0x185124533d13d639339039734f35a31030d31b2d22d02d52942912982562522592152132171d41d719519915615b11a1180d909a05b000091c) (l 0x144d64934114163d03d739139834e35930f31a2cd2cc2d52922912972552542532122191d41d81951961571180d909a05a000085b) e e) (n (l 0x144123d13d538f3973513503533123103162d32d12d829428e2962552522131d41951561170d70980580000719) (l 0x165154134114173d839239139935134f35b3133123172d42d22da29528f29825625325a2142191d51d61971581190da09b05b000089c) e e) (n (l 0x164d94924114153d13d439139634e35730f31a2cc2d429328b29825524d2582172102141d21d919319a1551561170d809905a000089b) (l 0x154574124163d23d13d83903993513543133123162d32ce2da29728d2952532552142181d41d61971581190d909a05a000081b) e e)) (n (n (l 0x1a5154964554163d33d03d839139835335235931030e31b2d22d12d72942932972592092151d41d719619815911a0da09b05b000089c) (l 0x165154114163d33d03da39239139b3533523573143113182d72d22d92982932952542592152161d719815911a0da09b05b000085c) e e) (n (l 0x175144d64954554163d33d03d839039935335135b31230e31a2d22d12d82942992572552161d719815911a0da09b05b000081c) (l 0x91871924114153d339139335234f35631430e3172d42cf2d02912522131d41951551160d60970570008658) e e) (n (l 0x144944554134163d33d739139039835134f35931331231a2d52d22d72962942552161d71981581190d909a05a000079b) (l 0x134944544153d239634e35531030d3182cf2ce2d629128f2972532502572112121d31941551160d70980580000759) e e) (n (l 0x155164d74524564193d03da39239039b35335235731430f3182d52d12d829329a2592542151d61971581190da09b05b000081c) (l 0x164d24534114143d13d638f39735235930d31a2ce2cc2d82952922982572502542132151d41d91951961571180d909a05a000085b) e e)) (n (n (l 0x144944564134124173d33d13d939139635534e35831531331b2da2d22d52942982572562171d819915911a0da09b05b000081c) (l 0x165575164d24544114153d13d738f39835235a30d31b2ce2cc2d929329229925825025521421a1d31d61971581190da09b05b000089c) e e) (n (l 0x134124114143d539139435235730e30d3162d12cf2d929328f2982552522562132181d71d41951561170d809905900007da) (l 0x134143d03d53933923973513503593123113162d42d12d829528f29a25625225b2182132171d41da19519915615b1171180d909a05b000091c) e e) (n (l 0x165544d34574173d23d839239139b35135035531431231a2d62cf2d929829029925325a2142151d61971581190da09b05b000085c) (l 0x155144934964564173d33d03d839239935335135a30e31b2d02cc2d72952912992542582152161d719815911a0da09b05b000085c) e e) (n (l 0x165144153d13d539339239735831030f3172d22d02d629229129925325125a21320d2191d81cd1d51941961571180d909a05a000089b) (l 0x154564124173d23d13d839039934e35a31130d3142d32d22d72962932952532552142181d41d61971581190d909a05a000081b) e e))) (n (n (n (l 0x144503d238f3923533112cf2cc2d529028d29724d24c2542132102161d51ce1d31921961511541150d60970570000798) (l 0x51124514153d739434f34e35331030e3132d22d629428b29024f2562152111d21931541150d609705700046d8) (l 0x155154d64974534524584193d03da39238f39b3533503563143172d42d52962572181d819915911a0da09b05b000079c) e) (n (l 0x154564114173d33d23d639439239835335035a31231131b2d42d32d92972942982552592152161d719815911a0da09b05b000085c) (l 0x134954544524143d539734e35830f30e3162d02cd2d629328f2902572092181d11d21931541150d60970580000759) e e) (n (l 0x165555144534524564124173d23d739339a34e35830f3192d32cc2db29028d29825425a2192151d61971581190da09b05b000085c) (l 0x124534143d239534e35630f30e3172cd2d429028b29325124f2552102161d11d21931541150d60970570000718) e e) (n (l 0x144d44964564183d23d739039735335135a31230e31b2d02cf2d929529129925825325521421a1d51d61971581190da09b05b000089c) (l 0xa1ca1934943d03d539039235134e35631330f3112d029124a24b2121d31941541150d50960560008617) e e)) (n (n (l 0x134153d33d439139039535235135730f3172d22d02da29128c2992542522582162132161d41d81951991561571180d909a05a000089b) (l 0x134944564103d339535730e30d3182cf2ce2d429228d29525124f2532102161d11d71921941551160d70980580000799) (l 0xa1cd18c14614b10510a0c40c908308804204700600100003ce) e) (n (l 0x155144964564134173d33d23da39239139b35335931530d3192d82d02d829729129425a2092151d61971581190da09b05b000085c) (l 0x165544d34974544114183d03d939a34f34e3553123113172d62ce2d82922932542151d61971581190d909a05a000079b) e e) (n (l 0x124534133d439139534f34e3563113103172d22cf2d82942902952522532141d51961561170d70980580000719) (l 0x154d34554183d23d13d939239039635435235731431131a2d62d02d329724a2582142151d61971581190d909a05a00007db) e e) (n (l 0x165544114153d03d838f39335235135731230e3192d62d12da2972932942532592122181d41d51961571180d909a05a000081b) (l 0x144d64954544124114173d13d838f39935235531330d31a2d62ce2d72932942552161d71981581190d909a05a000079b) e e)) (n (n (l 0x144944564134114173d33d23d839139935235731530e31b2d62cd2da2952932952542582162171d819915911a0da09b05b000085c) (l 0x124114153d639239635831030d3172d12cf2d928f28d29425325125821420e2171d31d21d51931951541561170d8099059000085a) e e) (n (l 0x165155154534524574173d23d639339039835235931331a2cf2cc2db29028d2992542582152161d719815911a0da09b05b000085c) (l 0x134564153d23d439734e35830e3112d02cc2d329228d29124f2542102141d21d61931971551551160d70980580000799) e e) (n (l 0x165544944564114173d33d03d839139a35334e35931331231b2d72d22d52942982552562171d819915911a0da09b05b000081c) (l 0x165544d34544173d03d539239735235135830f30e3192d22d02da2962912992582532141d51961571180d909a05a00007db) e e) (n (l 0x71934944584143d23d03d639539039735535135a3133113192d72d62d92982922532141d51961571180d909a05a000479b) (l 0x154d44d43d03d839238f39a3513503593123113172d52d02d729629129b25625225a21321b1d41d81951991561571180d909a05b00008dc) e e)) (n (n (l 0x134143d03d639138f3953523503583123113192d32d12da2942922972562532572152142191d81d51961571180d909a05a000085b) (l 0x144534524584134193da39038f39735434f3573153123182d62d22db2962932952542592152161d719815911a0da09b05b000085c) e e) (n (l 0x185144554163d23d13d539339139735335235b31231031a2d72d02d929629329925425a2182151d61971581190da09b05b000085c) (l 0x114123d03d639339039535434f35831431131a2d32d22d929529129925625225821721321b1d71d41d619519a1571581190da09b05b000091c) e e) (n (l 0x154d44d64964544114183d73d03d939539139b35735235a3183123132d42952562171d819915911a0da09b05b000079c) (l 0x154954574134114183d33d23da39139635435335931630e31b2d72d22d82942992542552161d719815911a0da09b05b000081c) e e) (n (l 0x165575124114143d03d539339139635830d3192d828f28b29725224b25a21120c2191d31cd1da1931921951541561170d809905a00008db) (l 0x175164d54d44954524564124183d03d939a34f34e35b31130e3142d32d82972952562171d819915911a0da09b05b00007dc) e e))) (n (n (n (l 0x124503d439138f39535334f3563103172d22d02d729429329925124c25a2132122181d51d41d619519815615a1191170d809905a00008db) (l 0x155164d34974584124193d23da39138f39b3513503573153182d62cc2d42932992542552161d719815911a0da09b05b000081c) (l 0x175164d54984584193d638f39735235035a31230e31b2d02cf2d529429129925325125521321a1d41d61971581190da09b05b000089c) e) (n (l 0x124534153d439134f35330e30d3162ce2d429028f29525224b2502081d11921531140d50960560000697) (l 0x164d54944934544153d838f39935034f35731130e3172d62d02d129824a2522131d41951561170d8099059000075a) e e) (n (l 0x165154134114163d13d739238f39935135b3133123172d42cd2d829529229a25825325a2142191d51d61971581190da09b05b000089c) (l 0x124524143d538f39634e35730f3132d02cc2d329128d2942502552112121d31941551160d609705700006d8) e e) (n (l 0x51134944143d539734f34e35231130e3162d12cf2d52932902982562502572112121d31941551160d70980580004759) (l 0x174d44124114163d839138f39934f35731430d3182d52d22da29329229b2552512562152191d31da19419b1561571180d909a05b00008dc) e e)) (n (n (l 0x165544524114153d03d839735434e3583133113172d32d22d929228e29a25324f25b2162142191d51da1961971581190da09b05b00008dc) (l 0x144d54153d13d939239139a35235035631330f3172d62d02d82942912982572522592132141d51961571180d909a05a000081b) e e) (n (l 0x154d44d64574163d03d439239139934f35831231031a2d22cd2d72952912992582532141d51961571180d909a05a00007db) (l 0x175154d34944584193d03da39138f3963523513563153103172d22d32942552161d71981581190d909a05a000075b) e e) (n (l 0x134524544143d539239634f34e3573123103182d12cf2d92952902962532572132141d51961571180d8099059000079a) (l 0x154d44d64153d23d13db3913903963543523583173113192d72d02da29829229a2532592142151d61971581190da09b05b000085c) e e) (n (l 0x155164d74994114133d13d839735134e35a30e3182d22cf2d929428c29625525025a2122131d41951561170d809905a000081b) (l 0x155144d74934964534584114193d03da39239635534e35b31730f3142d828b2952562171d819915911a0da09b05b00007dc) e e)) (n (n (l 0x184d44954574124114193d539438f39735634f35a31331131b2d62d22d42932962552572181d819915911a0da09b05b000081c) (l 0x164d24534114153d13d638f39735235930d31a2ce2cc2d72942902982542522552132191d41d81951961571180d909a05a000085b) e e) (n (l 0x124534143d538f39634f35731030d3132d12ce2d42922902912522131d41951551160d60970570000698) (l 0x144d53d53903933523503563113103172d22d12d929128f29825424e25821621221a1d71cf1d51931961541591171180d909a05a00008db) e e) (n (l 0x174d44d54554143d23d13d639239835035931230d31a2d02ce2db2972912952532562142181d61da1991971581190da09b05b000089c) (l 0x165574124173d33d13da39139b3523513593133123152d42d02d829429329825624e25921421b1da1d51961571180d909a05b000089c) e e) (n (l 0x90c40d54123d13d339634e3533103142d12cc2d429228d29524e24f2101d11921531140d50960560008657) (l 0x155164d44564173d23d03d839039935134e35a3123113152d32d22d72932942552161d71981581190d909a05a000079b) e e)) (n (n (l 0x144d34554124114163d13d639a35234e35931431231b2d32ce2d729529429825724f25821521a1d91d61971581190da09b05b000089c) (l 0x165154d34974574143d539039934f34e35a31130f3182d22d02d82962912992522532141d51961571180d909a05a00007db) e e) (n (l 0x185154544153d33d03d639339239735235035931231131a2d62d12db2972932942552092191d61da1981971581190da09b05b000089c) (l 0x144934953d839139039a35134f3553143103172d32d02d729629129925624f2552132181d21d91941961571180d909a05a000085b) e e) (n (l 0x114143d339238f39535134f3563123103172d32d02d12922532141d41951551160d60970570000658) (l 0x155164d74984584133d738f39935034e35a31130f3142d22d02d62952912992522532141d51961571180d909a05a00007db) e e) (n (l 0x134524143d539435034e3583103162d12cc2d529228f29725324f25721620e2121d11d31941551160d70980580000799) (l 0x165555144d64974584114193d23d03da39339139b3533523543172cc2d52962572181d819915911a0da09b05b000079c) e e)))))

private def g6c7_s0 : List Nat := [0x4911408100,0x50c224848428110,0x1909a6165535094913d034e2cc2885c51c610301b04007252212d32188b9032452881e6967189a24ac28eab0136080001a495614434408,0xb10c222248944181103323128831991894419a040c41308c422122216211022423032c4c232c04b32aae31e9187226a882659051238020a1b40801600c0010984621109,0x48461210a424a2452461210a1440708,0x894459a6586d714b5124d539130d3d02862072560040c204007005014020020214,0x1a6580d55944c948f44e35030a2d720718511b0810001743221a894449148922214088086148440410c,0x312cc423c94964451a490a249614181104b0a04008083010e225192443861c,0x34cb0b8eb2079c6a692262aa1459240c2b62061020003e8156261994475128c422dc894435a6575980d04ce3d254d5111c930b288141184080006c10c6995d660341338f49535444724c2ca2050061020401b003031c,0x3243108892445884448310,0x44430108f34db0cae3aaa229a469881eb1c51649008c20a0061004e08e34db0cae3aaa229a469881eb1c51649000c20a0861004e00e214516488a1c18a24450a085051c,0x14ca48acca234206bac88c41461a71e816926392aa808a100db4cb00158230206bac88c41461a71e816926392aa800a102db4cb0015803080848610d1035d64524ca3d020c38d2c754950614108069960023043101090c21a206bac8a49947a041871a58ea92a0c280102d32c004680848610d0030c90c4a2228604621620d761645348428f40830d38b1c95541821416c0699004c1604302310b086bb0b229a42147a041869c58e4aaa0c10a0360b4c80268604621610180430c0421ab8622c8a49947a041869c58ea92a0c2840b0c80007821821860210d5c31164524ca3d020c34e2c7549506142018641003c430c0421a0060420648625111,0x9088108450a14464259848a2d32113d034e3095d45461c00c169b001c3080800c908a9891023242dcd001891010450c9088a191258428a488686cb0baa22659292072261e69440eb283002840b40058418524434010,0x11108914410600411109422148884a110a0020310,0xc90c2231088b342b0bb2aa899692089c79a61252c40e304206d820006e10a1921844621115,0x442204884429108850610180221101490b108852485884404200,0x1108812485884408100,0x4c231088b34c322aeaa892272681e61a592b1440e08c2361060008608a2611884455a61915755449139340f30d2c958a20700611b083040434c231088a8028d32c0aaaea247229a07986964ac51020e33618408000fa611884455865a5455d44914ce40f31634b24a20404718008300fc1146196951575124533903cc58d2c92881001c60420c03f0050414,0x196175951cf48e35140a50c4cb24819a1440c2040011d2b0c4c33288eb2c2ca86b9e922a1c99a81639851240cd0a20408001da45544843586555835d23d150e4cd40b1cc28824118414200033043186555835d23d150e4cd40b1cc28824018414204033003031c,0x1108c442248846221120041108c44224cb4b0e22e994a1c81a91e896a9843048a0b630018401b8220cb4b0e22e994a1c81a91e896a9843048a03630218401b8020288126184866211d65a5976074d441239134f54a30b2090441460030803b047196965d81d351048e44d3d528c2c82401051810c200ec01c,0x2443090c4c2144886121898428708,0x2611884479308c4223c00e2611884479969b5876154d250f45035738c28b246048003085100530471969b5876154d250f45035738c28b24600804308510053007061c,0x2ec2ca2a39e99c520692918896310d88286134c82000ae958626199447576165151cf4ce29035244930b1880c4142699040013c31c5d85945473d338a40d49124c2c62021050da6410004f0870840c883040b0aec2ca2a9229a069e71461648c40e188284c82000961b010819106081615d859455245340d3ce28c2c91881c21050d9040012c840c883040b084c094462651959751549119034f38a4cc2c92070441400c200bc11859751549119034f38a4cc2c92070041410c200bc018,0x4242490870a1b0baa99882489471e6925ac390a0c088100db4c803e086212124843450d85d54cc41244a38f3492d61c85060040816da6401f4242490868018958592184445580c55574cc41129238f34724b58850608465b68100053124309086b018aaae99882252471e68e496b10a0c102232d0001f821824861210d6031555d331044a48e3cd1c92d621418200465a0403f124309086801810a2561648611115,0x186575565124d13d038a34c2c91c818414309b681000574a83220c282cac32baab2892689e81c51a61648e406308284d020008e1b225419106141656195d559449344f40e28d30b247202184143681000474a83220c282ca132292180461251d5d85545874913d039328d30b2480441850030805f047176155161d244f40e4ca34c2c92001061410c2017c01c,0x49958518846011124a8b022850420489611115,0x5223288c4a22c9446445894458314,0xd30cae3aab268a481c79a62859251028cd88106080035a0611d61a6575561d349140e50f34c2ca2480451840800c067047186995d55874d24503943cd30b289200146102043019c01c,0x1308c2221c98461110e08c3108850461884428008143040c,0x122887261562446840c,0x1228c32244858459b6192155da5853d349140e34c2ca2541821c10c4000770451b6192155da5853d349140e34c2ca2541821c00c4040770050220,0x1225844469088cc221ca5166110e1430518,0x8186621226d96976162144d245054f38d30b2890c714608404001fc3206d96976162144d245054f38d30b2890871460c404001fc220,0x285191461911e11865654750b4d24503ce34c2895c80461400c26da020c11c11865654750b4d24503ce34c2895c80061410c26da020c01c424328888a6218885a9865a5951145d34913cb40d38c2891c818115b0030807b05a1310c442d2c32d2ca88a2e9a489e5a069c61448e40c00ad8218403da6218885a40681841090ca222292448991185475882d349141438c3cd2895c315b182681000730c8191185475882d349141438c3cd2895c215b183681000730881428c3223ac3222a3aca169a489c81879a512b90282334006100de08e30c88a8eb285a692272061e6944ae40a00cd021840378038a516121944444510,0x5223288c4a22c9446445894458314,0x1083220c303040b5084191061818205a806808c30108ca261914429222c4c21cb04c283101947a089c9a45aa69262e0b2d0e0362880358218b04c283101947a089c9a45aa69262e032d0e0b62880358018c842261914424422c4c21cb04c103281947a072259aaa691262e08ed320362880458218b04c103281947a072259aaa691262e00ed320b6288045801822162619144247080c60230c04232c2cb90a2a81e89c5a66a451848c10ec862880800438430c2eb2842a82279c99691a61448c2b23881840800438a30c2eb2842a82279c99691a61448c23238a1840800438830a586651216175955084113d348b38d30a2451c610308100063148185d655421044f4d22ce34c2891071850c2040018c420,0x2e42caa892672079a61652248e288184c0c08004791158556115215d62155124ce40f30d2ca4491c51060c2040016c520,0x48866118446211162443308c4222c10a1261854601184964511d,0x1230c24a2c92461210a49230908508151e090a0c08e04850200704080c20814,0x9816205266d969825655751349140f38d30b287183205084040026c3246d969825655751349140f38d30b2871822050c4040026c224,0x14461111a0a230888d0830cb0d10bac9a481a6227aaa1471630248ed8028818404f8230cb0d10bac9a481a6227aaa1471630048ed8228818404f80304986051216985d95884d241154d3143ce28b2431c2185101000970c81a61765621349045534c50f38a2c90870c6144040025c220,0x2251a4461110e5223088870484a290422c0880945208458010083040c,0x5223288c24a3c4496011814489b6976086474544d23d058c54b38d289103146081000a70c81b6976086474544d23d058c54b38d2891021460c1000a7088041c,0x29614946651266da6585d625349155440c3cd38a2c52071840c204002ac5246da6585d625349155440c3cd38a2c42071850c204002ac424,0x424b108c0230288d12612946911814448318,0x12959046161226da6585c850f41349159528938d30b1c318510204002cc3206da6585c850f41349159528938d30b1c218510304002cc220,0x9446265226da6576155084d059148f38d28c2c91461c40c204002dc5206da6576155084d059148f38d28c2c91061c50c204002dc420,0x26952a61969b5ca59549139440c3cd2d32412000c21441c602ec12861969b5ca59549139440c3cd2d32402010c21441c602ec02861b6995ca59549139440f30d4cb2452040c20401c602bc52861b6995ca59549139440f30d4cb2442050c20401c602bc428,0x12cab0c244a586111825428220,0x44c330889062149462511a6995c45535181923d131640e34b2892070db142040030c3186995c45535181923d131640e34b28920709b143040030c2181841130cc222289964451e44a2349116161985438318488b0b0cc2a1410c0c388156261984444910,0x42a2448116185898438320408b0c2c4c21411020454116185958458520408a822c30b2b0890840984621184446595d81954d25164503ce34c2ca2090c7682144040031c3184c23108c22232caec0caa6928b2281e71a6165104843b418a2020018e9846211844464218,0x9846211124043120d08a3c1882611884445308c422248186251a24464710,0x10108c824496161852214181204b0b0c2910a04010258586148850e0c812c2c30a442850440a585651256585da5952514905133cc38d2ca0481c6005103080cf049196176965494524144cf30e34b2802071811440c2033c0246985d95952514905133cc38d2ca0c81c6085101000cf0c91a6176565494524144cf30e34b282207183144040033c224,0x2611884469032c24b090d0824428c2611884468818,0x20a24309132c14bb4b1092272aa1a81e99858248e00cd8a206101ae09032c14bb4b1092272aa1a81e99858048e08cd8a206101ae01034c14bb2b1092272aa1a81e99858648e10cd8a202001ae19034c14bb2b1092272aa1a81e99858448e18cd8a202001ae11026958a552952969961758a55445239340f34c2c82451c6103081000d314a1a6585d629551148e4d03cd30b2091071850c2040034c428,0x808626526530a8c2c10a0c092298546160850200914c2a30b042870648a615185821428224]
private theorem g6c7_ok0 : verifyRange 28 312 g6c7_gt 0 g6c7_s0 = true := by decide +kernel
private def g6c7_s1 : List Nat := [0x215165449511a10959719449140b34f4ce30a5480456c00c2607699037c11842a2ca892a232212b2e32892281669e99c614a9000ad82184c0ed3206fa151654495119006042575944914cb40f38d30a5460c8142040607699036c3181095d65124532d03ce34c2951822050c10181da640db0861130c242224aeb089a892259e81c61a52a40a332184080c0e0658a208986121115c95995124531102cf38d3152862056da0c260704002fd308a423108c222ca4846211844595022c4c3090888c208996125251175894d44912cf40e30d2952051870c2040658032d130c24222bacc12a248a622059e71a62a50c40a3b4c86102001464886221848585110c242c23082261848444524,0x2145524d044a38d2cc24f0075c41410c2586038d1308a4202402a2e9208a601449c69662a78838acb0184db4b0c05fa26114841485170524114c028938d2cc54f10715a6580c2586028c50444c229082a5118446211144575088c422288aea4858984521011001292c52a4232aa0a9a281c798914696490388b06102030b811e98861918144650c8c0a2329946195815454520,0x4ac30288d2195588418118,0x2211988459132c88a3cd0abaac323a891c8a681e59261ab14402106308d800758238d0abaac323a891c8a681e59261ab14400106308d82075803810a22119884553108d223498846911a0061042c4233108a862889864910a104324888a21c0042211988454714,0xac2eb2aa1c91a89e8166144a6390308184080d32077a26199469118444550c8d302440c902dc8994a611912c2490a923108870a61624549105086110892421a21864910628c2a289222142022261924404490c4221a30602288986651a44611115,0x88449211644224908b0028884618524845831444230c292422c10a2261994691184447591d85d55933d239140d30b50a2480c518409a04003bc31c44c3328d2230888eb23b0baab267a472281a616a1449010a3081b4080077a261994691184447421c,0x861994615198861111244cb0b2a2ca342585161624661102086011012c30b0a2c3308c422029946151988611111,0x44c32b0c2c33308122619586161998418200,0x44c3328caa3310c2223486461618444590c8c2230b08b062818c22619946551988611119,0x1921218629116490ac9090c31488b0428a485251884612111288b13094423486444912184382184322430868861864439490c922023060020a485251884612111,0x24c22c4884591884448114,0x1240a1032c0c302d44886921848468910d2430908d0030a4861211a6586955865d24d044b3d434a38c2090c704415b080042c1186586955865d24d044b3d434a38c2090c700415b081042c0180c603684902840cb030c0b4a265a446111215d86555162124503d32ce34c289047106140083041c1205d86555162124503d32ce34c289007106141083041c020,0x86461211643230908b00288486191861458214,0x2921494621184846996866175544d139240f28d58c2c92011c511b003081130461490a4a3108c24232cb4330baaa2689c9207946ac61649000e288d82184089a9214946211848464018,0x248142065818605b9240a1032c0c302dc236291189961112561969655725349141430f38d2ca046207003085101170491865a5955c94d245050c3ce34b2801881c10c2144045c024,0x1430b2432888f222146454911244428c8a922240080438948612121,0x9586111224a230888504405186511844428420,0x2cc3490c2430088f1661a48612180447801c508b0a2c24224598692184862251e144041c,0xa4861211a65a6171955134913103d638d2ca2412076c51000c2049c11852430908cb2d30b8caa89a489881eb1c6965120103b62880861024ea486121190061490c24234cb4c2aa0ab8c9a48ac71881e6965120b640e2001840918230cb4c2aa0ab8c9a48ac71881e69651203640e2021840918030a11644598845596985541565d34913903cd30b2862412071000c2047c11465a6155055974d244e40f34c2ca1890081c40430811f0050518,0x2cc2930d243090c0223c5985261a48612180447821c,0xa6461912a65a6d85d629449354d4503cc38b2412071800c214404bc12865a6d85d629449354d4503cc38b2402071810c214404bc028,0x52430909129218484880206da6585955d44d24503ce34c2c81ca2461440c204004cc7206da6585955d44d24503ce34c2c818a2471440c204004cc620,0xc1232e9acaa089e71a6285a450a20e184db4c9008009ba561a5461519944951196091974d655044f38d3142d22831441c26992010012b0c612b0d2a30a8cca24a88cb048cba6b2a82279c698a1691410a20e1b4c90080095a561a5461519944951190861232a02b02ac02a4ac0cb92b26aa089e69c6285a450a388406134c820023695869519944951196065c959355044f34e3142d22850c7108099040043c3184ac34a8cca24a88cb032e4ac9aa82279a718a16914284388406c820021e95869519944951190860524,0x2164d551244d28e30f2c94066050c21010171c13b48c322894230888ca465a4562952114c3488c222410d0a21c29869118444821a1443800c48c2928ca2312884ae12c426a2479a89449c616aa030228620e034cb0081821091852519446251095c25884d448f35128938c2d54060050c41c16996010348c2928ca231288480108546441860574530d222410d0a21c12c1ae42499479c6988925a8aa030808a3b0d80d3207f8218298691120868510d0960d72124ca3ce34c4492d45501840051d86c169903fc530d222410d0a21a00624614946251090965c85124cf34c44a24e2d54061011431d801903ec10848c2928c4a21212cb90a2499e69889449c5aa80c2002863b00b207da461494625109002045c42a3220c302ba9186111190d621309228e34f44954c2d419015710704065803dc530d0a3488c2221a1ac42612451c69e892a985a832008ab88380c01e60860a61a14691184443435884c248a38d3d125530b50640015710705803cc530d0a3488c2221a00624619446185090860620,0x8c8c0a3340c2a2dc9846111884464430c4223c4656055894414118,0x91861114444a111250c2b0894c2430851191594485199062416a042001048c3088a22250888a4659656195845689121,0xd10c0a2b08a2232b08b244568860515845111958458314,0x1090ca22248496421910499328a8a2b08884234994545158444211a00608240843328ac232ca8d0c481882121944445148cd223ca11621181142821c61969355610745240c5cf28b39434125b146200083052c11c61969355610745240c5cf28b39434025b146201083052c01c42422282050819645b89108443030910ed884961419104952c0ab030c0b7265158465951918903101c4134888223ca61669110447811c530b34888223c00e15859116121944444610,0x1088cc231088921858446611884448510,0x91864512248c24430ebacaa642871a81e616922512202286100cb0db40a98240210246191448861d75954c850e3503cc2d244a2440050c205961b681531080020230b230c8a32229104408545151844511125446471974155944ce34f30b24a4910451020c801a658053c11842a28a8c22288892a23238cba0aaca2671a798592524880288106402d32c029e854515184451112544640184b42b28c0a23a918445188449512248c2228c4224a8910040118665149461110913030c09283220b5098186049419105a908290c30928b0cd02b42461114621191148480808c3328a4a308884ae9aa2203a4b1c61479a592a2210233043218a0028e0842e9aa2203a4b1c61479a592a2210033043218a0828e004229184466911110712d0aca30288ea2918446691884449328c22313088c214994611189844610a00208104523088cd2310888a2118506441984585408d083220b5262188860419805b81685023420c882d2984621181066016e5023420c882d20342291844669111488b08892221c8a56185a11492106043114ac30b4229242040060461994525184442425d34985441d038c28f24d2d645420305918501a050c10808c3328a4a30888484ba6930a883a071851e49a5ac8a840603230a0b40a184619945251844424008204046044230a0c883308b0a485968565181447431c,0xb269208aaa1079a61c5944ae18430e2880800aba1654596125598606121,0x1132cc223c99141811c,0x10cac42288891244549864619484692b28c4a09094230888f0a300902521994625109,0x930ccc3010891651254626185845841c,0x295184451118544790c8ca230888924418605b9220c302dc845486184843836c15b021010714a8c222888c2a23a8646511844448a3088c30908704209116951844511185447421c,0x14aac122848c2aa4c8546511844438324,0x4ac2890cc224b0850ec26b2aa10b9a62079c5a48944840b628818c034c82de0840ec26b2aa10b9a62079c5a489448403628818c0b4c82de00425655986151211d85935545c83503cc38b49128904214418301a6416b048076164d551720d40f30e2d244a2400851060c169905ac0204343308c0223a458629149861111222c3148a4c308889002098861414506221654242890c203310b52621a0062616e21a1090a243080cc42d22b22621850514188859421c4343308c0223a458629184444995d85944c444e35254f4092cc1ca2011850c009b68167044195d85944c444e35254f4092cc1ca2001850c109b681670041088c2828a0c082cabb0caca26aa239a71e81662449421008c286d00102c60b22111850514181059576195944d544734e3d02cc4892842001850da042058d088c2828a0c082ca03221a198460111d4322488c8c234864491191846801853032c0b483220b2aa518486051161586535d61d154f35038930b5122842020c119a01b057c11454a3090c0a22a2b0ca6bac3a2a9e6a0712616a245084041803340b60afaa51848605115005036453032c0b483220b291618a4622511087041c,0x25518145111854468930a422488c0422495152612446021120c403184aa3028a2230a88ca1a1854624521,0x45866918a451111a4c432c0c442dc08c11619a46291444465308cb03108b711619a46291444464018,0x1028caa30a891192159465618584921160881028caa30a890a561858459490c42302285292111452118484486080850b10d2430a2c2422420a20519546151215242928a4230908929214946121122440308c2c22a88462911a094302890222088f0030a4861458484444140880520,0x4ac30b093292185165211e44431308b22218984580141070724]
private theorem g6c7_ok1 : verifyRange 28 312 g6c7_gt 56 g6c7_s1 = true := by decide +kernel
private def g6c7_s2 : List Nat := [0x11812206081662302440c102cc03211812206081665c76165546523d140b38c3532892011851006da0c2060c1645c76165546523d140b38c3532892001851016da0c2060c06421910b0b3230c8c2223abb03a892ca927a25a071899a502c8a210334006102fe08e21616646191844475760751259524f44b40e31334a0191442066810c205fd0b0b3230c8c2223a00e211186059418205b9088c302ca0c102dc03626218946021156175121d624538f4502d334c54a0d911a2060810017b0c5185d448758914e3d140b4cd31528264468818304005ec21442c30c8c2223abb0928b123aa79c9a281661a50a0b220c4001840bb8238bb0928b123aa79c9a281661a50a03220c4021840bb803828e22658496021256175134965494113ce34c28b0c51081c6081001730c9185d44d259525044f38d30a2c214420718304005cc224,0x5243110c24224a486221848448210,0xa4869514846121814479968761755441348f44e3562cc2891481846c10030818b1471490d2a2908c2430288eb2d0ec2eaa882691e89c6ac59851221030ad8200610316a486951484612181447441c,0x85460118844888c2d08b0b0c12a1c1901185a116161825428220,0x1488c5230889121512846161844468220,0x285590561918244a90c8c24302893214585860950a0890328,0x14a8c823290c2a244db2c2ed2ca2a8a09a479c59a61019448e10c2880800cd8640db2c2ed2ca2a8a09a479c59a61011448e18c2880800cd84408546411948489b5d96985884d141548e3d42cd30a0c91c5084181001970c81b5d96985884d141548e3d42cd30a0891c50c4181001970880a20,0x984612188446996985865155ce4d24113cd30b2852096c71010030819f1461308c2431088cb2d30b0ca2ab9c9a482279a616508412d8e2820061033e98461218844644180c23208c8430289330cb4b2a312ba689ca2481e5986940b640e00610a2032609230cb4b2a312ba689ca2481e59869403640e08610a2032601226118116121884464918,0x44a30a8c822345486051944438018,0x94962911a6d86576951944d24503c838d28b309587042143100069c1186d86576951944d24503c838d28b309587002143101069c018,0x42a3088c022449146051818499b6965d82592124d154c40d3ce2ca5040c5187081001ab0c91b6965d82592124d154c40d3ce2ca5040851870c1001ab0890420,0x241189160512a69961b5d629549351140f30e2cd2412070061440c206bc12869961b5d629549351140f30e2cd2402070461440c206bc028,0x864602585460512a69961b5972954d449140c38d3cb0482401c61440c206cc12869961b5972954d449140c38d3cb0082411c61440c206cc028,0x90564258154b9322c0ab122c2422c2962645815624584844842c,0x132888c30888d265111861111a686155882574d43ca2d031148d38604701961b683085101bb046155882574d43ca2d031148d38600705961b683085101bb006162095d54d43ca2d038c45234614710101961b683081b7146162095d54d43ca2d038c45234610714101961b683081b71061348c22242a92b2e4289967a052461a89c08e334006132c0a20346090269184448552565c85132cf40a48c3513801c66810c2658144068d348c22242010221114461819105b91088a230c0c882dc136269184448562555d41c82d048f29330d39105a1801446580c2063c12058955750720b4123ca4cc34e4406860451196030818f0081328c30b22292430888e8e408a4669184449575895525132d03ce34c2911471881180c2040061c5244523348c2224abac4aa92899681e71a61488838c40ac061020030e8a46691844494424,0x2a22892281e7166a649851038c28612eb020037e8586521944445511449140f38b35324c283207185096040056c31042c3290ca2222a88a248a079c59a99261411038c286b02002b68586521944444210,0x109a089e90e61671449aa0428620202a3038611952959a548533d00c748830a2512cd38658251510504004fd090b0a30c88ca19128461950d0c8133292223a42689e80e91859c512684228286080a8c07385254a56695211930cf40748d28944c2ce2021141550405d6024d090a922428c32232524485186446442ac3230ca868640224561189842441c,0x2c4b2a88d22510604611288308611885a110a0c10518,0x16215846511122c42b08ca222485162510a0c402106d859a6571d255351140c34f24e2882c41820450c0072c71069959b61719351255044d30e20f2c92841c3005081072c610,0x1132c522348584911894438018,0x959505586464911e4c43428c0a234924621102086051c,0x42c3510c322148586a21911428308,0x4b03240c1230c0b5210544843986555946970d24d140c3cb38d2882411db184140081db043186555946970d24d140c3cb38d2882401db184141081db00303684b03240c1230c0b4a0218484852b0a242c2890a234c84b2a3aea268a481e69261c594c103021b6288d000eb8230c84b2a3aea268a481e69261c594c103001b6288d020eb803085864451d3122248c22224c8812aba83a65a48a079a49061cb14c0c0862b4d800e98220624449184444591025575074cb49140f34920c3962981800c569b041d33122248c222220080c3888460950908810b0c2232488930232ba82a45a672282a41e69852c4823b43060361039e088216184464911160465750548b4ce4505483cd30a5890076860c16c2073d0b0c2232488880208186111825454520,0x269189052419905b92a8c0a308a90a1519205b9222c2a3240b70ad89846645094acb3488f22856214a4585141811c450ac42948b0a28100386486485151420220,0x9a866111e492a2ca584894a8c2a28a8810240a5061414504180200c5051c,0x4c22908c222049656611844408500,0x4a230a8932961958462161452111e52c32b08c42c28a4223c00e2961958521192547881c08914b0cac23c911429b6166576824d049154e1c93cd50c2ca048143184001eb0421b6166576824d049154e1c93cd50c2ca008143184041eb002021c2c2b2a2c88b42283023858565459116845020070724,0x252144861611665a6055955174d235140f38c28b24120719b1000c207bc1144a42890c2c22acb4c0ab2aa2e9a46a281e71851648040e3362021840f7a5214486161150051290a2430b08b32d2cab048aa266a489e81c62e594402d8838c006103ce08a32d2cab048aa266a489e81c62e594400d8838c086103ce00a252185849596965582545d349134f40e30b2852011071800c2078c12465a5956095174d244d3d038c2ca1480041c6043081e30090814,0x30caeb12aa88a059e72669852440e3342880801840f9a6559446291256175995542514132cf38d3122812071801440c2077c1246175995542514132cf38d3122802071811440c2077c024,0x98461111a14429088924850e0c40218,0x40a308ac2a24ca59656544948986d95da58825341148f54e34c2d42820471850c0101fb048186d95da58825341148f54e34c2d42820071850c1101fb0080224,0x111185461111e6da6585d45954d240f35138c2ca1c62481440c204007fc61c,0x22430b0c24224d32b88b2ac289a48a061e71a5944862903b630408010186204486161848445a65711655851349140c3ce34b2890852076c60c10020322430b0c2422210811218586121166995c55945584d240c3913cd2ca1082431db18204007fc31422430b0c2422ad32b8ab28ab09a481872279a5942104843b63060800ff91218586121150850810,0x1290a2430b0c24234948512185861211a0861290a2430b0c2423c948512185861211e0870a18,0xd2ec32b14aa489881ea1a726592d9018428838c080105a5119956291296976585952924543103ce3532c52481030871810020714a1a5d961654a49150c40f38d4cb1092050c21c6040081c428,0x24918604841621165d855251030f38d4492ca4c81c318509a0016d903fc36030c3128a4a3488c2222286168859214921064b030c0d103240b334089606181a206481250594110512324890830c0b0986149469118444452a8ca223abacaa822481e71889299a59439030ac06102001e6861691184444441c,0x2ec2caa89a482279859c69441238c288184d32080095a881410684181058575956135124113cb30e34a2091871056430810010f1981440a083420c082c29496191215955d34942103d130b38d2890471061400c2084c1205955d34942103d130b38d2890071061410c2084c020,0x1251a446251844468928d223128c2223410c289192461816524a3128c22234860688192065816e0c60928c4a30888ca181a2064819605b8928c4a30888c84302b228919246181654aa328890b0baca8c9a281e6a452871859048ec8a206102001eea446185844464620,0x4446211844479330a8a331087285551466210e203021c,0x5288423208c4c30a88925559046261854448424,0x30a2908c023130c2a234451585189861511a2061308c2c31088eb4caca2ea8ec2692062269e71650829243630610200446898612188444451c,0x44a3108c2223c4616145904626181446861c,0x4a4b0a8c2224c9116651894438324,0x884591188846995581935895d244d38b40f50a30321a1076c21410022f0c61108b2231108c882189862110e4c8a410c4c3108870e1896162118884644184a43132c44a4a8984821884438a488923108c44232124621188846422444c2c48c923108872211888464624,0x1110922234648496588964452610611109222329616221244468c2092cb112c8824a28c1891258649188444891842232888eaec2ca8ea248a062679c59a5120903322880061046608e211194447576165475124503133ce2cd2890081991440430823342232888e80386104861910499718761259525140f34c3932942c11442006da6430822b0491718761259525140f34c3932942c01442016da6430822b009128888423ab8cb3092a3a282679a61472858a092400234c861044e08e2e32cc24a8e8a099e69851ca16280490088d32184113803848849118884650c8b423110882244bb040c4ac9aa6a281e61c52891628e202d32d8018410f82408645a118884411215d82062564d535140f30e29448b1471006996c10c2087d0c8b4231108822420101841911644125106091092231108ca19110462212844890c8882311094224401018914846491884444908c92310888a22119246051c,0xb30a4c2310c242890ca42145984621848512142065210e2420b30a4c2310c242890ca421a59852611886121448652109,0x814611144465111a40a3088a2232888d2021408479112924a510850238889492528842801c0c60218,0x85865612669b6575985494d149038f2cd50c2812051c61000c208fc12469b6575985494d149038f2cd50c2802051c61010c208fc024]
private theorem g6c7_ok2 : verifyRange 28 312 g6c7_gt 97 g6c7_s2 = true := by decide +kernel
private def g6c7_s3 : List Nat := [0x2123448c123120b51091a2460912665769855650949344e40d3cc28b0c818709b144040090c32465769855650949344e40d3cc28b0881870db144040090c22421a0848d123048c482d28646591295d865655429245339034f30b2412071800c214408ec1285d865655429245339034f30b2402071810c214408ec028,0x211586464912a22c304ac8aa2c29422654646091994645125,0x8c0c103320d083220b716218086211256585d669551349140d3ce30b2412880071851030824b0491961759a5544d245034f38c2c900a2011c61440c2092c0244103420c882dc9256021884494a24,0x109092223484849111a60604c2c2424888d0a30261612124446841842224888e92aacb8ea2481e62659c89a50240cd00184288cb0127823884449111d2555971d44903cc4cb39134a00819a0430851196024f42224888e8038bac4aaa249a079c89859a50e290308cb01840801238a38bac4aaa249a079c89859a50e21030acb01840801238838a585921944666198449575895544d240f39134c2ca1481c61180c204008dc52452c2c90ca23330cc224abac4aaa2692079c89a61650840e30ac061020046ea5859219446661984494424,0x5475133d244e34a2cc4091852040c25d6040094c830c0c23aab23283a679c91a59852280a49022c184c2edb408009b9081990484181059551946531cf39234c2ca45014921611a0c2617040046c86421033209083020b2884599845465154cf1c538d48b30a4502415881000c2617086c1141945533c714e3522cc2914090162040430985c21b0051330b2a24b0cca232a8ca0e99e91c69489662048a19022c12e08010b863099859512586651195465074cf48e34a44b3102450881160d7040085d330b2a24b0cca23210c0a3841860611d5455164cf44738d2cc2924091881185c309a6410020f0823330c4c22aa2ca8a99e88e71a598914812302408c80c2e1840fb8228104666189845545951533d11ce34b3122902460081190585c3081f70823330c4c22a00a24415106211844564a20c423088ac906181847555133d11c538d48b30a4095865c8103081000932103320c082b2885666115147061c,0x1028ac23330c2a24288f2051998615121447891c44c3308cc4310884b2aaeb26304c24896a2079c6985104b4d8e2062820045e1886921948464428ac22208ccc30a88f22618105b891c10a2b088823330c2a23a28c0c108986611988621109,0x226198848210a44c331090421c911626198848210e183040844c33109042128586185118661122210b0428ca22c2902645898662120842480844c2410c8821c991626120864410e2031222c4c3310904212a5846251a60749558609745050d38b30f4ca0c41496c8699040088c51844c2410c8821a2040c10884611198847585d61d551245030f3932cd2890c81856440810025b0c71108c2233108eb0bac3aaa248a061e72659a51211030ac88182004b6884611198847421c,0xa58692185861111652c3490c2c30888b2a5188962611a1050614,0x26118986621884468310d2430909132d2cc2832e4268aa72091e69660a536488382006104c629032d2cc2832e4268aa72091e69660853648a382006104c621010309846261988621119,0x1128cc230889121458946611844488720,0x66165c95133514123ce2cc29520764308510101b6820b4c23088cc431088cb0b0cba84a66a282479c598a94190c8e1342880800f9863098461119886211196161975094cd45048f38b3152822191c3685101001f34c23088cc431088c84309186111849602125,0x22c3328a4a32888d11619945251944468018,0x251185461111a4a230a8c2223498561110a0860518,0x256185860612269b6175995084d245034f38c2d52812441c61400c209dc12069b6175995084d245034f38c2d52802441c61410c209dc020,0x448331293218581861211a189191585d55094cd49140f38b3162880c718409b6810027b0c9191585d55094cd49140f38b3162880871840db6810027b0891090cc431088aa24192149995d85051894cd48e45054f2cc2962036da1c2101002730c9195d85051894cd48e45054f2cc2962026da1c3101002730890822c0c2310c2423230a21219886211152423308c4230c0b521458486621884454714,0x1128c223090872845894611184843820c,0xc90c4a30a88f20614644911848459030a322488c2422c00a08386486251854475020a083288c222dc64862518544751329334ca8b884ac3a46aa82251c79663098c1b62901020050619234ca8b884ac3a46aa82251c79663098c136290182005061122945845626111107061c,0x21558154a8830c4a2528ca223c418625129465111e0870528,0x216194446976195542895923914133cd30b1816da2070030851028b046176195542895923914133cd30b1806da2070430851028b00610a2c2c32888d098584562610604604c2c22b13081003040c209199964512542c3248ca223494861218205b881842c3248ca22323922ec32aa8b144a48a099e71a6160b43103801842881438248bb0caaa2c51292282679c698580d0c40e08610a2050e01224654246091296585975542924d140f34e30b1492071060c204009fc5286585975542924d140f34e30b1092071460c204009fc428,0x246199461511e24cb0888d2095861606116146011c42c3248c222049216245a5861510e0c0061c,0x206180861911e6da6175995074d24553103ce3492ca0480c61440800a4c11c6da6175995074d24553103ce3492ca0080c61440810a4c01c,0x81861612669b6565d854949345034e3cb3142812051871000c20a5c12469b6565d854949345034e3cb3142802051871010c20a5c024,0x262184862111a40c3092c90a54d32330a2ca947268247a2698b9629039223618408014d8a50d32330a2ca947268247a2698b962103922b618408014d885040c26218486211192423308c4230c0b721459886121884464918,0xa0564614a447842892232308d0238214491191846801c,0x49961111e69b6575874d850f49140d38c2ca5492061411000c20a8c11c69b6575874d850f49140d38c2ca5492061401010c20a8c01c,0x98462111a6da6565546171934913903cd30a2c91c81440c20400a9c5186da6565546171934913903cd30a2c91c81050c20400a9c418,0x4c23288c222449846511844489b65a6152175104d244f38d30b58a1c6243085101002ab1c80620,0x98965258494a9290c2432488d252184864911a6da65718a5953d44d245038d3182482c71440c20400aac7182460828,0x26212486121126162176544cf45240b35538c0442890056da1c60c20acc1106162176544cf45240b35538c0042890456da1c60c20acc010430b3109243090893042cca8b8899e8a46a05aa71850229200e336d061055e0883042cca8b8899e8a46a05aa71850029208e336d061055e0081420918611184848585995c85133d149054d2ce3052896840401c60c20a7c52048c3088c24242c2ccae42899e8a482a6967182144b428200e3061053e91861118484844206195d651354f45240e34b3081ca2461440400c20a3c7206195d651354f45240e34b30818a2471440400c20a3c620,0xb0caa891289e5a069c626510c8e288184c2e08015ba265255865544912503cb34e3132852071030985c10026f1491619551244940f2cd38c4ca1081c50c261704009bc42424c3330c4c31088ca661898621119,0x4aa2888c2a302893224522132a422c42214090099521162110a0080224,0x11518146151266d961a5c95935504913d434e30b20a0c71821440400afc3246d961a5c95935504913d434e30b20a0871831440400afc224,0x22c3210c2230b08d116190861118584682186da6585944d75524503ce34c2c818a2471440c20400b0c818,0x10d0a2430908d30d3232eaa89a482271eb1859a5064903b610200a2058e18c21a144861211961a6465d551349044e3d630b34a0892076c30401440b1d0d0a2430908c8430858512114461211e61968755349651044e3d72cc34918a0486c00c21440b0c11c42c28908a230908eb0cb43aa9a4b2882271eb9661a48c50043608610a20586858512114461211d0070918,0x932cb23488c2223c4986921514651184443851c,0x102589152112669b6176565495124503cc38d4cb2880471831440020b3c12469b6176565495124503cc38d4cb2880071831440420b3c024,0x21a5a0964252a6da61951558a5d24d140f38c34b1891472031020400b4c6286da6195545ca5924d140f38c34b1491881c31020400b4c528,0x1432c04b0b29322454946211844458524,0x28618086261126996d759551361244e3d034c28b1012481c61400c20b6c1106996d759551361244e3d034c28b1002481c61410c20b6c010,0x102586860112a69b6585d654a51244f40e3532cc2412071851000c20b7c12869b6585d654a51244f40e3532cc2402071851010c20b7c028,0x1030a2430c8c2423441160614486191848468518,0x434a892c24a5c4156245854499b65a59561724b4d24503ce34c50a0c61481c2101002e70c91b65a59561724b4d24503ce34c50a0861481c3101002e7089092c,0x42c2890c24234cb4daeb2aa26c2292079869c3025944903801842881758230cb4daeb2aa26c2292079869c30059449038218428817580308585121848469969b5d65531944184523cc34e2812c9207003085102e30461969b5d65531944184523cc34e2802c9207043085102e30060a18,0x2ec12a2692ab1481c79a8985b420a40e336c82006105de5a452919a462912542c32908a42348816161148469a186174d210a54950f40e34b4563060d915b6881c20400b5c3186174d210a54950f40e34b45630609915b6881c30400b5c218408a822cc23310ca4222212206141866259494a585c94d455648a40e3cd44b3081051c66990c20400b2cb48a522a48cd231489290505a452919a4629125,0xc32d2aa26bac5a292079871ad8e314490080184288177a12544966219484b5961a5155d64cb45240f30d38a1c62480401440c20b2ca2c,0x42c28308a23090a2424c85850611446121448498624,0x10b0b042410912161608482122088051165d44914cd40f38b31520728918100309961b682fb1c8051165d44914cd40f38b3152062891c100309961b682fb1880b30a4c3330c4c22a22eb0aa269226a079c616a8e51240cd06102032c05ee38a1661498666189845445d61544d244d40f38c2d518a2481da0c20406580bdcb30a4c3330c4c22a30a1661498666189844575941134915503cd38c2c714a2486060c20400bcc7102cc2930ccc313088aeb28226922aa079a71858c294490c0e18408017996614986661898444610]
private theorem g6c7_ok3 : verifyRange 28 312 g6c7_gt 145 g6c7_s3 = true := by decide +kernel
private def g6c7_s4 : List Nat := [0x4c715244f34c28b40e2481840c25d65540400bfd30892222a98e90a89a79851672048c408b0612aa020057630a261124445474d214f35130a2c940e1081960c20405540aed422cc224888a882899866511d4d244f34714c2902ce2555081840c2040070d3088aa691e6a228e614816712a08a90306102001ce928618151105051c4cc33288ea26188849210244c3110924204c0022458986221248408600230b130c442490810a92aa1e9806a261c5922143a043208cc36d0612eb04d6c800a92aa1e9806a261c5922143a043008ccb6d0612eb04d6c001000444618125055455124d534f44b30e1c92844011886800c26585d6099c15422230c09282aa2a8926a9a7a259870e49422000c434086132c2eb04ce44461812505540544903420c222240a88a9a891a39e89859449c22018ca90130080bac12f86a092068418444481511535123473d130b2893844021952036010175825f4903420c222240a884a0118491198445554d258434f14e2d130a2501c62146170c2040699083c888c302a40aaa4b2a98869e29c5a261252038c090a00cb0b86103ee0aa111186054815549655310d3c538b44c24a4071802140596170c207dc888c302a40aa80a826048418486181591083090c302b230a0461244661115488b330cca23a461566186144441c,0xc30c2a2508a2221c119665149448111944c2810cd2248888a515458621115,0x10c8c8a32c0c302dc84462111942c3028c0ca3c8656455961404018,0x86558546619a465111e10c2448c122b08910c389986611884521101,0x20958244792cac30b222cb0a0c08e2595861644596140801c,0x1110c2421c8a442820c,0x221548862111265a6d54d46121115d640d3cc38a2c32481461c0042000c310,0x2511166d96855d63924544d03d81c634c2892c85440420c00c6c1146d96855d63924544d03d81c634c2892c85440020c10c6c014,0x52a3028a4230b0851251a446511851448408,0x19218485111298428c90c24288894c2144856211284409222ac224308902aa60083a462e5a051c4a889e41ab04c0cc8a1b6d063ec880c00004081064865218445111053243090a22253085040aa3a6928c1652061c49079a8aeb0020c2b21b4d8646204192184851112984240043243290c2228888299214444a610a04250749355828b3cc3482503915970031466446da0c8c008324288894c2122844911021422488810a0064851112984251308d23148a422344854a11012c224308902326a883925a0b98714c04a2269e010b24c862b6d062ec88229148446460000204083243290c22288882992124861214444291308d23148a4222c20412159614911844405148c3032a08882dc911486158465110d0944800c74cc58a3cb3485514093970581591846da0c7c488a2221210a92818e4147ac61a5b00aa89c8004ae9b220cdb418ba2914844544086430500324288894c2120020608968659186461111d,0x4d23088c5223c9a461118a446801c4d23088c5223a84462911a42231488d261549866118844080181061348c2231488ea2251846411164a43088c28a1410a2615984621101007051c,0x261194461251e4223128870a11848429090852221484488422c08a0c0900845811408020102020c143061c,0x9a461118a4469348c2231488d00309a461118a446996125565065ce2c941130f3484ca08114310701b6832f046196125565065ce2c941130f3484ca08014310705b6832f00602184b232c0c303020b2b0caaa2cba499c79662089069250230e106288d0019582c8964658186060416561955459749338f2cc41120d24a0061c20c511a0432b4b232c0c303020b280c84a55291216145575934883ce30b35140a2411c60c214400327048185155d64d220f38c2cd4502890071830851010c9c020,0x1090cca312887245589443860c,0x928cc23288c2222c9846185844458014,0x4184861818478930ca42890aca24b08912619485121594496112004021c20c2430c0c23a948644525844855d85931d11103ce31528d50b4890486c60c009a6433b044055d85931d11103ce31528d50b4890086c60c109a6433b004083090c30308eaa6129843980c54c75d54503cc2ce35650929220409a1996c100337683153094c21ac062a63aeaa281e61671ab28494910204c8cd3608019baa6129843590c087041c20a3488a2233088aa981910544188464816a54c3090ca221a20956218446445223222488c0c23c850664566440adc52446851088a22400c34d8db222051a430a922c08ad4d0c0cc820e324021849118184754c2d423108c42a121060628414691144466111554c309094c21c4a85621844482591148820c10c2830c0c23aa986121298438948c8ca34c862a618484a610d0870430a0c30308eaa61298439232cd2234c862a612984344c294c21c4a856212096445210830430a0c30308ea44192048416a48832409082d40342a612984350c0ca23020b7129191946590c54c253086843820e10454145111984454614,0x48c31488d16158056191224492591448831848c31488ca4219944421894439230c5223299462510e4ca30888b22952254891854498114452a44a91230a8930028d86161580548912496451210c60518,0x86964118914984b09243090c4a22c19209612486121894458224,0x188515194449519844690428c424a8a2a3288cc223410c16258646091424661525,0x588515194466111e4a43088a2222c44565855916445885418114222b2c2ac8b222c42a0400a0a38588515194466111d6586975954d444f49038c34a2c70492061440030834b0471961a5d65535113d240e30d28b1c02481851010c20d2c01c,0x48c3328ca230b0911491844448220,0x8485111266d96985d65494d251140f34e30b2832071850840400d4c3246d96985d65494d251140f34e30b2822071850c40400d4c224,0x106190460612220c3208c0c2441102521194614529844875d850954448b3163cd3914d028804564600309b68357044075d850954448b3163cd3914d028800564604309b68357004042040c2348c5223abb03a8912b2a796698722826502288c903340061069e08e20611a462911d5d81d44895953cb34c39141328014464819a0430834f40c2348c5223a00e06918a444111e1976122561d534f30b40a50e4d11411192000c26da0d1c11c1976122561d534f30b40a50e4d11401192010c26da0d1c01c5243290ca222888cb032e4ac92a99e6988287145a238a1902321340801a18630a4865219444511196065c95925533cd31050e28b447142204643681003435243290ca222888c843028e2291256175165534893cd30e4502ca0c81c51060810033f0c9185d45954d224f34c39140b2822071441830400cfc224,0x22652546151814479330c42308881003849860618646a6115,0xc30a4a30a88d2a618986061808605111,0x9308d23148ca230b08921614186021408619121,0x1332c8224c89322654585941224d231488f05111484682888a423499466111444925160c6051810707200490b10b3224c8c423088851621664499188461110a68208242c23108a4220289946256214893488a223c48866511146611144458842a44332888a33088a222c18a0838390266511164112510c2230c84312889064589152619a44787102c42cc89323108c22212412040058462114844051328c4b0b0a2c24499866918a445111e4c8a310c4220498852214944451984451116080041c1c80b40c1028408c82820cc82d299944659044411254ca2328c223240b2824a0b5208542146454116561050490600,0x5102a20c303220b71125918602140866251d32c3108cc4324887248590849451c,0x42c3290a243088871045858652184443831c,0x52230a88b26915944861220ac312890a320894a224090056189448519044a5112008181452230a88aa5214944a21194429290a4a25108ca21400425218614a2119442860842a22a618652128846510a530b222a88a44294c20c08418619484a211944254c2c88aa22910a5308118619484a21194424008605061452230a88b0815594486122552b24aa0aa4a294c20c0902a9592550552514a6102008181448c308a8d2e392a2a10c82669852c79c5a42a2434d86230c82006e6d0c2e392a2a10c82669852c79c5a42a2432d86230d02006e6c8c0c2891165212884651091c95d449509340d58a38c2cf4452010c610061a6436f042072575125424d035628e30b3d11480031840586990dbc0080851030a0c322888a23a3ae4a6a2c92a81a7166147a240218c1082b00321b58238818506191444511d1d725351649540d38b30a3d12000c60841580590dad030a0c322888a23a00e2a916946195255523248c0a28288902dcaa4649181450511205b806c4d22b2890a2422ae3a8b2a91062079669c99289408c184230034c86ce0900ab8ea2caa441881e59a7264a2500306108c02d321b380409486911854454b2890a2890912a959255055121529506048154ac92a82a890a94a81004095064411106121652242b2890a2442144451684621120446812010a2228b4231089022340101485860585548a523248a0a2240b72a914a4649141444816e01b0a48aca242890aea2ac90b302a460e9a079269689c50c102d062001b18240ba8ab242cc0a9183a681e49a5a2714304034188086c60100cc0c3225419104441848595548c922240a522dcaa4649112052916e01b0428a24242bb23a8910b2a2989a069e59c512884182308c34006be0902ec8ea2442ca8a62681a7967144a210600c230d021af804086165411106121650d902144a43488c2a22a8185061851474724,0x530cac3210942308885208542149618444092b09423088852495211651116102050000210aacd22b088e8a61958642128461110a49230409322d42040a61958642128461110900712b0c8430888c891196061819105a92b0c842210d22308884a185821444418,0x928d2a30a8c0228088729454946051444478b10c2434a0c082dc30e0e1849469518546011404435430c0c332890c20ca186061994486106490b428c0a24888f0e082821251a54615180450110d50c2430c0c2510cca20c485694549460511d1c3000c,0x10aac0ab00aa02b2489322454916251414478724,0x908619158465110e230b328ac233228b26619484a1124461110a045050c48430c8ac2328886a4218645611944439330ca420c89223088850a184616085421644551162510504308c0c102840c882a20b72895908619194443490c,0x832cd2b4c8c0ca5458864918145051848498a48ca2331085108552465119884284081490828,0x12b0c2233128f218582143831c]
private theorem g6c7_ok4 : verifyRange 28 312 g6c7_gt 192 g6c7_s4 = true := by decide +kernel
private def g6c7_s5 : List Nat := [0x296199449611252c332892c224818506120945886135925c41493d054a30d3942d16410870c601b6838f045086135925c41493d054a30d3942d16400870c605b6838f0051910144086135975122553d034e30b2911016471420c601b6838b044086135975122553d034e30b2911006471420c605b6838b0041230a8c3028b222424309acaaea244a079a718594882c8e284206300d070e0902461518605164448486135955d448940f34e30b2910191c50840c605a0e1d230a8c3028b222420102981820508191054416a6154c85d44890cd5903cb38c2916816471426c61000e0c1686154c85d44890cd5903cb38c2916806471426c61010e0c06848c2a30c0a2c8890b0aa61aea2449069e816b1c898502c8e284d0c2001bf8240c2a986ba891241a7a05ac72261403238a134308086fe01024211946511861434c488c230a0c302d425846918a465119244684b08d23148ca232488d00303b4189118461418605a5230a8c2c8890b0aa64a4a101ae6ac81e59c52260408a3b2308006f609030aa64a4a101ae6ac81e59c52260400a3b2308086f601004181902665904619125,0x499586191851111e1442a48c2220418e21618085021864521119,0x48a2308d223230c22224899612544951214994790b0a92224893043828824511846911918611111,0x10b0a2c329295226591961254495941910498328,0x48cb348ac230889322211446111944408124,0x4cc2b10a22249085266158851112484280084ac2928c8230a888a661588492144442846425d355245460d40f38c2962c82460451c36c0683a30421330ac42490a2221223212e9aa922a306a079c614b1641230028e1b60b41d1a661588492144442400818412b0a4a3208c2a222950504184460416a24c2b10924288885126158849214444280081da12a0a083088c082d295852519046151114a230c0b5256194443893090c314891232888f021849848618a4489194447800c09a1288c302d294461116e4a23088b7092184542826c1db1288c302d224965110e110b242c88b2c283021822164859116585020030b10c22a121340ad09186115191840310,0x418605141460612a12c32b0d2c33288910452586561a586651121440228,0x296199866511e10c3348ad22b08c5224c25148619a456915846291260c90430cd22b48c5224c248458450ac420c892423408a08a158841912484680141490a2420714b0ccc33288ea6915a4449158448618a44992c2d2c2b08cca23a18e169158448618a44984a2ad22b0890c31489306485a448618a44984908b08a1588492194841911a0450450ac42490ca420c88d002829214484214645a58666199447441c,0x2121884469422a88b242830230a115445921408018,0x12519546861854488928caa3430c2a24401012519546861854489a6d95982144d749044f34e54c2ca1890451c4003083b30481a6d95982144d749044f34e54c2ca1890051c4043083b30080620,0x19612586651164b0acb092c33288b062896159612586651160850822b2c24b0cca22c532c2e9aa90aa20b1c79869688e192310204080db41db8628532c2e9aa90aa20b1c79869688e112310206080db41db842838a106191454518184a592985135d655240f38d30b44324614420709a0400ebc32820c3228a8a303094b2530a26bacaa481e71a61688448c28840e1b40801d7906191454518184a42285303240a902ca0a083020b532c34b289aa9088ae81a61e71650648c40e2b6102007561b42981920548165050418105a5961a5944d548445740d30f38b28224620715b0c1003ab5303240a902ca0a083020b484d0948641185144586565135521115d034c3ce2ca0491881c5003083a7044186565135521115d034c3ce2ca0091881c5043083a70040428,0x1d65135514893cc34e28b4085c51821030406580eed488cd223a648525144446510e1835874d25493cb30a35444e40805708511801b6990e7c10c3242928a222328868c1ac3a692a49e59851aa22720400b84288c02db4c873e648525144446510d0030a50c3025208882c452861812904441620180c90a2230c28ca21a406212164461911948c2230908a4422156458604a41210588120110ab22c3025209082c40100861648511119443435864d22551cf2cc28d51140e2180425c511901a0e6c10c10c2c90a2223288686b0c9a44aa39e59851aa2281c430004b8a2320b41cd8861648511119443400c6061090b2230c88ca44524869111213230c091022c0c902bc0880991860488116064815e0041340ac832208883308b29291484618146064416e2522908c3028c0c882dc03624452486911111d95945521093cc44e4cb3462905c804508301a603970440765651548424f3113932cd18a4172001420c16980e5c0105d91340ac832208883308b2a12164461911953030c0c902240c882220b52981860648112064411105a806810c2c90a24288886a981860648112064411105a810c10c2c90a24288886a981860648112064411105a8430b242890a2221a00616459484a41985585818106081c52233488eac3a89aa9127a261a59c520310b8a1081b00801c9a9119a447461c5932524553d440d30b28e1c32021855c40400ddc31c48c2c88928eb289aa89e91261a7145a0290304206080c2e1ada2619a447565133d51c648930b34e2914056170881030400ccd0c2c3223230e22619a44752228ca21c25848911a464911604304b09122348c9222c00614a18646111192c832208883310b52cbb47aaa264a430e59869c52088620ac84436c0200626cb4164191044419885a565da3d55132521872cc34e29044310560221b641003132c83220cc42d2c34083052861918444650c09483220c222ba88851118444488c2c442888c22224088118588851118444480104822b20c882cacac9aea9ea0e4a45a261a51c80c286090130200d061e0b224115906441656564d754f5072522d130d28e4061430080981016830f4822b20c882ca03214a1864464c20c403280c202d4610620194061016e09a1148c9032208882cab327aaba6312916a1460e81a19c88a202c04434006160b222919206441110595664f5574c62522d428c1d03433911440180886810c2d148c9032208882ca03224450d58f5d50d318948b28c51034e1d114404260800307043163d75434c62522ca31440d3874451000982010c1c00c106065c4302520c883088ae994589866911d0c70524,0x2a42692282879c69461648e10c2881ac0801dfa9258645191914666521,0x2581a2048816610aa928c82222808625109,0x12c0d103220c102d480862510944234c0c902d49616885911404008,0xc06ba4aa889652031e69c61242c3a62881320801e5a1110d6170d251544b29018f34e3095881d3144042003c7043185c34945512ca4063cd38c2562074c51000810f1c00c,0x25918105a923088a2018405b92a0c882d2965404010,0x1048d103040b522218485b82684123440c102d28186291115d865459311149034f54e20c2c61ca2431400420f4c310,0x5123048c482dc8196591194b032a0b72245884434318,0x40c3128852211911459440c882dc20a0a108186251096985d655465349140f24e34c2ca207081185103003db0421a6175955194d24503c938d30b2881c20061440c10f6c008,0x4b230c0d103220b524218a4611111,0x12c0d103220c102dc8086251844425148892308890c21c8086251844424008,0x1108c222049516211844408100,0x2961a944a11844419230c2a22ad2e0b0b1691e3a689c8182aa41aa0cc944881361801f5a595844414114,0xa48585181469110a488b490c0a348885001081866918a446585d969558649345050a38d3c720c2c91050010c20fbc418,0x2621a486051a44448842cc43490c0a34888902204216621a486051a44448010,0x2cc3108c2421c5986211848438908c2c22485844841c083050c,0x1328c0a3128902224960504188848816a0c40490ca2312884886526447846024d61d438a40f48d2c921731544504319901b683fb047046024d61d438a40f48d2c921731544500319905b683fb0071028c4a240888a58141062212205a83101421328c0a2408c4a2229446251096074d458409028e2d724f21535231165a0c519b0400fdc93093232888eb09a8b0810e81c5245ae49e42a698882cb418a3001f98238c26a2c2043a0714916b92790a9a622032d0628c087e600e26518146251116030944d245520e2d02893d73563041c6159681003e7208b14886b0128986922a90720594b127ae69820e08c2b2007c608630128986922a90720594b127ae69820e00c2b2087c600606209446251096074d611409038a5cf34b2485523111590c6681003df24c32888eb09ac20ea0481c52e7a4696490a9888a0b218c007ae08e309ac20ea0481c52e7a4696490a9888a03218c087ae00e205189444584d649410244e4173ca54834930b1c50c60400f3c3101420408,0x818562188461111a22c3430caa22c9615161a186551160850318,0x4ccb2888f34bb0b0cc8ea2482689c61279a594a90084d8a1880080608e34bb0b0cc8ea2482689c61279a594a90004d8a1880880600e2061a846111884464488c4a21c9994825944478cb0cc2310892221408e1961984621124442801c0830488c4a21a920694191061116e122312886a5818905b92c0c482dc036261184542420c1030518,0x40c3028ac230b08f265181462510e4ca3028c4a21c961696184542820c103061c,0xa5866514946551854468822c2c31488b1a459886115020050518,0x6258a561112665a6d855758949444c34e40f4cb281206147100083103c12465a6d855758949444c34e40f4cb280206147101083103c024,0x54a2c88c2224888b2445a9459118444911160450b30d423108d22308880a951254591124465111a52a24a8b222488ca2234158438910c242b08a2223cd8614558485a9a0c0c60218508b528c2222aa54591124465111a0ac2a4887051546162610a083031852a2c8892232888c856152449110e52a2c8892232888c945114451816e0ac2a4886863010c02282801661a846211a4461110154a2c88c2224888b295125446910a8ac21c28862214485211126c30318430a8c2a4221496164458446a416608aa0c2144784046d91908510a2428f0e1010c0228a9459118444911154a8ab30c423488c2220230028655886521584611121,0x2551854681122492b2308d216188861911e2c43128a4a2208870a3810c0c4046568958116961858438320,0xa1966918a44790cac0aa928c2220c08e2095461651184440801c,0x4646091424651526448b0888b255584862550a0850524,0x2c4b292c22b34a9526458916511164242828ca230308f2245848651181847891c1850528]
private theorem g6c7_ok5 : verifyRange 28 312 g6c7_gt 228 g6c7_s5 = true := by decide +kernel
private def g6c7_s6 : List Nat := [0x588652184446510a1995974524d560c40f38b28d5020451c82431006da109c1081995974524d560c40f38b28d5020051c82431016da109c00845233488ca1218a469119a448932890a3488924224432c2eaa2326b1a7a061c5a4a142023b448a1840362118220432c2eaa2326b1a7a061c5a4a142003b448a1840b62118020d1021218a469119a4484908c3032208883308b721218a469119a4485412c88b0308726158616945911646106043130ac30b4a2c88b23081001848561219a066156968803201c61148cd22321146111918498228c22323093065184466150a4303222b71a2144443894ac30b4a2c88a0c0861295861694591140800c15b1b0808903244b0a228c22323093051594846519854282241091148d2233489084518446461264a42328c22214caa9ac48cb84420c18a1a79651c922182d3620e28020f8210caa9ac48cb84420c18a1a79651c922180d3620e28220f801011204518446461254423288c303308b704518446461251303220b709819105b8c2887294525164450604314a2928b222810018d360ad859149819105b8248546951020440c4aa92b2c2888a0400834d83b6252119466150908904240c81148cd223240c21119a064419845a9148cd230889124858a4669184448832015a1088cd03220cc22d29116651a44449a6585d35511123cd59050c38628b2012451c30806c41b0441a6585d35511123cd59050c38628b2002451c30816c41b0041088cd03308b4a45111464612648a2228c8c24c51461119854282240c91092c52334890a0616886111444439030b443088a2221c0062495905646125248056821a1242c5233488ca51198547923088a24c918445126122249089258549848950604412c2a4c244a810020112064828e21218a469119a4485110a4432208883310b506408486291a446691211c60418,0xb92a26aac8a441a61c59481ec0c38418a232080215a195255d44d649544824d30e40f2ca0581c3182144004170491751359255120934c3903cb2806070c6085101105c0245243290c4ca421846251166055d65125503cc2ce4c744d20a2410c610201b699104c1140c231288ab02aeb2892a81e6167263a2690512006308102db4c882618462511500514c2b243130852ec24a0aaa011e62c41699439c6a24b41b620cc8200816d042ec24a0aaa011e62c41699439c6a24b21b620cd0200816c84061189445585d449515058f3132ce1c844d2890810c6100699101c1146175125454163cc4cb38721134a24200318405a64407005021444a28c0c282c246061416148230c28eaeb2890aaa079839699c6a2414486c0c2040801ffa145151470720,0x14b0ca42890cc421c9116961948512198843840c424b4b0ca4331092a961948512192443924ac40a2484864910a49221484859418455b9b081c21442c2432488519418455b85308d0951514408118022a2228100303b636103040a2040629619485121924434424,0x2a61648612198849210a488b530b243090cc42490850a10a8462118446661116045d52544d239140d3cc2d6283207199142681004330c41508c423088ccc222c08baa4a89a472281a7985ac50440e332286d0200866a8462118446661110841530b243090cc42490872a6164861219884921094423088ca8b3308890205886521844661125,0xa4866119986211120cc3210c30a348216061224b0b0c2c4c20c090258586162610200808181841490cc23330c42222444648184461816e430a888c2230c0b710d892169219846661884444710,0x9a4629122430b348c52244390298586166918a4488520,0x924518199064416e2c430c8c24242844648165061816e2243128c88a1a1901221a486491894439330c242cc883222c0861221a486491894435330c242cc883222c488692192462510d0030720,0xcb0baca909288a079899c69651238cd0a20610200886a496121210922b40cc83220b508a15884191848474320,0x645521144461112248c2328cc224c16110a2c20a2245161222242444480100c502141890220,0x1221a4865114446111126991175954d46124503cd38c2ca2481c31856c2040112c3102443490ca22888c22222d3222eb2a9a8c248a079a71859449038430ad86080225a9214446985844444210,0x4cc2b08c222349116661844468518,0x48c3228cc2254d30bb2b125288a06a671ea98916406d8e10c2880802298650d30bb2b125288a06a671ea98916404d8e18c2880802298450a4961212569961759425549345034f38c2ca1481c61030810044f1491a6585d65095524d140d3ce30b2842071850c2040113c424,0x2a4224911438210,0x12a0cb02dc884445440b71085951414110,0x1108c222349886211244438118,0x22a30a88f092186443811c,0x150894231088d2a21648561184442831848c3488908865a8462111a332b130890630a885611844424420,0x430cd223c260644111048416e04704c0c8822209082dc00e20559144855211165d85084913cd38930b5532901c60450020da6446b0480459761421244f34e24c2d54ca40718014108369911ac0202242b28c2230b088961125164450e4b0a488850418a18512194464611549024a0c882cc584494591143421450c2890ca232308a862044856518446161114903420c882cc4a4561148446996161514c65d054a34f38c24b4941080811da0c06c467046196161514c65d054a34f38c24b4941080801da0c16c46700602644903420c882ca914621124448966191572115523ca38d4c930b5101841c109a6c00c463048166191572115523ca38d4c930b5101841c009a6c10c4630081420c882ca33228619446461152522b08c42234945608506046128ac10a0400c2481a1064416542c23c891524521141811c448a922908a0400e221124448566192111573d548a38d31324b50611008705a003117c1205986484455cf55228e34c4c92d41844021c06810c45f00806644903420c882ca10a21119116161114c232c0b516119114350c0b509218405b8490c202dc03632d08605a4888ca22dc52161816921a12c28484189446461152c234a28d32c2688a32cba052a68879c6125a4a06404382036d08b608c32c2688a32cba052a68879c6125a4a064043800b6d08b600c24819605952c0b296119114342140c40510,0x1328a4a31288925859946251494448110,0x53230c0d082d4d32bb0b28aa682291e61a71459240e08a30810603623982d0a646181a105a5a6576165154d04523cc34e28b2481c01461020c16c47353230c0d082d203422919a44852c0d103220b52581a2064416e15a0cb0cca292888a1915a064419205b8450c243288904a3a08819619945251114323048ad03220c902d420944a184865111d0040320,0x818619184948944ac4a20c58461114446151160c10120,0x498622148861110e0da6565d551349140f28960d38c2c804718414201b11ec10c24c3110a4430888686d32b2eaa89a48a07944b069c61640038c20a102d88f68886111a6143400c,0x4b230a0c322d48946111116576154d644f31038d19250b10a2481c50830400f2c610,0x44c29308b2221865438314,0x246149465118444493489122430c2222c088246149465118444453488922430c2222c9186885844444010,0x930c4431309126114846595884458520,0x2115445645124449876195d55894903cb38d31344a50804518400309b6848f049076195d55894903cb38d31344a50800518404309b6848f0091288d0c32308ea8819204941a1064416e24c2890aca3088c2c22aa20648125064416e24c2890aca30b08a842820e2511a1864611d5103240d083220b72881a1064416e21b1088c88b0b08ab2bb0a8e9262a27167a0b14698a12190d0c1080802458628caec2a3a498a89c59e82c51a6284844343062020091610a2511a1864611d5103240d083220b511158844911266196952475d05922cf38d4ca3142054440466c00c2121c1246196952475d05922cf38d4ca3142054440066c10c2121c02421a1440c903420c882d28446161156585571d24c544e2d03d634a314248103182040120c3146585571d24c544e2d03d634a314248102183040120c214107051c,0x50c2c88c8c23c908442194461110a4a230888512218a464911a114a490cca2228870030284043818e28615946111444656121,0xb40c082820cb23240b725a18486411256995976155094914d034f38c2ca0c81c4146081004970c91a6565d855425245340d3ce30b282207105183040125c224,0x1330d0c2908c2232888f2661844618594447801c,0x86161864611a10c2c30c8c23410c0921194614584844985ca2095445103cc58b38d45348664569b1c30810049f644185ca2095445103cc58b38d4534861c569b6430810049f1c4041848cb092a24b2309094bb04acaa842079869c9a489608c288d00184c8e24d824052ec12b2aa1081e61a72692258030a234086132389360101925844495829759551325240f30e3512c80c61440991c1004930c91829759551325240f30e3512c80861440d91c10049308910a2cc8b12294945196048419105b8a28cb02420c882dc13606918a4455760825458a14f40c2cd3954524c11c41996800c211fc1145d82095162853d030b34e55149300710665a0430847f0051232c92323090ae5304aca10aa079869c5a6922282308c80386108ee0902e5304aca10aa079869c5a6922280308c82386108ee010192584449585ca5944c955240f30e3512c81431841c204011bc3246172965132554903cc38d44b2050861070c10046f0890528,0x2eb289a48aa81c79a616508490c0e30a184080251a1119846211111d75844d151054e3cd30b29220914660308101a6445748a2430c8c23ab8eb089a2828a9c79a6165244122863301320802238638914486191847571d611345051538f34c2ca4882450866036410044748a2430c8c23a10e29858446611884444510,0x8994921849448490a922248c42234108121184466110d,0x844511124443849089230889222340062261448565194444446585d54d439244d40f2cc2962472051810c201a12ac11044c2890aca32888888cb0baa9a872489a81e59852c48e40a3001840b4255a2614485651944444010,0x5283420c083040c282d48586061808502149452110d,0x8485211844409022c243088810c009546151804475090c222044616421123222488850c202002121844405210b2a24a8892045848611101180011c,0x22c32308f26a14a846995da59b55348361139050c34b1cf206289005044083eb0c6031c42c3448c922048216161a246491020c0061c,0x52c3010c22234d3242cbb0a0c8247a269c598a9252608e1882b610025d8230d3242cbb0a0c8247a269c598a9252600e1882b610225d803099460612161a6565d421549044f38d30b4ca2460471050800c4b7048186995975085524113ce34c2d32891801c414204312dc020,0x52c3088c4c30108929618446261808448210]
private theorem g6c7_ok6 : verifyRange 28 312 g6c7_gt 266 g6c7_s6 = true := by decide +kernel
private def g6c7_s7 : List Nat := [0x48466110a24233088500104846545984428708,0x1228c8c24888f0a3b0ba6b2a8a071e696614a1291008818c100db4c898e08e245191849111d1476174d655140e3cd2cc29425220010318205b699131d228c8c24888e80382b01aeaa68a471a812798b16528390308136080d32261a51186161210d6171554c345238d41624f30b2941c8686119081004bf683185c55530d148e3505893cc2ca50721918468204012fd90c0c71230d223088c0a22a9445221848439242ca22910c2421c0862485944522184843800c4c43220c442ca94061018485a9288c242a2887251184854510e00307684a03080c242d284464818945b9280c203090b4a45112061816e490b228c4aa3a3b410d033226219106221654a23280c222d48485b9090b721210e452b242c88a0c0862295921644502003046c1db12c2c242dc91462551e1db086c19a1288ca03088b4a11151062516e508b288ca03088b490d0a6166219106221650d9021448c3488c2230288aa12149459119444394c0c9032209102dc086212149459119444354c0c9032209102dc848525164465110d0030428d303240c882dc214698192064416e01b1090b223288c30a1a386216584848581565535d220e45030f28d2d42411c21840d9004b3048181565535d220e45030f28d2d42401c21840d9044b30081230c2230288aa51184862510e4a23090c4a21c00625118446181654a03080c4c2d422064818485b86684a03080c4c2d2432251184461816548a31128eb01aa9ae2a281c698912b1e5a8394404308c820095e848651186143431c0850714,0x289192461816a4a23130c4a22c94462618944580140da1448c9230c0b4a50184051018845b9422d123248c302d213429518914844b0d242890a9232888d22512444a110e04604b0d242890a9232888ca2512444a110e12c3490a242a48ca223200c226194461851543028c0c882d486051819105a80685242890a9232888ca18146064416a0461490a242a48ca223248465812205a9490a242a48ca223286151859114040180c50520,0x48952519545811918478948ca230b09091919246111858429240ccc2dc30411919246111858424720,0x1292d20b048c20a4c9056111891428224,0x24a3288c4c30908b21859446261848458914,0x206199462512269b6585d621340f49138d30b2955091c118510300212ec12069b6585d621340f49138d30b2955091c018510304212ec020,0x1430c8c28908f264591846911088a3288892221944448414086031c,0x4243308c42214a2064818485b8ca2d103240c242dc1b624859186951454489869755620251945240f34e4cc28b1c96c11461000c4e30481869755620251945240f34e4cc28b1c96c01461010c4e3008086c1c21090cc23108849251a545151918488928d2a28a8c8c24401034c2eaa810a9b291e8ac62071a516412d8e308182009be29028858486611884424508,0x95451518044890c8c222249116111120c40320,0x94461612669b6566175494d245440d3ce30b2812061471000c213ac12469b6566175494d245440d3ce30b2802061471010c213ac024490b0888f2891924489428c8a30b085064082164458584282201070724,0x1428c8a323092224ca1464519184911260891428c8a323092224c432c2ea2a4ac7a27206985a452628630e204080db42778648432c2ea2a4ac7a27206985a452628430e206080db427784482922461a44611181448582195565d448f45038c34b2930491c414601a0c2139c12048c3488c22302890b0432aacba891e8a071869652601238828c0b4184273a461a44611181448402042431488d3233042cba891e8a051c6aa99859218e20ad04d82009b618c21218a446591982165d448f45028e3554cc2c90871056836c1004db42431488c84309446581a1061116e6086575065923d139540a31334b6c11491c401a0c2135c16c6086575065923d139540a31334b6c01491c405a0c2135c06c42431488cb2430ba832c91e89caa051a99858a4863881340802698630c90c2ea0cb247a272a8146a661629210e206d02009a610c0a30918611181448586555d650848f45038c3532ca2411c5106003084cf048186555d650848f45038c3532ca2401c5106043084cf0080920,0xc2ea2a4a6b2459e7206985224083b228c184080279a6915846061255d85545934892cf39030d44a0481c4185003084cb049176155164d224b3ce40c3512802071061410c2132c024,0x22218484290c2a30b2428302108615185921408008,0x698685191461119184790b0d222488c2223410e1a61a14645184464611d42c30888d212184461150a4d23148c30a2c284043084861150e2c23222c8c224d32b0e22499e89cc20a865ae314698a104b628408027d902020606304615a61914611191847461c,0x43432889321219254494b0d4a2b08c88a1c249589122432b44ad08a0c0902195a25684502008070c0c40424,0x29858518146111918488530b0a3028c223230910440298605184464612265859550a2485d03d130e35348b10369b1c6142040140c32065859550a2485d03d130e35348b10269b1c6143040140c220108094acb2334a94b2c2ab28ba649489881e71a9161b440838a30408027f8650cb0aaca2e99252262079c6a4584d1020e28c182009fe11429659646191859645125,0xb12c0a309293112189461450e43230c28f2261504441191142821c1c3032442230a28b295195464859844686141490b10d242cc8c242248615621a485991848448610209122aa323232c3225299061918505b9320c3230a0b7221594547876c19b0b12c0a3092929891848649112428a2c30818918486491111490328,0x42a3028b2231329312516446111884458224,0x24518446661918498890c4a30a28b32c34b28a92b8a81e92269c62658253639030020610a1e08a32c34b28a92b8a81e92269c62658053639030220610a1e00a0a4891461119986461256985d959551341244e3cd30b2432881c60851010050b0c91a6176565544d049138f34c2c908a207183144040142c224,0x2265858646199449884ac30b1308302484256185898408024,0x11259946125266da6175956542534913d038d30b0ca1081c6142040145c3246da6175956542534913d038d30b08a1081c6143040145c224,0x915519191961912e6da6585d558b4d24503ce50d30a1482471840c2040146c52c6da6585d558b4d24503ce50d30a1082471850c2040146c42c,0x814511125864612a40a288892c32309504504b2c2ea2caa481889e71a5a650a38c408184080db428f8a504b2c2ea2caa481889e71a5a650838c40a184080db428f88508a465119a449595c961459548c45038f34b4c328718809a144040144c3244523288cd224acae4b0a2caa462281c79a5a611438c406d0a20200a268a465119a44942246585d65154934503ce34c2c914a1c81840c2040141c5246585d65154934503ce34c2c910a1c81850c2040141c424,0x2ec2ca14926a9881e69c5a23104b238a20200610a468646111296165d455348a31038f3512c3248187085101004f70ca185975154d228c40e3cd44b0892061c314404013dc228,0x2461a4461111648c3088c28a2c18a2521844449090924214008222591869111645223c24461110e18701140840414,0x83092430908ca214911506184849211944284084ac3228c22288888a21a2486121194428c22aca24426569819105b948ac3424288908d8d90099568848610248c31488308452584584088d06159105a9a181051b0414000200832585135d22ce3472913cc55621018114401969b14ac7201820490c242328849185918691106090b23090c2041a44961161400004110b2308d0c089116121248465109102010c4ac3228c22288888a21a86561912511232c089030a0a282dc658616144864511d4342250c44332890a322889089512162911514712b0c22288886a4659a45651848484324,0x1492c4430909129219846111848429222d243308c223090850810190292198461210a5243090851210a48661191161210a1020720,0x14b0c2c33288b2445a586161994458614210b0b0d2c33288b08619a4629122488a430cd2314891084086566918a4488a201850314,0x4ac30a8a2a3208882224388c2eb288a681c59e698a9491208c40a184036d3229b82209586151454641110444471185d65114d038b3cd3152922401881430816da645374ac30a8a2a320888222200821919444752b0c2a28a88932c2eb289a222071e91661aa8e51209030a184036d0a6608832c2eb289a222071e91661aa8e51201030a1840b6d0a6600826815906521848595090a243290c202d49686051164522348445461948439088a8c329087001810c0c2851861118a4468a30c5223448c0628434212144865218405a45644d02b20ca43090b2883886465111d5d859551345048f38c34b2870492061440c00852f047176165544d14123ce30d2ca1c024818510304214bc01c,0x9146111444656111445949092430908ca21c911492184846510e183021448a3088a2232b088a22a86569918644a54c8c922c40c322dca61699192458818645b836c48cb348aca30909290612484a11848439222a0c24909423090870c18858645186548511090a3228c34234911506124861210e0c6111090a3228c3423221010488445111958454528,0xa48661184461210e5243308c223090870018a486611844644584843840c,0x1230c42290888c3308892461884521111866111208410c8b22308890a68159066218885a9108a4233088930d2ea2a9a22147a091871ab105b219238a304d8200a8618830d2ea2a9a22147a091871ab105b211238a306d8200a8610832d09a056419886221694422908cc23080b7221198461016e4ca31288b211191861211a4223230c2423410c0e2891861118a4479230c2231488f003830a32d84b6268159066218885a456810810c8b22308890b0ba89acaa252481e71a616406c9228838c10200a7e19030ba89acaa252481e71a616404c9228838c18200a7e110246584951256486461295d85165534912903cd38c2c12481c51060030853b04a176145954d244a40f34e30b0092071441810c214ec028,0x2651894505121861111e20a2430c2223c40e1a259a56891819619129,0x28518145111854469428c0a2888c2a234985654589461511e1c60218,0x48c2328c2430888b246191448995d851528521231140b58f38d4c90db6861c21010054f0c8195d851528521231140b58f38d4c909b6861c31010054f0880c50d303240c882dc628698192064416e09b062020512308ca3090c2222acaec14aa6a24b1881c79a5a228648e40cd0420200a9618a32bb052a9a892c62071e69688a1123903341880802a58428891619129,0x91968919246191914499322d223088c8c2242122925a2460658644a50cac48b0b0c0c23c9196521a246191914494728]
private theorem g6c7_ok7 : verifyRange 28 312 g6c7_gt 305 g6c7_s7 = true := by decide +kernel
private def g6c7_s8 : List Nat := [0xc10c843328a22214491582190851110a1c21048c0c232a2064411105b9022c882220b706d8888511115290b32888a21498441914881000838408919846111051050218,0x2111818488528caa32088b2155215448549165210a005022014a32088b0a519044580144a43022852225160c211328b0c1010a08408a466511d6985d66554c749140c38f34b50a2480460851030055b0471a6175995531d245030e3cd2d42892001821440c1156c01c,0x22558556051224c4311093211144460550e0c90220,0x10a8c423488c0c23441161518846911818468418,0x899686585860612a6986d765655429245038f30d2d30492071060050c2159c1286986d765655429245038f30d2d30092071060450c2159c028,0xa486061944459968561455649344b40f5cd38c24a1872046c10030856b2451490c0c32888aa88192061819105b9440c9030c0c882dc136291184464611e6996164c74855113105cb38f35521b283246102040158c31c6996164c74855113105cb38f35521b282246103040158c21c21b1490c0c32888aa181a5061116e43034a0c222dc0362185a216061256996145922455515cb40f38d3131c32862040810055f0c91a6585164891554572d03ce34c4c708a188103040157c22424507146986555944d25d140e3cd2cc1432892061c2101005570c51a61955651349745038f34b30508a2481870c4040155c214,0xd12cd2b448c0cb0c8972245454619581449892c,0xb28caa30a8c0222c9546151804459208c44a348944383180850614,0x9a462512269b61759955321245038f34c50b2890441c61400c215dc12069b61759955321245038f34c50b2890041c61410c215dc020,0x12308ca3090c2223c918465184861111e530b242c2c234cb4c16a2a38c99ab2262079c92e50a412d880801842bd8a30cb4c16a2a38c99ab2262079c92e508412d8a0801842bd883030e1438d32c169aaa2eb1a8a079c62438a312414d881840802b98a38d32c169aaa2eb1a8a079c624388312414d8a1840802b9883886461112d6586965535172cd44e40f48c04624a2070051030856f04b1961a5954d45cb3513903d23001892881c11440c215bc02c,0xcb0b94aa8b2692281e71a61648c40ed0a20610200afe9a456519196451296576155944ca4913d038d30b0c92061c2144040154c3286576155944ca4913d038d30b0892061c3144040154c228,0x44a2928c8c33288d11458946461994468918,0x26615886611884469a65858655351749044f38c34b1492886c7103081005871461330ac43308c42232d32c2c32a9a8ba482279c61a58849443638a1840802c3a6615886611884464418,0x291191860519844788c2d223230c0a33088f02384616911918605198447801c,0x21a180962512a6996d759561429349044f38d3012c62481c01440c2163c1286996d759561429349044f38d3002c62481c11440c2163c028,0x26958a56191326da61765558c4ce41244f50d14b24a1081c60c2040164c5306da61765558c4ce41244f50d10b24a1481c60c2040164c430,0x59186461112a0b230c8c2225411412b30caeaa499881c7a26a850a59020200610e336d0b2e29412b30caeaa499881c7a26a850859028200610e336d0b2e214229184449566172595524cc3903d135404a2c801a1440c21c6162c124452308892acc2e4b2aa49987207a26a80145900b428818438c2c5a2918444940246585d65534944503ce30d2472ca2061440c2040160c7246585d65534944503ce30d2462ca2071440c2040160c624,0x32eaac9a292061e5a869c51048e184288080cb02cda921944465758655349140f50c2ce3452892071180c2040151c51852432888caeb0caa692281ea1859c68851240e2b01840802a3a921944464418,0x29655351245038d30b3c81c61050c20405c9167ca59515449045338b3cd3072061180c20405c9149d4888a94b2aa2480a8a671679a60e19030810202e4894e18a14b2aa2480a8a671679a60e11030818202e4894e10a0e289195915294cc2130812661098409a004cc2130812a4b2a268ac02091e60c51c59a43608e288d30b861087ed802a4b2a268ac02091e60c51c59a43408e288db0b861087ed0010008a16661098408700328b0a2ccc2130811841998426106308333084c20cd02100020025816906441994595625565351140f48c18e28d2c320710568261704010ec3644b02d20c883328b2ac4aaca6a2281e91831c51a58440e20ad06c2e08021da5816906441994594264452232b12aa6a2280c79872451a58640e20a130b820086e18c2c4aa9a88a031e61c914696110388286c2e08021b8430864519191461212555625351141228e3cc34b1812071055c00c210bc12443228c8c8a309092aab129a88a091471e61a58c0103882ae0861085e86451919146121250090628,0x135103914893ca30d2c75951052060400c2168cc30ca223aa2681c8a449e518696386a882903040801e18638a2681c8a449e518696384a882903060801e184384995161899616125,0x5122440c923440b7266128461111942430c8c4232228f0845911626189441811c29030c8b486309186451484661121,0x6155d62474d440b38a48d3113c818565a0c2101004434a2a92892aabb0b0e4a6a2059c52469889e40c08ac8600420b560922abb0b0e4a6a2059c52469889e40c00ac8608420b560122425844474928c4a24c221522124862210a0490442a442490c44214012049186069416543034a0b28851184491184446421c,0x660488182468816e3302440c123440b700d850462111910c2a10c44204218542188841840010c2a10c442022184841888418a10c442022800a309185211814661125,0x29514446655166da5c54d665448f31140a38d60b255207183102040116c314,0x88ac22a24cb0baa9089ac7a072249a610594a0638a302100db42db8220cb0baa9089ac7a072249a610594a0638a300102db42db80209105441864594a20c322ca8a443585d54964cf40e3511142483032ca1c51820400f3c40c,0x2181a2060916e54c3010889491844428a48c222140042051825434310,0x20259644792888525110a142031c,0x1330a4432908f241599143831c,0x21654496211226da6585c85163d049131538d4cb24a1870c5102040171c3206da6585c85163d049131538d4cb24a187085103040171c220,0x66186462111210cb112b24b3488a223408812819905041a105a52b2c2ca8928ea491a105b9222cd22322606641a105b842290432108a895592440908a930b32284842808c2651a1443401c,0x40c3008c42234a444911894428118,0x28830c8d082dc8a4464420a883040b72021865424b20c202dc59061016e24aa3c4944851204641116047092890a2408c8222c00e08d81b62051860608569682021840a2cc0c302d4d32c2eb2a91ca1e99649480c88a69060e0881840362e982d081459818605a5a6585d65523943d32c929019114d20c1c01030816c5d340a2cc0c302d20340a308246511215d865621355148f38b30d2895101c6141100083173c1205d865621355148f38b30d2895101c6140101083173c020,0xa55511559862111e6da6576161d04cf39244d54c2d4288241184143080118c11c6da6576161d04cf39244d54c2d4288240184143081118c01c,0x1330a4c28908f262146443821c,0x215544562112265b6985d521440f49131638d2d32891c1185102003177c12065b6985d521440f49131638d2d32891c0185102043177c020,0x264196461916a29231488f2ec3442c98ea2a71e81669852489230a088cb600610bc608e2ec3442c98ea2a71e81669852489230a008cb608610bc600e08d099065918645a5148a9232888f2ec34b103a6aa871e81652469889228c0b223600610bb608e2ec34b103a6aa871e81652469889228c03223608610bb600e25918645a4568282302ac9224ac2cb909a4a2a4a279c69859480e3062b21080802eb8648c2cb909a4a2a4a279c69859480e3042b21880802eb84489146591864485288c5223ccaec2c3a8990a9c79681a61491288c20a080184db42e58238caec2c3a8990a9c79681a61491288c20a002184db42e580389906591864594cc8c0a2dcbb0cac990a8ea1c79682451a6122a2d82308d001842e182d8bb0cac990a8ea1c79682451a6122a2d80308d021842e180d88a465111d5d864759321550e3cb40a35230915118405a003085bf047176191d64c855438f2d028d48c2454461006810c216fc01c1591320cb230c8b2941181549585d64d455225120f38d30b2901c61050c204016ec3246175935154894483ce34c2ca4071841420c1005bb0890420,0x1130ca4234a4962659494a8718,0x2225166d86995951514944cf41738d20b30724a0c60840400c7c314,0xcc0d083048d102dca106091a205b826c4443090ccc23a8846425911488c8892224ccb42ac4b041882a72259aa1e52e3a690808cd801842f78248cb42ac4b041882a72259aa1e52e3a690800cd821842f780482102161884609598445451c,0x215181449916e42a30289322dc036215181461852645b856c502b28889224ab88c2aa12922b1e59c69852681038230a034c8610be60922e230aa84a48ac79671a6149a040e00c282d321842f980489486511844445230a4a34a8a2230a88d3022ea8c8a49a0b1c79a616528d1240e18ad84c8200bd618c244196061812105a5230a4a34a8a2230a88cb022ea8c8a49a0b1c79a616528d1240e10ad86c8200bd691061812105a4928d2a2888c2a23210c0a20948651184444585d559245341438f34c2ca1842481c50c2040179c610,0x32c2eaa84ac9a089e71a61652440ad0e30818408024d91514446551256195d55164c94113ce35230b2812051c61000c211dc1246195d55164c94113ce35230b2802051c61010c211dc024,0x284181050419245b93488ca481a1064416e24c324a88883082050819605b9308ca2324a869a819105b94c2b503220b704d88486585151430318,0x1040b203440b720858205901a205b836c410b040b203440b704d84986661216586965d351521245038f34c2ca2411c5180103085ff0481961a5974d454849140e3cd30b2890071460440c217fc020,0x928cca31288f2485494665189447841c,0x222184866a11e4443090cd423c10e26a1888612196147841c]
private theorem g6c7_ok8 : verifyRange 28 312 g6c7_gt 342 g6c7_s8 = true := by decide +kernel
private def g6c7_s9 : List Nat := [0x51194461111a5985c624a51254f30b38d4534080c76996c2040144182c3180a23288c22232b30b8c494a24a9e61671a8a681010ed32d8608028830585119446111190860288ca230888d2cc2e4943a4a8c79661c6a2a268101b6d3210200a20c0e18c2cc2e4943a4a8c79661c6a2a26810136d3218200a20c0e10c19112446185844475761628954748f2cc34e5114d02061596840400c2180c51c5d858a2551d23cb30d39445340818465a14100308603107071848cb412ca2252b2ec2a4a852479859a7268224023b23001842882fd8250b2ec2a4a852479859a7268224003b23021842882fd805090961112561655751325240f2ce34c44a2031c2185101005f70c9185955d44c94903cb38d3112880870c614404017dc224,0x2eb14aa89a282479c69858e490288c0c184080307a145991624529,0xaac9a48a881e7186945884903ae30a0801843098aaac2108a47a851c61a5a098e48cd2e080184cb022b926584448455951112123d428e34c2d04c72460d7081019605b30c8055951112123d428e34c2d04c72460970c1019605b3088123092230888aaab082a291e82899c61a51640e48c0b0b801842d782289184911844455558415148f4144ce30d28b2072460185c10c216bd23092230888a80283082111984621111,0x9546111124aa30888906842881023081565858614080180840310,0x99860218244692c2c10b222c2c20c08c25858216445858408018,0x10b0c242210a42234461621199142821844c30888aa16184849911a4c8ac48c4221410c2111865404014,0x44c2930c2223c484611186542821c,0x296145851219884594b0a2c2890cc422c8a84784328842532910238219442129948801c0c50614,0x30c3230c842430c2221c2214865220835c74d421230d38a24f2d141558604415801a6d918ac1200835c74d421230d38a24f2d141558600415805a6d918ac02018312309243488c2230908488654486511220c25c749421330d24a3ce2d05515850441980196da189c1200c25c749421330d24a3ce2d05515850041980596da189c02030c323090c308886926181461111a328ac22c88a42283023065158459114845020060432a24242106b8ea1092661a49c51e5a08aab0a302230034c8c46090041ae3a8424998692714796822aac28c008c02d3231180403060a1061848619186421844435230d223088c242129846441884598828a423088c42234414521184462111a006046448c3210c2221a81461111a6575074d519030e35258944f2c20ca2011581006da187c1186575074d519030e35258944f2c20ca2001581016da187c0184883108b2a5218485a8890c842a40b7112190854816e01b18684a43090b4ae3a6d241a8c9a6147aa712b1081612220cd8ac0200c3616161216921a04641831308c883108b2a4618446121094c23088c302d42446511894448488ca23128890020c342611844618169422310a8aae90e20682a49879a52610ab28716890cb4c0c0801f3a51186144574831d011524c3cd28559350238b448619181003cb60404144a4b230c2221a28406109a4529158461611d,0x40c3210ccc2430c22224a48512189461610d40c2830c44321083222c81850618886421064458014328b330c0c3210c22222206292144862518584344b0cccb0b09126619084861844449120b283088b5118589059418445a82681440720484333090c3088889121894644585843460c,0x84461611a6d961a5945c649338c4503c82cd2952451c2103040186c518,0x30c3230c8430888b24619086111164c4b088c24224cb44acaa820a6a0b9c59e9225189b040238cd8018431b8220cb44acaa820a6a0b9c59e9225189b040038cd8218431b802040a08289a45291858629125,0x960518186461816e4b028c0c3230c0b704d894466658a448585d65124d521028f2ce34c4490c418714204069918ec32061759449354840a3cb38d3112421061c50c101a6463b0881340a502b20c322c2b30baaa2692281e59c61a51240238c28803218431982c09a052815906191615985d551349140f2ce30d2892001c61440590c218cd340cb0b0c8b080c09446191255975534942512cf38c34a4080451c61000c218bc1245975534942512cf38c34a4080051c61010c218bc024,0xaacba89129a079669c62250ec1030200610a20a4e9186111255975544932503ce2cd3112851c81840400c218fc5245975544932503ce2cd3112841c81850400c218fc424,0x128ad1230928f2245844439a6d76070d455348f2ca39141958c348241184140080170431a6d76070d455348f2ca39141958c34824018414108017003031c,0x82464818605a91288714a19a4458290b708281062121884409242d08a0c08000181b420919206181694043148ac2232aacbb02b23248227a652849c41668e600d02106207de9a445565d855914649044f51334a30e20b2470040420c3d31050018,0x40c2c88c2221c91169512846111161431230a4a30a8d0223aa114a51844459030aa43088870828818591184443451c,0x1048d102440d083040b71825818602186447595972185151d044f4cd3892cc292045182683100193c11c6565c86145474113d334e24b30a48014609a0c40464f00710a8d02303090a1119605a995da6144d63504523cc3885452ca2441c609b0c1003fb11a1088cb02d285445595d851615335044f39230b2882551c11060830064b045195d851615335044f39230b2882551c01060830464b0050520,0x112ac4a224884428010,0x4d23148911961808478a48c12a349115911166d96856083d54d24562d01945c938730d2840420c0195c1146d96856083d54d24562d01945c938730d2840020c1195c014146061c292304a851185162aa28a881022855051410600505080870420,0x1348c8c2449946495911448420,0x5083048cb03440b529511e61959755a4874d044c3cd38a50b20125b1841400c2197c11c61959755a4874d044c3cd38a50b20025b1841410c2197c01c65859755a4874d044c3cd38a50b20325b184142040196c31c65859755a4874d044c3cd38a50b20225b184143040196c21c1da1420c1232c0d102d288861212161959751548845330f40d38a2c12461c41400c2194c12061959751548845330f40d38a2c02461c41410c2194c0204903420c123340b722218486445255103220b532c08a2a2a499a72262c41e82e4945b418c3b610200c8e1b432c08a2a2a499a72262c41e82e4945b410c3b618200c8e13421859105a908ac882dc9114690c28302308614080181db1b6819a1130c22304acd0a2221221618446095961454520,0x4082820c922dc81050419245b90c8cc2a249114594b0871145a1141810c228b42281001810a0a2023606d89a4465a5d96165524115131cf38630b28d2481430840400f7c718,0x269126408b090c92a1ca11612186464851210303246d86995d655151241324834c3cb38a1c61430840400fdc824,0x53232aac92254cb4c2caae4a852292079c998696090d8a38c2001843358250cb4c2caae4a852292079c998696010d8a38c202184335805046465918644948c8cb230c8b729919554a596955976142894523d039330d2c42011461c00c2199c12865a5565d850a25148f40e4cc34b1080051870430866700a0424,0x930ccc2244986661120040930c88b330890c204986595998448a10,0x1151a44511195448996086975944d04913ce34c2d52812471806c51030867304808a8d222888caa242cb0434baca2682489e71a616a9401238c0b62881843399151a4451119544840206985d95944d549044f38d30b2032891c21851010066f0c81a6176565135524113ce34c2c808a2470c614404019bc220,0x2ecb0b14a2a9a061e71a916892390d0c18408028833ba8159446055295d95985544ca40f30d39244b0c9207086040144198c3285d95985544ca40f30d39244b0892070c6040144198c228,0x6486691224ac2c88c8c24ca11589194464950a0c90220,0x25433509526a192449862869b65759561429349140f38d30b0491481c61000c219fc12869b65759561429349140f38d30b0091481c61010c219fc028,0x464509196460912e6996d85d654b4934503d438d30a0492071801440c21a0c12c6996d85d654b4934503d438d30a0092071811440c21a0c02c,0x4d22444986111925458520208b308ca2324a8711858486485121030320,0x4a866a12a6996d65d56142934913d038b34c0491481870040c21a2c1286996d65d56142934913d038b34c0091481870440c21a2c028,0x1915a6464912e69961b5d654b4934503d438d3012892070061440c21a3c12c69961b5d654b4934503d438d3002892070461440c21a3c02c,0xc889223088911911244611122188166195ca2d455030d38f4d148814969b10100308718693148166195ca2d455030d38f4d148810969b141003087186931081759960a2d455030d3ce4d14880c969b081007185106870c81759960a2d455030d3ce4d148808969b0c1007185106870881432c84b08894aeb32c16aa852069879c9a4886490d0408038c28833b8650baccb05aaa1481a61e72692211243418200e30a20cee114282591965112d5d85995542d349034e3cc44a0492001c60c214419ec12c5d85995542d349034e3cc44a0092011c60c214419ec02c,0x175951934915103ce34c2ca2481d9605103081006974c23108c22232baca8c9a292881e71a61651240ec0a20610200c1e40c2611884611119,0x4323088922234219611125844612204610c8c2224888c846584449611184890c8c2224888c803091851219145611a446111114242890a4a3108c2221c45064418504841660431090a242928c4230888691419106141210599090a242928c42308886801885159219146461155303088c882d4c2ed089a29207ac61a72850aa86592390332d840800398ed0a6061119105a5090a243088cc2a1a18a0a2091851219145611a44611111,0x310c4a3208c2a2208870621894641185444110e0031230d2c22a1884a51854641110443831094a30a8c8222088700189444a2584447509091221488846216e042109091221288446116e424244884801030e08289186961150c43128a42320888221ca104621a505b810c0c43128a42320888221aa104611a505b8310c4a2908c8222088680189616961918454214,0x8584291288921610a0040408,0x126198461111a6d96985d51943d349135058c38b24a2011c51020c01a9c1186d96985d51943d349135058c38b24a2001c51020c11a9c018,0x91861611652c329094421ca58652128843800c48c30a8ac2234a58652128843811852c329094421c00c0c1838a24618584554b0ca432209324618545611944469230c2a2b08ca223400c0e489186151944468442d2c3290c4a21c08c0885a58652189443801818912c2c2c32308a8628a10644184461816e48c30b08aa52185064412648c32888d2255861484591141811844ab0c2908b222810030312252189461150d0c50814]
private theorem g6c7_ok9 : verifyRange 28 312 g6c7_gt 387 g6c7_s9 = true := by decide +kernel
private def g6c7_s10 : List Nat := [0x91849611a230b23092c23418c118591849611a086123092c234848615124864510a0c61422c24308a92421410c123091851218446121116446165535123912d03cd317283247206142681006af0c41230a243088c24222c88c2caa6a247225a079a62e50448e40c286d0200d5e91851218446121110841288d303088c882d4914691188461111648a3488c4230888b00289146911844459865a5531544505ce3494962cf10c28704819b003086ab0451865a5531544505ce3494962cf10c28700819b043086ab00509141da1288d303088c882d284066118445b9422c203308c222dc336251184464416923030c0c882dc8a46615845474240c8830c0b7048191061816e01b1230c88a3230e0ed04342461448611184844596165154c448e45740f2cd30a2432061c5081006a30c4196165154c448e45740f2cd30a2422061c50c1006a30840910,0xc2ea2a99292c69681c798894210c8e28c184080359a565a446161255d851559348934b40e3cc44a0481c41460030869f049176145564d224d2d038f3112802071051810c21a7c024,0x6655846511224aa2308c2a22462165518544611121c40520,0x8b0d2230888b2911844458a28d22308887248551469118444383040450814,0x2551a44499761a5566482504912cf38d3144ca0476c2146003106bf0491761a5566482504912cf38d3144ca0076c2146043106bf0091092c22242a4861210a5c26965585084d245038a3cc34b6490c70461406c41aec108524309084ae134b2ac2842692281c51e61a5b248638030a0b620d76a486121090020320,0x24a3488c222244916911844448810,0x9186125226da61759950849344b40e3cd54c2832441c61420401b1c3206da61759950849344b40e3cd54c2822441c61430401b1c220,0x102890224c330bb2a2c99282279c61aaa459409028e008184db43658248330bb2a2c99282279c61aaa459401028e088184db436580489585121a54565185446595d81965134903d138d54c2ca2480c715a0840401b0c3184ac2890d2a2b28c2a232caec0cb289a481e89c6aa61651240438ad0620200d869585121a545651854464218,0x25519046151226d95985da54849345030f38d2ca2540470851060c014ac1206d95985da54849345030f38d2ca2540070851060c114ac020,0x1030ca231229332c34bac412aa45a652281e7186a8382d8c28020610da609232c34bac412aa45a652281e7186a8380d8c28220610da601222a1884611121,0x910a243128c0a30088925854886051804448810,0x21618a460612269b6575985084d228e4503cb34c5412451c61000c21b6c12069b6575985084d228e4503cb34c5402451c61010c21b6c020,0x9545111a446111224aa2888d2230889100409546111444691122430b490c2421c0902185a4861210e0080320,0x246118869519046651854479a6171d95944d24113ce54d30b0ca2481826c5101006e30c712308c434a8c823328c2a23ad30b8ecaca2692089e72a69858451240c1b6288080371a4611886951904665185447421c,0x64861118644890b0c0430c8a9222485860218645491120040220,0x252589461a12669b61759565425349140f38d30b04a1081c61400c21bac12469b61759565425349140f38d30b00a1081c61410c21bac024,0x405649181560152e6d961a5d558b4d245038f50d3032882470861440401bbc32c6d961a5d558b4d245038f50d3022882470c61440401bbc22c,0x246190460511044a9230c82302888225411410c2eca6b2a92262079c696a1408e31200a206136d0de609410c2eca6b2a92262079c696a1400e31208a206136d0de601429118586291216172194d655231140f38d2d404a1c6240685103086e70481488c2c314890b0b90ca6b2a9188a079c696a0050e3120b4288184373a91185862912100810c0cc23088b5262148862218405b85684303308c222d2984521188461016e4303308c222d2234246191960512a5d96074d620a4523103d534b3940da1896c20401441b7c3285d96074d620a4523103d534b39409a1896c30401441b7c22840c3288c20a3ac32ba6b0e42489881e7166aaa14d0a31220200610dae28e30cae9ac39092262079c59aaa853420c48a08018436b88383b421618a448585d94d65484913103ce3542ca047189005103086cf048185d94d65484913103ce3542ca007189045103086cf0080a20,0xc2eb28994aa481e71a62259233240e28818408037ba56141860612961759455348a40f38d3112c5248187103081006b714a185d65154d22903ce34c44b1092061c50c20401adc428,0x2461a48691184461210a4b0b230d223088c2421440428659186691858495230d243488c2230908521959145111918484824,0x18619185921848409230b2430908121259216121884448c30c8c2920c2420cd880e002002985411586191861210214008a2c88ac30c8c2c90c24204618646164864818484187001800950cc8335094b2c2ab28b9299489881e71a916190d0838a30408037f8650cb0aaca2e4a652262079c6a458443420e28c18200dfe11426519a8625125,0x8c8cc832c8c323120b52465a6461912d5d86565544cb4503cd39230a0492071800c21441c0c12c5d86565544cb4503cd39230a0092071810c21441c0c02c,0x59946219984889308c4333087126118866610e1430420490b0b0cac22c4984491998438c42a4c333087081838a0a4058961219594a50b0b122a48cac22c92161616246561161481442a4c3330868650188689142466610e490ab10b322c48cac22c2860621a245091998434828,0x920cc83120b7208549066418905b816c410a920cc83120b700d8815505591960152d69761959454b49140f39334c2832472060841410070b0cb1a5d86565152d24503ce4cd30a0891c81831050401c2c22c,0x98861118844894c2cc43088c4224409029859886111884488020,0x205141464618444a9a60a5d665455148f40e34c4c32c82421c66c5101007130ca1028a0a3230c22252d3052eb32a2a8a47a071a62611641218e336288080389a05141464618444a422869959761551345240f38d30a14b2481061c30810070f14a1a6565d85544d14903ce34c2842c92051870c20401c3c428,0x88861219844894c2c443090cc224429029858886121984488420,0x41564658156015326da6585d558c4d24503d438d2c724a2061440c20401c6c7306da6585d558c4d24503d438d2c624a2071440c20401c6c630,0x20a3230c0a308899105191860518444c86306da6585d65544934503ce34c24b2881c61440c20401c7c9306da6585d65544934503ce34c20b2891c61440c20401c7c830,0x1525759848b50d40c3ce4d121928100510309b6871872348c2c88c2224abacc2a4a45a86a061e72688e43253430200a20610e2e39224616446111255d66152522d435030f39344621929a1c10051030871748c2c88c2224a3122ac2eb245a899a81e718892290c9420610200e30e0e2922ac2eb245a899a81e718892210c9428610200e30e0e21228259a465112d,0x61759551349140f38d30b2892071851030810072761559751348b35038f44c0ca248085107181006fb0cb185565d44d22cd40e3d13022892031441c60401bec22c,0xb2aa1652692281e71a61238cc2e40a20610200e56295542d64d229140f38d3090471805c81440c21a6c1285542d64d229140f38d3090071815c81440c21a6c0284d4b482ca0a5ab2aa145a49a281e71a61230e42e2881840803218a555162d22934503ce34c2460472001440c2185c12855458b48a4d140f38d3091801c80451030861700a062c,0x2aa268a091e71a6163144ac40e288184080397a661a44651119,0x5955d44932ca40d3ce44c6192091c60401440c2166d28ac9225ab2ea2a9265167a069c8982b041220e30200610a4e2962cba8aa499459e81a722608c1048a38c08018429388589996125864645129,0x859565518548219144790aab1232888d0638894665105,0x129194461211a14232308f14a19085491220c70018,0xa5865614484921894439230c023028cc223a488419194461611624420c8ca230b08b00289585121894435250c4430a0b526218885b81684943110c282d298462116e4943110c282d20340a1818e246180460519844754b0cac2490c4a21ca58656124848870d951859254838f40d44c28b5d324114408601b6873f048070d951859254838f40d44c28b5d324014408605b6873f008050c52c32b0924312886a46180460519844740c8ca230b08b225148460212444681140323288c2c22a894521180849111a0323288c2c22a00a25618944354b0cac24488949256084821120481112924ac1090422401014618845211096425165525c76033ce40d44c2932c520424119a0073b0420a30c42290884b2128b2a92e3b019e7206a261499629021200cd0239d9461884521109002050c0c7041c,0x2c23088a222048445111024c4b292c2220c2000200a4951619546151152c23088a22204844468910b102dc18c02005846111444404414,0x84169919644888ca8c2a948c22234a496151164a424088f18552486251060c700140460420,0x432b2c8c2ca4ca256251891438324,0x29619584921894439222d2c32b09243128870a1880550918156091290323288c2c22ccaed28a86530b247a089a726598282412d8c3802043a78228caed28a86530b247a089a726598280412d8c3822043a7802895862510d4422908882214d28a92bb2b301a47a099c89a59460408a408d8c3803a58210d28a92bb2b301a47a099c89a59460400a408d8c3823a5801092862212565a5545d60d82523d04ce44d28b305048107180087470491969551758360948f41339134a2cc1402041c60421d1c0241430328,0x48c3088ccc30108d21218216251164943310c102dc92866218205b826c1c5051848c3088ccc30108cb0bacca8994a9e82261a72458c092d103802881843a98230c2eb32a2652a7a089869c9163004b440e08a20610ea600c256198460612961759951354a4113cc34e48b0491881c01440c21d0c12861759951354a4113cc34e48b0091881c11440c21d0c028,0x30caea2c996a9a8a071e62450ed1231028808018438ba02586461112d65759461354b3513d03923032872422061440401d5c32c65759461354b3513d03923022872432061440401d5c22c,0x1130a0425288c230108d22614084a5118460211a0861328cccb1288ea2612944611808469220cc43110b706308984a511846021194883308c422dc8984a51184602119086051c,0x9995261844488aa8c8a31308102405506441898418020,0x204ab0ac2cb0129525618586245884428228,0x40856118586021226d76586965154d244e40f34c2c80ca2470851060401d9c3206d76586965154d244e40f34c2c808a2470c51060401d9c220]
private theorem g6c7_ok10 : verifyRange 28 312 g6c7_gt 428 g6c7_s10 = true := by decide +kernel
private def g6c7_s11 : List Nat := [0x24618146651804499a6096575954d045234f38c50b2832071826c51010076b0c91230c0a3328c0224ad304b2bacaa682291a79c62859411038c1b62880803b5a46181466518044942242442810c2c3010911221408616180848842020430b0c04244d32c12b10ba682261eaa471aa1631428ed881840803b18a40d32c12b10ba682261eaa471aa1631420ed8a1840803b1884031024618146651804495a6195955c94d03d244d39430b2860c81c21440401d7c32469865655725340f49134e50c2ca1822070c51010075f0890624,0x128ac0c224894428210,0x1130c4a2928c0421c8194861844489b59769821365148b54d3cc40e2895030841c518100773108020c,0x1320cccb120951251924499b6955996172894d140d3d23942cc1831441c8081007770c91b6955996172894d140d3d23942cc1821441c80c1007770890628,0x815509180560912e6d961a5d558b4d148e40f50d3032882470861440401dec32c6d961a5d558b4d148e40f50d3022882470c61440401dec22c,0x24618446661808489230c223330c0424411034caec2aa16b2092271e6a66102b651220e30610200efe29034caec2aa16b2092271e6a661023651228e30610200efe210256181866112d6995d855458b49140e3cd4cc1482891071830810076f14b1a6576155162d245038f35330420a2451c60c20401dbc42c,0x86165d548b4cd45038f31425b28718308510101a6472342cb092c0425ac10baab249966a27a072860a49420e306134c8200f062963042eaac92659a89e81ca1821250a38c184d320803c188588586611884485759561321251140f38d30b04a6490071851030875b04810b0cc2310890aeb2ac26424a2281e71a616014c9208e30a20610eb68586611884484020,0x1350c5423c921644589441811c,0xacb0baca2691a8a079c616512a9038c206102036d0986894605180445595c559461348d4502cf38c2895481c218468304012fc21444a3028c0222a98462118505a9080ca43090b70cd098462118505a5128c0a30088aa1118205a9090b721858485b876c19a1088c102d284062516e508b088c102d23b42a61844621509085031454c3088c04214132bac2a89a069689079c918530a923823342060363c58210a986111808424265758551340d2d120f39230a6152470066840c16c78b54c3088c042120042251804455961651715340d44c48f2ce2952091c3184081004af0c50814,0xa844911849469222d4c3230c2422c00c2a61918625105,0x41230888d19618586a21848408318,0x1488924a34232bb0aa632469c89e810518592b28382284180db43cb8230232bb0aa632469c89e810518592b28380284182db43cb80308585121594655190444591185d551348e3513d030b2895881c60450c26801e4c11042c2890aca32a8c82222c88c2eaa89a471a89e8185944ac40e30028613408f2685851215946551904444010,0xd32c2eb0ea26aa48a079c69859449033628818408026fa96144462451d,0x10b0cca3128872985858665189443840c,0x1230d222488c0422ccb02a8aae424b2251c81e6985a6486d0830ed840803d18628918691124460211565815455721259128e40f34c2d32426841876c30401e8d230d222488c0422a10a191184460612664460851525634a44e40f30b4935c50c61da09b04013ac32464460851525634a44e40f30b4935c50861da0db04013ac22450c3288c04222c32428a88b246a251c7a0598ba648a08c3b400610f3e08830c90a2a22c91a89471e81662e99228030ed021843cf802020a2211818485128ca23040b5262184062216e05a1128ca23040b4a61184062116e44a3288c102d20342461808455961751515649128e4d03cd30b2090c61c40810079b0c51961751515649128e4d03cd30b2090861c40c10079b08505206166545d521244a3d034b38c4c90461070050c21e3c1206166545d521244a3d034b38c4c90061070450c21e3c020,0x14b0b0a3230d22234411585191869111a0c61492cca30928ea96191869111a42421420461150e14a30c28b0a1818434c2c32ea0e8247268b249668451e62a210d8a182009f64840430a586461a4446549092430908510459186911190c6041c,0x244b2928d2445865429442c88a242040430a246521924438518,0x25212265b6985d459521245340f34e28c2c11c62451020031ebc12065b6985d459521245340f34e28c2c01c62451020431ebc020,0x4b0c8c34888f096191869111e0870328c8c34888f34c14cac3aea208a479a7185a6a9029218c13620200f6618e34c14cac3aea208a479a7185a6a9029210c1b620200f6610e0a38a196415a646191296995d859529449140f34e3132c82431c6105081007ab0ca1a65761654a5124503cd38c4cb2090871841430401eac228,0x54cb490c44b090932995a8462611a508b430c42a0c08c2845a186215020060624,0x28618546411954479a6476175544d049138f34c2d62852481846c3081007bb1471430c2a3208caa23ad323b0baaa2682489c79a616b1421240c2b61840803dda861854641195447441c6985d95544d649044d3ce30b1c3289202185101007b70c71a61765551359241134f38c2c708a2480c61440401edc21c,0x32bb0aa84ac9227a071869699433440e1842880803dfa5a18146411256175595944894503cb38d31304a2060071440c21e9c1246175595944894503cb38d31300a2060471440c21e9c024,0x1088b4c3430ca224441146518446861944488520,0x915699191961912e6da6585d654b4d24503ce35430a1492071840c20401f1c52c6da6585d654b4d24503ce35430a1092071850c20401f1c42c,0x1230b243308c422449185921984621122188186565ca2d455241138f30d4c81496da107181003087cb148186565ca2d455241138f30d4c81096da147181003087cb1081210cc8312096b0b2eca852a5a482261c79a98243448028838c1843df8258c2cbb2a14a9692089871e6a6010d1208a20e30610f7e01624619946251296565d46154ca49044d38f3032c80891441c60401f0c3286565d46154ca49044d38f3022c80c91441c60401f0c228,0x4b2a242b28a4a30a88d125180843890892c2041060830858525198460210d,0x22a2b40a503240c122dc8a452111d6996175951cf49151340a3892cd3080461440c2007d30471a6585d65473d24544d028e24b34c2001851030811f4c01c,0x22618946021126d95da55651849345030f2ce34a2481021c61430401dcc210,0x80862511653028c0c443420b7022880862511553028c0c423420b7202189445401429231288f34c8ab30aa63a47a8896b9c81a61441218833610200fb618e34c8ab30aa63a47a8896b9c81a61441210833618200fb610e225180845596985941554d23d745038c34b2882411c61000c21f5c11465a61650555348f5d140e30d2ca209007184043087d70050814,0x1310c4a2908c2222c21844915846111808468014,0x9a46021884459010c4222ca54615190462151e1c50214,0x99062412665a60a5955d42513903cd2cc4d204810719b1400c21f9c12465a60a5955d42513903cd2cc4d200810719b1410c21f9c02442a30088d32c34b94aa83227ac7206966269120903b620028610fc608c32c34b94aa83227ac7206966269120103b620228610fc600c0c4881860512965a5d559850a44d3d038b313485209187101003087df14a1a6585955d42913903cd30b4d21092071850c20401f7c428,0x9946161894479242cca30b0c4a23c28e2485994616189447841c,0x34cb0b96b2aa2692281e71a6125103b630a20610200fdea995a2580960912d6586975952d44d24503cc38d24a0481c0185103087eb04b1961a5d654b51349140f30e3492802070461440c21fac02c,0x54c2d10c0c30109132bb0d10a2ab2682291871e69609253600a20e30610fde0902a61688606180848595d86945564d045230e3cd2002c92811441c60c21fcc0206985d955459341244d3ce3080cb289087185101007f30c81a6176555164d049134f38c2022ca2431c61440401fcc220,0x212180962512a6996d761655429349044d3ce3012c92061c01440c215ac1286996d761655429349044d3ce3002c92061c11440c215ac028,0x21a59156191326d961a5d558c4d244e40f3542c324a2021c61440401fec3306d961a5d558c4d244e40f3542c224a2031c61440401fec230,0x91866118844a9230cc23108950850d30cacba862a92682271e6943b658c4901842880803ff8e50d30cacba862a92682271e69433658e4901842880803ff8c5091965259186421316585d669550c4d235140f3812ca009207185103087f704c1961759a55431348d4503ce00b2812481c61440c21fdc030,0xcb0bacaa862692281e71a5b451240e30a206102010068496191316195975153134523d034e24b20a1441c60400c21f3c9306195975153134523d034e20b24a1441c60400c21f3c830,0x92aaca214564408108,0x5846111122c230888929450a6d95d45560842d32924503da1cc38d248603146040202c1086d95d45560842d32924503da1cc38d248603146001202c0080c40210,0x90852119446111166d96985d55934521cf41438b34c285248184083040203c714,0x8496691904479348c52328891211585861218444081200070890c8a30888911219146111124242928b0a3288850a2018824859115121914611112084081c,0xa5966918a451112669b6155d66494ca39148f40c3542c80431851c4002205c12469b6155d66494ca39148f40c3542c80031851c4042205c024,0x12b2c2c24cdb4c2cbb2aa84a472281e69899650640830e28408040d8648db4c2cbb2aa84a472281e69899650440830e28608040d84482946051904488528c0a320891004029460518516411221c810c2c8430b08d251559860858484484186da5991985542512d23d739034c4c52880c41c2040204c3186da5991985542512d23d739034c4c52880841c3040204c2181880524,0x48c3028c222349186051844469230a442908a2230108b043020c218546161459185111808458518,0x26918a46061266d86955d66494ce45048c3cd2d40ca107188085040208c3246d86955d66494ce45048c3cd2d408a1071880c5040208c224,0x85960612a65b69759560a4cf45240d38c50b0c62481c2040144209c32865b69759560a4cf45240d38c50b0862481c3040144209c22869b5d959560a4cf45239030d5052c62481070400c2207c52869b5d959560a4cf45239030d5042c62481470400c2207c428,0x202581862512e61a6566d55d42d14cd48f39004c20a0091440c21c620ac12c61a6566d55d42d14cd48f39000c20a0491440c21c620ac02c,0x1290c222888c2c214811652184461610a1821290c222888c2c2148516291224a430b08722912608c23c2214a61114491112047044294c222892222400e08483060a401842521484611144461610e1820708]
private theorem g6c7_ok11 : verifyRange 28 312 g6c7_gt 475 g6c7_s11 = true := by decide +kernel
private def g6c7_s12 : List Nat := [0x21619a46291266da6155d95894d241138f34c2d42831c418808504020cc3246da6155d95894d241138f34c2d42821c41880c504020cc224,0x20619a46125266da61755959325148e40f30d50b2831c4206142040208c3246da61755959325148e40f30d50b2821c4206143040208c224,0x42cb208c0c23c52465118a4489b5d66886191ca4893d045538c34b4d40c40861410080f108031c,0x206190862912269b5d86565084d22913d038c3552c90471051800c220fc12069b5d86565084d22913d038c3552c90071051810c220fc020,0x26918a44990cac8ab0c2c2421c192219591561858484282246996d66172554d24503cc38d2d42811c62001440c2210c1246996d66172554d24503cc38d2d42801c62011440c2210c024,0x21912a65b6955985ca4d03d244d30e50b1c62090c2040144211c7286d969755660a4cf49140d30e50b0c62091c214404020ec3286d969755660a4cf49140d30e50b0862091c314404020ec22869b65755660a4cf49140e30d50b1462091c40400c220dc52869b65755660a4cf49140e30d50b1062091c50400c220dc428,0x216199462512e6d96985955cb51345240e3cd30720a2460c2144040212c72c6d96985955cb51345240e3cd30620a2470c2144040212c62c,0x24258646091326996d755858c4d15123903c734a18b2480401440c2213c7306996d755858c4d15123903c634a1cb2480401440c2213c63069765855b58c4ce5114123c134a00b1c61442480c220bc13069765855b58c4ce5114123c034a04b1c61442480c220bc030,0x206581861912a6d969759855329244f40d38c50b0c91881c2144040207c3286d969759855329244f40d38c50b0891881c3144040207c228,0x216196461912a6996d66155d429048f44c38d4c72c91880401440c2211c728,0x99462512e69b6585975542d345240f34e3072882461440400c2216c72c69b6585975542d345240f34e3062882471440400c2216c62c6d865a59754b51345238f40d3032882421441c6040215c32c6d865a59754b51345238f40d3022882431441c6040215c22c,0x9496191326da61765558c4d441244f38d14a2c42481c60c2040213c5306da61765558c4d441244f38d10a2c52481c60c2040213c43065b5da55858c4d150f48e40734a18b0c2248040144217c73065b5da55858c4d150f48e40634a1cb0c2248040144217c630,0x1b69961759551349140f38d30b2892071851030810086365a5d86d558c4d439148f40d04a2c01c62480c214420bc13065a5d86d558c4d439148f40d00a2c11c62480c214420bc030,0x4cc32908514a26aaeb1689a61c81e93413618200a21240e332c10a6d0416ba8aa6b1491a81c7988b213019240a20e302036d10cec8416ba8aa6b1491a81c7988b013219240a20e302036d10cec042899652eb2a71a6248a078a108182032c36d1240e310c62842899652eb2a71a6248a078810a182032c36d1240e310c62042a5ae526b2879a82462270e10c192432c02036d0a210a63842a5ae526b2879a82462270c10e192432c02036d0a210a630424619444b4a5935545cb44c3ce40d4816801c61442480c2658200c12c48c32889694b26aa8ba261e7206a458008e30a212406132c100e0162c52a9aea2279881c91a58e30201240a232c061100e3962c52a9aea2279881c91a58c38201240a232c061100e31624618444a5655750a4d140f30e48d24b2181c60401440c21e1c92848c308894acaaea149a281e61c91a4164b038c0802881843c3a4618444a4828,0x1058429438c00620269c7984a28269060685048522cf1c214604300a10834c24e4d1415502572242ca0aa832a0a499415506541492a8a800ca8a7a7902141212c808a1851c010304e31334f252450071d008c2827261161412130800c0c0025a8004b4521d,0x58e49050a306084008698aa88a0bac79c9a44359649440e30a08610801879a72282aa2eb2690e6e7981649440e30a08610801871a7a282aa2eb2690e6e71809472884891852c20431004cc3566174505543ce1cad230c283000a48e5104a428c58408620099a62eb2282aa1e70c866a424618506001494c904a39441630a1021880129186a68a0aa879c399a44859050e28c10608021279a61caa88a09a43999e4859050e28c10608021271a61eaa88a09a43999c488544a4b1c82821460c100444d3095103ce4d2169d12842a25258e41410a3060802206984a889e72690b4e8544a502840a300096a0518004b44221]
private theorem g6c7_ok12 : verifyRange 28 312 g6c7_gt 525 g6c7_s12 = true := by decide +kernel

private theorem g6c7_all {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 312) (hN : Fintype.card V ≤ 28) :
    ∀ eid < 541, ∀ gb, g6c7_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE g.edges 0 0 0
      let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := by
  have h0 : ∀ eid < 0, ∀ gb, g6c7_gt.get eid = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := verifyRange_sound ctx hN 0 g6c7_s0 h0 g6c7_ok0
  have h2 := verifyRange_sound ctx hN 56 g6c7_s1 h1 g6c7_ok1
  have h3 := verifyRange_sound ctx hN 97 g6c7_s2 h2 g6c7_ok2
  have h4 := verifyRange_sound ctx hN 145 g6c7_s3 h3 g6c7_ok3
  have h5 := verifyRange_sound ctx hN 192 g6c7_s4 h4 g6c7_ok4
  have h6 := verifyRange_sound ctx hN 228 g6c7_s5 h5 g6c7_ok5
  have h7 := verifyRange_sound ctx hN 266 g6c7_s6 h6 g6c7_ok6
  have h8 := verifyRange_sound ctx hN 305 g6c7_s7 h7 g6c7_ok7
  have h9 := verifyRange_sound ctx hN 342 g6c7_s8 h8 g6c7_ok8
  have h10 := verifyRange_sound ctx hN 387 g6c7_s9 h9 g6c7_ok9
  have h11 := verifyRange_sound ctx hN 428 g6c7_s10 h10 g6c7_ok10
  have h12 := verifyRange_sound ctx hN 475 g6c7_s11 h11 g6c7_ok11
  have h13 := verifyRange_sound ctx hN 525 g6c7_s12 h12 g6c7_ok12
  exact h13

private def g6c9_gt : RT := open RT in
(n (n (n (l 0x1a6195db5155174d54dc49549945645245841641341c3db3de39a38f39f35d35435631d2cc2d729825921a1db19c15d11e0de09f05f0000920) (l 0x185db59955851a4d44dc49349d45e41541241f3d53d43d939639139a35735135731631c2db2d829925a21b1dc19d15d11e0de09f05f0000920) (l 0x185d955b51551c4d54dd49945645245e41641341a3d73d23df39839439a35635c31b3172d829925a21b1dc19d15d11e0de09f05f00008e0) (l 0xd3155164d749845345941441141a3d53d23db3963923933543152d62972572181d819915911a0da09b05b000471c)) (n (l 0x185d959655851a4d44db49549e45f41441241d3d53d33da39739139b35935135c31631c2d72d829925a21b1dc19d15d11e0de09f05f0000920) (l 0x40d14123d339435030f30d3122d12ce2d529429328d24e20f1d01921511130d409505500045d6) (l 0x1759955855751b4dc49449349e45d41641341a3d83d13da39939439f35b35135d31531c2d62d729825921a1db19c15d11e0de09f05f0000920) e) (n (l 0x114123d339435330f30d3152d02ce2d429229128d24e20920f1d01911521130d40950550000616) (l 0xa2185d955655651a4d44db49449945745245d41841e3da3d03df39c39339b35535c3163172d829925a21b1dc19d15d11e0de09f05f00048e0) (l 0x155194da49745645245841641341b3d43d23dc3953933983573543152d62972582191d919a15a11b0db09c05c000079d) e) (n (l 0x175985565154d749349945445a41241141b3d43d33dc39839d35934e3553162d729825921a1da19b15b11c0dc09d05d000081e) (l 0x1759855951c4dd49449645545245a41741341b3d83d43de39939339b35a3553162d729825921a1db19c15c11d0dd09e05e000085f) (l 0x185d959951b4d54da49549449d45345c41641541e3d73d13df39839439a35635c31b3172d829925a21b1dc19d15d11e0de09f05f00008e0) e)) (n (n (l 0x185975594d349545245a4124173d43d03d639439139a35935b31830d3132d428a24b2151d61971581190da09b05b00007dc) (l 0x175995575184d44db49c45345d41541141e3d53d43d839639239a35935235a3163172d829925a21b1db19c15c11d0dd09e05e000089f) (l 0x1551949a4564134114173d43d13d839639239b3553523573133182d32d42952562171d819915911a0da09b05b000079c) (l 0xc2512101c81cf18718e14614d10510c0c40cb08308a04204900800100004d2)) (n (l 0x175965155184d44d949549c45e41241d3d33d03d839739139a35935135b31a31531b2d62d729825921a1db19c15c11d0dd09e05e00008df) (l 0x60d859755a5195154d949c45245b41341241b3d73da39639139d35834f35331c2d42cc2952562171d819915a11b0dc09d05d000485e) (l 0x1759755951a4d54d44dd49e45645445b41841241c3d83d53df39939239a35635c31b3172d829925a21b1dc19d15d11e0de09f05f00008e0) e) (n (l 0x1961c59751551a4d849449945545345f41e3d33d23da39639039b35735035d31b3153172d62dd29c29825921a1db19c15d11e0de09f05f0000960) (l 0x81d44d54974564584163d23d03d739339039935435a31530d3182d12d22932542151d61971581190d909a05a000475b) (l 0x1961b5da59d5554d44da49b45345c4144124173d63d43de39939139f35835235731531c2d62d829925a21b1dc19d15d11e0de09f05f0000920) e) (n (l 0x185d655651a4d949549b45345741a3db39038f39835434f35931431031c2d52d12dd29329229625c2092171d819915a11b0dc09d05d000091e) (l 0x185d959a55b51d4d54d749649349c45a45445e41841441f3d93d53db39c34e3563172d829925a21b1dc19d15d11e0de09f05f00008a0) (l 0x185d959655a51b4d54dc49349d45545445f41841241e3d73d43da39639b3593573182d929a25b21c1dc19d15d11e0de09f05f00008a0) e)) (n (n (l 0x195d859755851a4d44db49549c45e41441241f3d53d33da39639139b35935135631c2cc2dd29729d25825921a1db19c15d11e0de09f05f0000960) (l 0x185da59755951551b4dc49449d45645245e4164154193d83d33df39a3933973583192da29b25b21c1dc19d15d11e0de09f05f00008a0) (l 0x185d959d55a51b4d44de49645545445941841341c3d73d23df39a39239c35535b3163172d829925a21b1dc19d15d11e0de09f05f00008e0) (l 0x1139034f3112ce2d028d28f24c2532522512101c81cf18718e14614d10510c0c40cb08308a0420490080010024514)) (n (l 0x175965184d54da49549449c45345d4144114193d83db39939539e35734f35b31a3162d729825921a1db19c15c11d0dd09e05e000089f) (l 0x1961a5955164d44d749549c45445e41241b3d73d33da39939139d35835035f31b31531c2d62dd29729825921a1db19c15d11e0de09f05f0000960) (l 0x1759855951a4d44db49c45545445841641341d3d73d23de39939239a3553563172d829925a21b1db19c15c11d0dd09e05e000085f) e) (n (l 0x1961a5d651551b4db4974544584154193d23dc39538f39d35235035e31331131a2d62d32dc2962972582191da19b15c11d0dd09e05e000091f) (l 0x195d859a5555164db49349b45445c41141d3d23de39439339835734f35a31931031c2d52d62972582191da19b15c11d0dd09e05e00008df) (l 0x175985155154d849a45941341241b3d33d13dd39739139c35635235931431a2d52d62972582191da19b15b11c0dc09d05d000085e) e) (n (l 0x165174d64974584114193d23da39439339c35134f35b3123103182d52d32d929529429a2552562171d919815a11b0db09c05c000089d) (l 0x185d959a55b51c4d54d749649349d45845445e41a41441f3d93d53d63973583192da29b25b21c1dc19d15d11e0de09f05f0000860) (l 0x1759855951a4db49449349c45545445d41641341e3d73d53d93983963573182d929a25a21b1db19c15c11d0dd09e05e000081f) e)) (n (n (l 0x185dc5975595194da49349b45545d41441e3d23d13df39539339a35635435b31831031d2d62dc29729825921a1db19c15d11e0de09f05f0000960) (l 0x134944554114163d23d739538f3983563503593143133112d22932542151d61971571180d809905900006da) (l 0x1655851b4dc49745445245941541241a3d63d33dd39739339935435a3183152d62972582191da19b15b11c0dc09d05d000081e) e) (n (l 0x165575184da49b4534524594144134183d73d939539239c35634f35430c2d52962572181d919a15a11b0db09c05c00007dd) (l 0x185d959a55b4d44dc49449645545445941741241d3d83de39b38f39f35a35335c31631d2d52d729825921a1db19c15d11e0de09f05f0000920) (l 0xd2d55164d849945345741441141a3d53d23db39639239335730d3142d52962572181d819915911a0da09b05b000475c) e) (n (l 0x1a65759755951b4d44da49549c45345245d41541441e3d63db39838f3963583182d72cc28d25921a1db19c15c11d0dd09e05e000089f) (l 0xc1975164d54d849a45b4124153d43d13d83963913993573503523192cc2d32942552161d719815911a0da09b05b000479c) (l 0x175955184d949a45445245b41441341c3d63d23dd3973933983553593153162d729825921a1da19b15b11c0dc09d05d000081e) e) (n (l 0x175985565184da49349945445b41541d3d23d13de39439339935735035c31a31531c2db2d62972582191da19b15c11d0dd09e05e00008df) (l 0x92144d54984564124114173d33d13d939439a35534e3573163122d32942552161d71981581190d909a05a000471b) (l 0x175985194da49549349b45545445c41641341d3d73d43d539834e3563172d829925921a1da19b15b11c0dc09d05d00007de) e)))

private def g6c9_s0 : List Nat := [0x4ac2828d28f0a3d08f128a4a2544146617a51e147a11e2514944a8228,0x23230a8c0a2828ca8f0a3c322ec436eb4cb0bacaa89268a079c69859448e30a20613c080fb800192e846461518145051951e147864485d6c86996175955124d140f38d30b2891c61440c270101f7800323230a8c0a32a3c28f0c8ba924046461518145051951e1478645d540a882a8cbc2af02ba0af0cb96919185460514146547864489292c88f34ad08e549116861861e2111210a092053034408903220c40e903a20f083baa8811206441881d207441e10775232b4b0a2c3443890f223c32a12116119185460514146547851e19121,0x4923123a48f14ac32e6449165219446121844448430,0x4223243c88f148c30e4c8446117911e291861c98424,0x811d0478a461872e75f79c6d869958b54e4d449140f5cd0cc248287182040144003c32c75f79c6d869958b54e4d449140f5cd08c248287183040144003c22c,0x2a21844648789861211a544330bc90f130c42e3410c2225951e011861e0472d,0x1961984658781861872a230acb0cc232c3c42f0c39512508496987a21e265808608731,0x24612444987861c99242922330b930f0c3930e4858865118486651911c65c69b3065d859540e4d94523d435d2891c878b0c2144040006dd182c43288c243328c88e32e34d9832ec2caa0726ca291ea1a59448e43ce8610a2020003658865118486651911c64b184c0f103c8832238c0f083bf2117445e1219946447196da70c5d854919064e4cd45258f51d78a1c82c1005103080177461b69c3176152464193933514963d42de28721d0401440c2005cb184c2f10bc8c230bc30e4a48c1197595e115865e457312c42910c443090cca32238d24819106207441e181981e107754883103a20f0c0cc0f083ba919599464478656455861c74730,0x151c45132104493123cd38a2d66851970c27196d8040007d348c522148948f30888a617011c961261c68754269344810624d48a30b3d440e59f65714379d70101b600137c60754269344810624d48a30b3d440e59e6571437dd70101b600137860323ac0e2a3ca0eb41916607141e5052505d9d580c8b3038a0f2829282e4e2c2587251c54594148470e0d617180c82a80c80e2a0ca02483b49151951c54715049075e1c269545318910848d30a2d43ce41705959f0c501e75c6d8002c15c1c269545318910848d30a2d43ce41701959f0c505e75c6d8002c05c00ab30b92c24c38cb2d01905501901c54194049076914c332892c3308928e121905501901c5419405d802aa2af30b930e4b08d32e81905501901c5419405d4320c80e2a0ca0228bb4a615191c951151e507596820530cca24b0cc224a3848c200a44611861e047011e6911d5532101d109224d50c3ca38b58465a6c56065c3040001d0c2c08a53092c3328cc221210e09515904647951c547541e507594d22148948f3088882911846187011e6911d4b22323ca8e429646197951e69525,0x5243308d10f243c4c224985e217a21e487898448210,0xa586911a21e487911e1211252c310bd10f243c88f0908900208186111925e587858644729,0x1352ca0b152cc0b082902e648196925965d4578596197354303020ca0f0a0cc0f083bf2811811e595851cb5e71d6cc65a34b55739359251044f60324720a18214404000ac32c79c75b31968d2d55ce4d64944113d80891c82860c51010002b08b0c34,0x14b0d2432c3cc42490c24234a586921961c92184862171a0861490a22f2c3cc42490c24308b8d10308186811811e16199461472d4082c43ca0f110c283083bd06588186811811e16199461472d4082c23ca0f108c283083bd2811485e0478586217851cb422c,0x10a8c0a3120ca8f0a3c322f4a056591855e057891e19725,0x25811206041981e50785061077a22432c3890f023c28e3adb8cacc344ae8a69207aaa14716698382e8829030018401b8238db8cacc344ae8a69207aaa14716698380e8829030218401b80389a461118a8629125,0x1111911e2918446187264ccb220c20f1329721052986617961e48784841812c420a530cc2f2c3c90f0908100582921111911e291844618725,0x9486497921e125861cb9290cc2f243c30b0c38706589486617921e185861c2822c,0x94864479986261844489e75b7086195d669551345240f34e3052c929f107183081000431481290c88f330c4c308890bceb6e10c32bacd2aa268a481e69c60859253e28e3061020008694864478986111885c84420,0x911e0619446187851cd9222c90f0c2ccc3090cb0e1411a10478616145861e087811cb8b34,0x26611184987861c8933088c24c3c30e44d900917845c987861c8930a930b0c293030c0bd3c40985498586149818605b9b202880c90ccc330892224238e92b8cc3292240e7aa8186ac7289baf96502006138d0a23cd8096445e6611186187215c661925244720f55030d58e51379d2ca6c100309c68510047788171986494911c83d540c3563944db74b29e0400c271a144011db202070230a30f330930f0c392a121411e6611184987861c88a30b2428c3ccc3308908e3a4504507988612126061816e230a88ba08f33088c30c39090382486487988612126061816d2c90c909223223ccc3308908e3a6484987911e66198446496585d250719159054f38d3132da70828510308101d6c03308c24c3ccc30c392b2c2e90e3128a882c7aa71a6264365bceb4e142881840800178921260450798861218605b4230c2424c3ccc30c39096489115921244644799866111d1c604c3a30f330c30e4a64864479986611192181d765148919058f30e54d4d469b28b04014475c0c27de012c823ccc24c3c30e42c0ebb242290c4a0b1e61ca9a9a8db4516f0200a23ae061008ed9010479984987861c84820820f308c2224c0c302f44915047845c987861c84a203242488908f330cc223a41061078606041911dd8820c20f0c0c083223bb00e84506507141e181911db5761b6464522074d53d640c34e50905c74a2da01e0c214400fc16c22832838a0f0c0c88edabb0db23229103a6a9eb2061a728480e3a516d02f0610a2007e4506507141e181911db406c222e823ccc30c390a587111e887991ca8222b30e443d10b310cc2e2c2940445661c887a216621985c484284b0a8c3a10f322d04308b8302509615187421e645a0861170200a0c20ca03228c883203baa5019146441901dd522bc88edabb0c8e3248b6a2681eb2a61c692402594e3400610a200760b62ec3238c922da89a07aca9871a490016538d0218428801d80d8d9010386484911211e66198447488ba30f330c30e4a4616517911e661984464918,0xa883a0926a1a71661e89441210628ccb0bac0800278691861e611291c75518448d09338731140f50b2986c80d92455d671a040007c328a4230c3a28e423cc22324946187251c187291d1472624a30c3928e0c3948e8a3930048258498751445870d1303283c8422c0a90ef418846071485141905da9a781303283c8422c0a90ef2c860961261d451161c3431090828208c0e290a282d4251e2072105207141dc81680c42420a0823038a428a0b48611151e2072105207141dc8068428a48b930ea288b0e1a4862241121c607241ca41921d844b0a8a24c3c4a22c38721812506141181c90729066077512830a08c0e4839483303ba84854946187251e485291c94960430a8a290c232894c33088a8a309604487181c9072906487610ca2908c30e423cc2232961461729842421c0d230c3cc225238e8691861e6111109514635310738f2d131048a5085d60c969875904071b00cc5308ca2430cc224a38aa141141c5814904941981df8948cb0f0a38b0e923928e429616145145c58525154210225232c3c28e2c3a48e4a39080408504607141c5212506487654b030a08a0e2c09283303bd1291961e1479214587251c8486442823038a0e2909283243b286282585161961c587261c2551463441c23932cf3114122940db21c79758969875904000bd0b0c2422c3a28e4b0930e1a298465150450479844947150a430a08c0e2839283243b32a332d8668e21c12459889e520a26290f2cb92eb8fb4c020004ef3205218504607141c941921d9551996c334710e0922cc44f2905131487165c975e7da6010002742823038a0e4a0c90ecae3205211605041041e6212605b4822c2c230b8b0e8a392c21a18a09211484581921e6212605b480812c28b0cb0e2c3930e1229862211946187251e6111954d0931ce11219044c3cb50a60565b5885c3689040001c4a0a2822438c0f2838a0f243b089614584617961c587090860530c242328c30e4a3cc222a298622119461879844650c28d230c3cc223a3880691861e61111,0x2461461e1479146187262302c43a90f283c2430c0bf1181621d487941e1218605f8a7c1091230a30f0a3c8a30c392a9819106207441e481181e1077e428b090c88f0c28ca324386864846561154456195915cc5090c88e328c90e4a387298591166619214921185c0800c48c28c3c8a30c3929181621d487941e1218605e88c2cac328ba30f328888848918518791461872548c28c3c8a30c393118595851879944484245303220a20f2408c0f083bca121911e18519464870d0c90530,0x230f443c4230888d1187a21e111845c68818,0x50c2c90d30f308ca223ca186617a61e611845c78a1c,0x4343208a08f328993ef3adb4e32c2ea98a2692c8a079c68a59448c40e206102000be2983ef3adb4e32c2ea98a2692c8a079c68859448c40e286102000be2182061861e447851489f79d6dc6576085535166923cc45038d14a2c91871030810005b1481f79d6dc6576085535166923cc45038d10a2c91871430810005b1080830,0x46064415106181981e107766d969d61459549744e4d03cc3492c528718811e0400c27dc018c5742303220a8830c0cc0f083b6bacb4db0a2caa4ba272681e61a49629438c408e0200613ef00c646064415106181981e1077515b08c0c882a20c303303c20eea4a46911461e447511e187256985165d56520d124e41334f31b2dc74a087146204040015c8c2c88b330c90f0c2c22e1a192118191054418606607841db4948d2228c3c88ea23c30e4ad30a2cbaaca412249c82669e6365bae1418e28c40808002b9181910544186061076d230b222ccc3243c30b08b849291a445187911d447861c94224,0x840c082820cc0f0a0c40f083bf12518146811821d087811d047851c54842c08b4b0d10f243c2c308b8512518146811821d087811d047851c54214]
private theorem g6c9_ok0 : verifyRange 32 440 g6c9_gt 0 g6c9_s0 = true := by decide +kernel
private def g6c9_s1 : List Nat := [0x2591990590716461918905c8c82cca3023c342208ca2e44438229194454478586691291c75090c882a20b10e243c443083bb14459986121911e511845c4441c4b222c8cc82b23b20f0c8c482e294454478586691291c75232cb2f323c32e629986211911e511a11c49108cc2f223ca234238904209986917911e511845e8471224412c8c8a2c43c3225ae34db0caeaa899662c72482239e68251240c20a00613ce80d609638d36c32baaa26598b1c92088e79a014490308282184f3a035805885459119105441951e107712303220a883283c303303c20ef4a445187421e447511e54584145457042a2c88c882a20ca8f083b89917511e1619a4474730,0x2243308b08f310c4232438d24614846111a61c6479846447262423088a42f4c38c8f10bc88e4c21210304486611611e621884648719,0x932c922923cccb132c48e6c491644791866918444c8c34,0x4986521521e66189864870a7dd71e6da6585d65544d24113c908e34c2ca2031c614404001dc9087dd71e6da6585d65544d24113c808e34c2ca2431c614404001dc808,0x312d30ca662a92c79c8a06a8b8e590d94184288080eb8fbc03da611611e6618844987192586466933154963ce4503575011cb21b28078308511d700730461308b08f330c4224c38c92c32334998aa4b1e72281aba800e590d940bc184288eb8039a611611e211885c987190061230b30f223c30e4a6606441121d1078606107723303220890e883c303083b904e044464816106111911e207752483220a882c83c303303c20efc6445187911d4479116205861ca4a742223240b083088c88f103ba9117611e6618846117191891230b30f223c30e4acb0d26aaeb2462889c81e6920b658e3105002881840378248cb0d26aaeb2462889c81e69203658e3105022881840378048949642199966613169961759551348c4503ce3452ca2481c61030810006714c1a6585d65544d231140f38d10b2892071850c2040019c430,0xc428c3c08e823c2a30c3ca8e4c1885187811d0478546187951c98424,0x4842843a88f108c10e34db8d0ccaeb2aa26724c2281679a60a51240e23e184f3a0800418a309085087511e211821c65b71a1995d65544ce4984502cf34c10a2481c57c309e741000834842843a88f108c10e3220c109182059418246247881dc48c0a102820c103020c40f083bd2087421d0478916205811c848702123040b283048c48f103b89097651e1a189460972d,0x50c2910a30f443a88f243c88e44a185221461e887511e487911c88220,0x26659046191991cd9d6c869c5d95563584524d440f38c0ca2c724219f7851010008b0cd1d6c869c5d95563584524d440f38c08a2c724319f7851010008b08d1030cca2ca3ccc3128c30e4265052078486181921de9310b102900b10f110c902fc485d8878886481885df827c19e0ca0a40f090c303243bca087911d447861499030940f04bc30e642922061281e097861cc84244c2e903c24308bc90ef25bc12408186651651e661894618721,0x20a324bc30f028c28e64995d0878516087911c78730,0x2161421e265925e087327dd79a65871b5d631551349140f38334b1c6289202144040024c3307dd79a65871b5d631551349140f38234b1c6289203144040024c230,0x129144464478186111861cc9e71b31d6995d85505134913d638d0ca2c92027c7185101000970cc0948a223223c0c3088c30e62f38d98eb4caec2a8289a489eb1c6845164901be38c28808004b929144464478186111861cc4230,0x38db4cb0b18aa8ba692281e71a41653e48e30a20610203ce80f691466658646647316da7186565d550c4d148d40f3852ca20910719e7430810009b14c1b69c6195975543134523503ce10b2882451c679d0c2040026c4304c82c83c323120cc8ee2db2c34bb8b2aa1a9229a079c6065944ba40438c28808004786e099059078646241991dc5b65869771655435245340f38c08b2897480c71851010008f4c82c83c48310bcc8ee2138264791961973569961b5d655435245340e3cc04b2892001c61440c2021c13469961b5d655435245340e3cc00b2892011c61440c2021c034,0x421d047821e647811ca8b42a08b4b0c90f042c08b330c42e3431410851916561921e0858116661845c58528210a322cac3243c10b022ccc308b89085042450818246081891e207752102320a083040c083103c20efc421d0478916205821e0472929d0848a103048c103123c40eea425d0878996161825e08735,0x48c3210d222843c88f530c10e349186421885d087911ea61821c68218,0x202324bc0a3008928e5ceb83b6c34b2ea16ca682291ea9a71829250c408fbc1840800538a58eb83b6c34b2ea16ca682291ea9a71821250c40afbc1840800538858a986421421e061861e0871d2102c43c20f110c303040bd0238a986421421e061861e0871d2102c23c20f108c303040bd2a619085087885e187821c7401c,0x930c842c43a10f030c30f0438d12616205887421e061861e0871e0460930c842c43a10f030c30f0438c92616105887421e061861e0871e24c3210b10e843c42f0c3c10e3200c1061925e06199462513175c6d86995d654c5124d140e3c734b2881891440c204002ac73075c6d86995d654c5124d140e3c634b2881c91440c204002ac630,0x48c3210d30e843c4c3043c88e449186421a61d087885e087911c88220,0x9595011925e05180461473a79f7196dd69760e5544d149640f14d2cc24420a1c60400c202cc53879f7196dd69760e5544d149640f10d2cc24520a1c60400c202cc438,0x106148460619846211861ca9d79c69b60a5976545524d140f38730d7cb189205101003080b71ca0830a423030cc23108c30e52ebce34db052cbb2a2a9268a079c3186be58e49028808018405b906148460619846211861ca4628,0xeb8db4c9cc2eb28aa692281e698594f1240e30a20610200176425d247825e2473971d69b6195973954d44523d024d2cc20a1441c60400c202bc93871d69b6195973954d44523d020d2cc24a1441c60400c202bc838,0x4611046187811cb823088230c3c08e5c416218581166612486117121c5852c430b022ccc2490c22e243890858461d447861e447296996cd60a5d55125914ce40f24c2c878719d701005103080bb24a08c3a88f0c3c88e52d32d9ac2eaa8b248a672079441859238ceb808028818405f9050cb46b6bb0a2ab2291c99e81439660c490080eb818428805f8e50cb46b6bb0a2ab2291c99e81431660e490080eb818428805f8c50911e461861cd5a6585db3565544914ce40f04c2ca7002481c61440c2028c134488f230c30e6ad32c2ed9ab2aa248a672078061653809240e30a20610146911e461861cd40346da6176565544d24503ce34530b2842481c60c2040027c5346da6176565544d24503ce34430b2852481c60c2040027c434,0x3c51c90423081030063514cb48a40e554014cf0883041491c10060ca41238d4d12d55002340a10a3828f003800e7a051e007001cf428baa8e62545c14725,0x69e49470639010a0803085a2818cb0aa89a4db4bac061800781461473d24a38d3c80831c51840405d030b45a5996155134807f5cf0003c0a30a39e9251c69e40418e28c20202c8185a2d2ecb0aa89a403f800781461473d58f10a8c002728546001392a8f000c00e6a8006007352a8e28394850729]
private theorem g6c9_ok1 : verifyRange 32 440 g6c9_gt 27 g6c9_s1 = true := by decide +kernel

private theorem g6c9_all {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 440) (hN : Fintype.card V ≤ 32) :
    ∀ eid < 51, ∀ gb, g6c9_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE g.edges 0 0 0
      let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := by
  have h0 : ∀ eid < 0, ∀ gb, g6c9_gt.get eid = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := verifyRange_sound ctx hN 0 g6c9_s0 h0 g6c9_ok0
  have h2 := verifyRange_sound ctx hN 27 g6c9_s1 h1 g6c9_ok1
  exact h2

private def g6c11_gt : RT := open RT in
(n (l 0x1759a5585194dd49445345b41541c3d63d03db39739139935835235c31a3123132d42952562171d819915a11b0dc09d05d000085e) (l 0xe2d529424a2532092121c81d118719014614f10510e0c40cd08308c04204b00a00100005d6) (l 0x154944534123d139535035430f3132ce2d72d62d529424a2532092121c81d118719014614f10510e0c40cd08308c04204b00a001002c618) e)

private def g6c11_s0 : List Nat := [0x2860b9182e18146064411106107441e190b7a48c2a30cb230c8a323223888f0c392a8619186591861d187911e19121,0x30a168285c2820a0800f0005ca0ecc8542c150b8002c000b41865418005b9c6430a168285c2820a0800f0005ca0eca8542c150b8002c000b41465418005c8c285a0a170a08282003c0017283b2b6c80012e140b0502d511000601194060077e400a002c2820a0c02f283b2a150b0542e000b0002c16141865418005b9c6442a160a85c0016000582a2828ca83000b936c88b200110606501011e540b811d54aa8c282aa3d20f0285ca8e6491155518505547a41e050b951cc9730308ab02c28200baa8f483c02f2a39928606145051851c1478005348085c0820208002803c1017000bf18114046047011c0078206007794130022c2820a0b02e80b800f0005c08acacaa00110606501011e540b811d550a882a30008003003a49550b65055416405807501e140b9505f8aa8aa8ec83c2832a39891915446011511d907601e141911d68aa2a88ea83c28972a85ca8abab981550b65055416405807501e140b9505d4aa8aa8ec83c2832a39880116505541601e011950604776328ac828322c23800f2a2a89845005d547641e141951cc543030a2828c28e0a3c0029a78c4a011caa499608801039418a62ccb6eae6b8a22d3000198050606501a11e0055530a36828db28aaa8b00e003a0a098aa4215105460010006007494aa2aa88303000a002aa39ea950b5542d9419505541601d4078502dc80245ca816aa05a042c00a803003c242ecab82950b5542d9419505541601d4078502de54a8aaa32a3aa8f0a0989191a445511911d44785058075a52a16aa85a242ca0ca82aa0a80f0a05b8a5455515001511e907541e144b5d5cc14a85aaa16ca0ca82aa0b00ea03c2816e2a545551951d5478504c5328250648e2cc3c52040400c725061c59769174d55b6400352a36aa8db28ac23b00e003a89845805c017951d5478504c543030a2828a303000c28e0a3a69001b8004001605c0174948f0c28a0a3000c28e0a3800e9a55441818005001551cf4028da80228baa8e725546d541545c1472d,0x800f02a5c2a3003a500055505517001e151b8002e0059505c9c4820a2000c0a3000c28f003a680018146001851e0074d2aa2aa3c0017000a095478002e001412aa2800aa8f000c00e7a400554780060073d2aa20a0aa8e283988141551c50731]
private theorem g6c11_ok0 : verifyRange 32 952 g6c11_gt 0 g6c11_s0 = true := by decide +kernel

private theorem g6c11_all {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 952) (hN : Fintype.card V ≤ 32) :
    ∀ eid < 3, ∀ gb, g6c11_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE g.edges 0 0 0
      let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := by
  have h0 : ∀ eid < 0, ∀ gb, g6c11_gt.get eid = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := verifyRange_sound ctx hN 0 g6c11_s0 h0 g6c11_ok0
  exact h1

private theorem g7_hr0 : ∃ gb, g7_gt.get 18 = some gb ∧ decodeGoal gb = g7RootGoal := by
  refine ⟨(g7_gt.get 18).getD 0, ?_, ?_⟩ <;> decide

private theorem g6c7_hrA : ∃ gb, g6c7_gt.get 539 = some gb ∧ decodeGoal gb = cycleRootA 7 3 := by
  refine ⟨(g6c7_gt.get 539).getD 0, ?_, ?_⟩ <;> decide

private theorem g6c7_hrB : ∃ gb, g6c7_gt.get 540 = some gb ∧ decodeGoal gb = cycleRootB 7 3 := by
  refine ⟨(g6c7_gt.get 540).getD 0, ?_, ?_⟩ <;> decide

private theorem g6c9_hrA : ∃ gb, g6c9_gt.get 49 = some gb ∧ decodeGoal gb = cycleRootA 9 3 := by
  refine ⟨(g6c9_gt.get 49).getD 0, ?_, ?_⟩ <;> decide

private theorem g6c9_hrB : ∃ gb, g6c9_gt.get 50 = some gb ∧ decodeGoal gb = cycleRootB 9 3 := by
  refine ⟨(g6c9_gt.get 50).getD 0, ?_, ?_⟩ <;> decide

private theorem g6c11_hrA : ∃ gb, g6c11_gt.get 1 = some gb ∧ decodeGoal gb = cycleRootA 11 3 := by
  refine ⟨(g6c11_gt.get 1).getD 0, ?_, ?_⟩ <;> decide

private theorem g6c11_hrB : ∃ gb, g6c11_gt.get 2 = some gb ∧ decodeGoal gb = cycleRootB 11 3 := by
  refine ⟨(g6c11_gt.get 2).getD 0, ?_, ?_⟩ <;> decide

theorem g7_ge_38 :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7) →
      32 ≤ Fintype.card V → Even (Fintype.card V) → 38 ≤ Fintype.card V := by
  intro V G _ _ hdeg hno hC7 _ heven
  have hctx : Context G 65912 := context_of_g7 hdeg hno
  have h37 : 37 ≤ Fintype.card V :=
    g7_card_ge_of_root hctx hC7 g7_hr0 (fun hN => g7_all hctx hN 18 (by omega))
  rcases heven with ⟨m, hm⟩; omega

theorem g6c7_ge_30 :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7) →
      Even (Fintype.card V) → 30 ≤ Fintype.card V := by
  intro V G _ _ hdeg hno hC7 heven
  have hctx : Context G 312 := context_of_g6c7 hdeg hno
  have hgt : 29 ≤ Fintype.card V :=
    g6c7_card_ge_of_roots hctx hC7 g6c7_hrA g6c7_hrB
      (fun hN => g6c7_all hctx hN 539 (by omega))
      (fun hN => g6c7_all hctx hN 540 (by omega))
  rcases heven with ⟨m, hm⟩; omega

theorem g6c7_ge_28 :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7) →
      Even (Fintype.card V) → 28 ≤ Fintype.card V :=
  fun V G _ _ hdeg hno hC7 heven => le_trans (by decide) (g6c7_ge_30 V G hdeg hno hC7 heven)

theorem g6c9_ge_34 :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 7 ∧ c.length ≠ 8) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 9) →
      24 ≤ Fintype.card V → Even (Fintype.card V) → 34 ≤ Fintype.card V := by
  intro V G _ _ hdeg hno hC9 _ heven
  have hctx : Context G 440 := context_of_g6c9 hdeg hno
  have h33 : 33 ≤ Fintype.card V :=
    g6c9_card_ge_of_roots hctx hC9 g6c9_hrA g6c9_hrB
      (fun hN => g6c9_all hctx hN 49 (by omega))
      (fun hN => g6c9_all hctx hN 50 (by omega))
  rcases heven with ⟨m, hm⟩; omega

theorem g6c11_ge_34 :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 7 ∧ c.length ≠ 8 ∧ c.length ≠ 9) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 11) →
      28 ≤ Fintype.card V → Even (Fintype.card V) → 34 ≤ Fintype.card V := by
  intro V G _ _ hdeg hno hC11 _ heven
  have hctx : Context G 952 := context_of_g6c11 hdeg hno
  have h33 : 33 ≤ Fintype.card V :=
    g6c11_card_ge_of_roots hctx hC11 g6c11_hrA g6c11_hrB
      (fun hN => g6c11_all hctx hN 1 (by omega))
      (fun hN => g6c11_all hctx hN 2 (by omega))
  rcases heven with ⟨m, hm⟩; omega

theorem h1_conj_28 :
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7) →
      32 ≤ Fintype.card V → Even (Fintype.card V) → 38 ≤ Fintype.card V) ∧
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7) →
      Even (Fintype.card V) → 28 ≤ Fintype.card V) ∧
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 7 ∧ c.length ≠ 8) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 9) →
      24 ≤ Fintype.card V → Even (Fintype.card V) → 34 ≤ Fintype.card V) ∧
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 7 ∧ c.length ≠ 8 ∧ c.length ≠ 9) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 11) →
      28 ≤ Fintype.card V → Even (Fintype.card V) → 34 ≤ Fintype.card V) :=
  ⟨g7_ge_38, g6c7_ge_28, g6c9_ge_34, g6c11_ge_34⟩

theorem h1_conj_30 :
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7) →
      32 ≤ Fintype.card V → Even (Fintype.card V) → 38 ≤ Fintype.card V) ∧
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7) →
      Even (Fintype.card V) → 30 ≤ Fintype.card V) ∧
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 7 ∧ c.length ≠ 8) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 9) →
      24 ≤ Fintype.card V → Even (Fintype.card V) → 34 ≤ Fintype.card V) ∧
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 7 ∧ c.length ≠ 8 ∧ c.length ≠ 9) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 11) →
      28 ≤ Fintype.card V → Even (Fintype.card V) → 34 ≤ Fintype.card V) :=
  ⟨g7_ge_38, g6c7_ge_30, g6c9_ge_34, g6c11_ge_34⟩

end H1Certs

end CubicCert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R6_H1_R1.H1 :=
  CubicCert.h1_conj_30
