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

section H2Certs

private def g5_gt : RT := open RT in
(n (n (n (n (l 0x1140f34e30d3102cc2d128d29324e24a25220f20e2141d21cb1d519318f1941501551111120d30940550000716) (l 0x1241141139335430f30d3132cf2ce2d429228e29625524d25721520f2161d01d71911921531140d50960570000758) (l 0x113503102ce2cd2d328e28c29124f24c25220f20e2141d21cd1d318f1901511120d30940540000655) e) (n (l 0x1039034f35130d3112cf2ce2d329228f29425224e25521320c2101d41871911521130d40950550000696) (l 0xf39135034f3523103132ce2cc2d429128e29625224f2552142102171d51d11d31921961531541150d60970570000798) (l 0x134523d139234e35430d3132d02cc2d429028f29525024e25721620f2151d11d61921931541150d60970570000758) e) (n (l 0x113d239038f35530d3132d02cc2d329228d29625425124e2141c81d018f1931511551121140d50960560000717) (l 0x114123d339535231030d3142cf2cd2d629128e29024e25120f2141d31d21931541150d50960560000697) (l 0x133d439535034e35431030f3122d12d02d529128f29725624e2522161c81d31911931521541150d60970570000758) e) (n (l 0x1039135230f2cd2cc2d128e28c28f2101c91d018d18f14e1481090d10920520000553) (l 0x918f3913503523132ce2cc2d028f28c29124e20d2091cf1901511120d20930530004554) e e)) (n (n (l 0xf39135034e35231030f3142ce2d329128f29525224b2562132102141d11d21931541150d509605600006d7) (l 0x1141239234f35130f30e3152d02cd2d429328f29625324e2542102111d21931541150d50960560000697) (l 0x1334e35030f30e3122d02cd2d429128e29525124f25220f2141d31d01911521130d40950550000656) e) (n (l 0x1441139134f35230f30e3122d02cd2d529328e29625324f2552142101d11921531140d50960560000697) (l 0x143d03d039634e3523113132d12cd2d329228e29725524c25220f2111d01d51931961541541150d60970570000758) (l 0x103d039234e35430f30d3132d12ce2d629128f2952532522552142101d11921531140d50960560000697) e) (n (l 0xf39135230f30d3112d02ce2d528d29624e24a25321020f2141d21d01d41911931521561151130d40950560000757) (l 0x103d139335131030d3142ce2cd2d529228f28f24e2522102111d21931531140d40950550000616) (l 0x1134f3122cc2ce28d28c29024e24b25020f20d1ce18f1501110d10920520000513) e) (n (l 0x133d03d438f39435035630d3122d12d02d529128e29725224c2532151c81d31911961521541150d60970570000758) (l 0x1039135034f35230f3142d12ce2d528e28c29425324f2562122102171d31d11d21931461551141160d50d609705700007d8) e e)) (n (n (l 0x1245039034f35130d3132ce2cc2d528f28e29425324f2562122102141d11d21931541150d509605600006d7) (l 0x113d539038f3933513503543123103162d22cf2d72942932912522131d41951551160d60970570000698) (l 0x113d03d338f39435035730e30d3152d22d02d62922912952542562132111d21931541150d609705700006d8) e) (n (l 0x1348e35030f30e3112cf2cd2d229028d29425324e25621520f2141d01d51911961511521130d40950560000717) (l 0x1551441141639734e35330f3132d22cd2d228f28e29525124c24f2161c81d31901921511541150d60970570000758) (l 0x1241141134e35230f30e3152cf2cd2d429328e29625324f2542102111d21931541150d50960560000697) e) (n (l 0x114153d039234e35330d3162ce2d228f28b29425124c25020f2121d11d41931931541150d509605600006d7) (l 0x1338f39235034f35431030e3152d12cf2d72962912912502532122141d21d61951931541150d60970570000718) (l 0x113d039235330e30d3102cf2cd2d529428e29225125421320f1d01911521130d40950550000616) e) (n (l 0x1139434f34e35231030f3152d02ce2d329128f2962532522542102111d21931541150d50960560000697) (l 0x124103d139234e35330d3142d12cc2d528f28e28f2532141c81d11901891521130d40950550000656) e e)) (n (n (l 0xf39034f35131030e3122d12cd2d629228e29425324f2552142102171d51d11d31921961531541150d60970570000798) (l 0xf3902ce28c28b28f24d24b24c20d1cd18c18714810e0cf0900500000491) (l 0xd30e2cf28c24b24a25020d20a20f1ce1cb18c14d10e0cf0900500000491) e) (n (l 0xf38f35030e3112cd2cc2d229028d29425324e25221120f1d01911521130d309405400005d5) (l 0x91553d638f39235034e35331030f3142d12d329228b2912542092111d01d21931541150d50960560004697) (l 0xe34e3102cc2d128d28b29224f24c24f20d20e1cf1901501110d10920520000513) e) (n (l 0x124544153d638e35130d3132cf2cd2d329028c29725425225020e2111cf1d31921961551541150d60970570000758) (l 0x114103d438f39535234f35631230e3172d32d12d029324a2522112151d41d31941551160d609705700006d8) (l 0x71491080c40c708308604204500400100002ca) e) (n (l 0x1234e35130f30e3142cf2cd2d329028e29525024f2512102131d21d11921531140d40950550000656) (l 0x123d339038f3943513503553103162d12cf2d329229129725424c2522131d41951551160d609705700006d8) e e))) (n (n (n (l 0xe35030f30d3112cd2d228f28e29325024e25421220b2151d31cf1d11901941511521130d409505500006d6) (l 0x123d035330e30d3102cf2ce2d429128e29525124d25320f2141d21d01911521130d40950550000656) (l 0x113d239134e3533103122d02cf2d428d28c29525024e25621320f2151d41d11921531140d509605600006d7) e) (n (l 0xf39134e35131030f3142d02ce2d329228f29525224d2562132102151d41d11921531140d509605600006d7) (l 0x1139038f39234f35531030d3172d32cf2d62942902932522512542112161d51d21931541150d60970570000718) (l 0x113d339335034f35431030e3122d12ce2d629229029725524f2552112141d21d31941551160d60970570000718) e) (n (l 0x114133d339035430d3122ce2cc2d228f28d29625525125020e2121d11d418f1931541150d509605600006d7) (l 0x1538f39235034f35331130f3142d02d629128e29725224b2512102141d21d51931961531541150d60970570000758) (l 0x124544103d339334f35230f30e3152d12cd2d729628e2912502552142121d31941551160d609705700006d8) e) (n (l 0x1141039135230f30d3132d328f28e29424f24b25520e20d2161d21cb1d51901961511541121130d40950560000757) (l 0xe34f3102d128c28b28f24e24b24d20d1cc1c818e14f1100d009105100004d2) e e)) (n (n (l 0xf39135034e35231030f3142ce2d329128f29525224b2562132102151d41d11921531140d509605600006d7) (l 0xf38e34f3112cd2cc2d229028c29325024d24e2111c81cf1901511120d20930530000594) (l 0x1141039234f34e35530f3122d12cc2d429328e29625324f2542102111d21931541150d50960560000697) e) (n (l 0xf39035130e2d028c28b29124d24b25220f20c20d1c718e14f1100d10920520000553) (l 0x134564103d239134e35430f30d3152cf2ce2d429229725324a2522102151d11d31941551160d60970570000718) (l 0x113d03d239235030d3142ce2cc2d329128d29525324e24f2101d11921531140d40950550000616) e) (n (l 0x1039034f35430d3132cf2ce2d229128f29525124c25621220e2111d01d31921951541531140d50960560000717) (l 0x1438f39630d3102cf2cd2d329128d29425024c2552122112111d01d218e19614f1531121150d30d40950560000757) (l 0x1245341439434f35530f30e3122d02cd2d329128f29725624e2512102161d51d21931541150d60970570000718) e) (n (l 0x133d339039434e35531030f3122d12d02d629128d29725224f2542112151d21d31941551160d60970570000718) (l 0x1239038f39434f35531030d3172d12cf2d62932902942522512512131c81d61921951531541150d60970570000758) e e)) (n (n (l 0x1039135034f35430f30e3122d12ce2d529228f2962532502532112121d31941541150d50960560000697) (l 0xf35330e30d3112cf2ce2d229028e29425024d25221120f1d01911521130d309405400005d5) (l 0x1338f39135034f35431230f3152d02ce2d62922912942532502111d21931541150d50960560000657) e) (n (l 0x1348f39135034f35531030e3122d12ce2d429328f2972562502542112161d51d21931541150d60970570000718) (l 0x123d539634e35131030d3132d12d329028e29424f24b25020f2121d11d41921931541150d509605600006d7) (l 0x103d039234e35330f30d3142d12ce2d529128f2902522092111d21931531140d40950550000616) e) (n (l 0x1441139134f35030f30e3172cd2d329228f29525224b25621320e2131d01d21911951541561141150d60970570000798) (l 0x103cf39434e35231130e3152d12cd2d629329028f2532092111d01d41921951521531140d509605600006d7) (l 0xf39034e35230d3132cf2cc2d429128e29125024f2101d11921521130d30940540000595) e) (n (l 0xf3102cd2cc2d128e28d29324e24c25220f20d2101ce1d219118f1501110d209305300005d4) (l 0x144964524133d438f39534e35331130d3172d02cf2d02912552092131d21ca1941551160d609705700006d8) e e)) (n (n (l 0xe35030d3102cf2ce2d128f28d29325224e25421220c2151d31cf1d11901941511521130d409505500006d6) (l 0xb28e24c20a20920d1cb1c91cd18c18a14b10c0cd08e04e000040f) (l 0xc2cd28e24b24a24f20c20a20d1ce18718b14c10d0ce08f04f0000450) e) (n (l 0x114153d639035730d3142d22d329228c29425324d25520e20b2161d11cf1cf18e1921501531111170d40d509605700007d8) (l 0x103d139335131030d3142cf2cd2d529228e28f24e2522102111d21931531140d40950550000616) (l 0x114133d039235230e3142ce2cd2d528f28c29625124d25020f2141d11d51931921531140d509605600006d7) e) (n (l 0x114133d539035430d3122ce2cc2d228f28d29625325125020e2121d11d418f1931541150d509605600006d7) (l 0x124113d339234f34e35431130e3162d52d02cf29324a2512102121d31941541150d50960560000657) (l 0x91c918818814714b14a1491080c40c7083086042045004001001430c) e) (n (l 0x1239038f39434f35531030d3132d12cf2d62912902922532092121d11d31941541150d50960560000697) (l 0x114113d238f39334f35530e3142d02cc2d629228d2902532092141d11d21931541150d50960560000697) e e))) (n (n (n (l 0x1244e35030f30d3132cd2d428f28e29525024e25321120f2141d21d01d619518b1961511521130d40950560000757) (l 0x1341141439535330d3142cf2cc2d528f28e29625124d25621220f2171d21ce1d21911971501531140d50960570000798) (l 0x103cf35130e30d3142ce2d129028b29325224d25521220e2131cf1d51941901511120d30940550000696) e) (n (l 0x164503d238f39235035430f3172cd2cc2d329129029525324e2522112151d41d31941551160d60970570000718) (l 0x134124113d139234e35430f30d3162d32ce2d729528f2912502552142121d31941551160d609705700006d8) (l 0x124554123d039334f34e35630e3132d12cc2d729428f2912502542122131d41951551160d609705700006d8) e) (n (l 0x103cf39734e35231130d3142d12ce2d429329229625525025220f2111d01d51931961531541150d60970570000758) (l 0x114163d039434e35331230e3152d22cd2d729128f29024f2522112141d31d51931941551160d60970570000718) (l 0x114123d239134f35330e30d3142d02ce2d629528f2932502512121d31941541150d50960560000657) e) (n (l 0x1239335330f30e3142cf2cd2d129028f29525024e25621120d2121d01d41911951521531140d50960560000717) (l 0x1141239234f35430f30e3132d12cf2d529028d29625324e2502121d11d41931881541150d509605600006d7) e e)) (n (n (l 0x715034e35130f30d3132cf2ce2d229128e29525224f2542132102101d41871911521130d40950550004696) (l 0x124523d139335331030e3142d02cf2d528f28e29725024d25621420d2151d11d61921931541150d60970570000758) (l 0x1141039334f34e35530f3122d12cf2d429228e29625324c2542102111d21931541150d50960560000697) e) (n (l 0xe34f3102cc28d24b24a25020e20a2111cf1cb1cc18d14e10f0d00910510000512) (l 0x1239434e35030f30d3112cf2d129028e29525324b25220f2131d01d11921531140d40950550000656) (l 0x113d03d030e30d3112cd2d328e28b29425224d25521220e2141cf1d31901911521130d40950550000696) e) (n (l 0x1441341139134f35330d3172cf2ce2d429228c29525224f25621520e2121d11d61901931541150d60970570000758) (l 0x1334e35230f30e3112d02ce2d428f28d29625525025020f2131d21d41921951511561111130d40950560000717) (l 0x124114133d339134e35530f30d3142d22ce2d729628f2942502562152111d21931541150d609705700006d8) e) (n (l 0x1341241239435430f30e3162cf2cd2d529128f29725124d25521320e2171d01d61911921531140d50960570000758) (l 0x144514123d239434e35530f30d3162d02ce2d729328f2902532092121d11d51931941551160d60970570000718) e e)) (n (n (l 0xd30d2ce28c29024b24a24f20e20b2111cf1cc1cd18e14f1100d00910510000512) (l 0x1341139534f34e35131030f3142d22cf2d629228e2942532502111d21931541150d50960560000657) (l 0x143d03d239139039535134f3563133103172d32d22d129424a2522131d41951551160d60970570000698) e) (n (l 0x1349039034f35130f30e3122d12cd2d529328f29625424e2502141c81d51911921531140d509605600006d7) (l 0x144153d638f39235134e3533123132d12cf2d729028c2912502542122131d41951551160d609705700006d8) (l 0x1245238f39435034e35631030f3152d32cf2d72932902942512552112121d31941551160d609705700006d8) e) (n (l 0x123d239039435034f35630e3132d12d02d529128f29725324c2542151c81d31921941511551160d60970570000758) (l 0x123d239334e35131030e3142d02cd2d629528f29024f2532112141d11d21931541150d50960560000697) (l 0x124113d339434f34e35131030e3162d52cf2d32922902512121d31941541150d50960560000617) e) (n (l 0x1239039334f34e35631030f3142d12cf2d52912902972542532522151c81d61911971521531140d50960570000758) (l 0x124113d034e3523112ce2cc2d328f28c28d24e20f1d11901871481090d20930530000594) e e)) (n (n (l 0x1544f39234e35131030e3122d02cf2d429328f29625325025721420d2121d11d61951931541150d60970570000758) (l 0x1349039134e35131030f3122ce2d328d29424f24b25520f20a2161d41d01d71951911961521571131140d509605700007d8) (l 0x1139035030f30e3132cf2cd2d229128d29425224f25621520e2141d01d51911931521531140d50960560000717) e) (n (l 0xf38e35430d3112d02cc2d229028d29325225125621520f2111ce1d018f1941521551131160d30d40950560000757) (l 0x1245641435030e3142cf2cc2d328e28d29524f24e25720d2131d11c81d619218f1941511551101150d20d70930960570000818) (l 0x134153d139234e35630e3122cf2cc2d429028d29124f2512102141d31d21931541150d50960560000697) e) (n (l 0x124113d439535030e30d3122cf2cd2d629329128f24e2512102131d21d31941541150d50960560000697) (l 0x134133d638f39235134f35531130e3172d42d02d229424a2512102151d21d31941551160d609705700006d8) e e) (n (l 0x1239038f39334f35431030d3152d12cf2d62912902922512522131d31941541150d50960560000657) (l 0x1445244f35330d3122ce2cd2d329028e29624f24e25521020f2151d41cc1d71961901931521571111140d509605700007d8) e e))) (n (n (n (l 0x1244f39034e35130d3122ce2d328f28c29425024f2552132102161d41cb1d51911921531140d50960560000717) (l 0x143d339335035431030e3162cf2cd2d529129029725124e25521220f2121d11d61921931541150d60970570000758) (l 0x113d239135034e35431030f3152d32ce2d629228f2972532502572142161d51d11921531140d50960570000718) e) (n (l 0x123d339235034e35331030f3142d12ce2d729429029625524f2552112161d11d21931541150d60970570000718) (l 0x1341239138f35130d3142cc2d028f28b29525224d24f20e2141d31d01911521130d40950550000656) (l 0xe34f3102cc2d128b28f24d24a25220e20c2101cd1ce18f1501110d10920520000553) e) (n (l 0x124143d13d039634e35331130d3142d32ce2d729529228f2552092111d01d31921941551160d60970570000718) (l 0x134554123d439134f34e35631230e3172d32d02cf29424a2512102131d21d41951551160d609705700006d8) (l 0x124534133d139039434f34e35531230f3172d62d02d429524a2512121d31941551160d60970570000698) e) (n (l 0x1341038f39434e35430f3152cc2d229128f29725224b25621120d2111d01d51921961531571131140d50960570000798) (l 0x1551039134e35131030f3122cf2d328f29424d24a25520e20b2161d21d01d71931911921531051160d50d70940960570000818) e e)) (n (n (l 0x1141239038f39334f35431130f3152d02cd2d62932912972542522522161d51c81931541150d60970570000718) (l 0x123d339335034f35631030e3142d12d02d529128f29725424e2522112151d21d31941551160d60970570000718) (l 0x1039134f35230f30e3162ce2cd2d429328f2952532522512102141d11d51901921531140d509605600006d7) e) (n (l 0xf39135034e35231030f3152ce2d429128f29625325025721420b2151d11d31921961521571131140d50960570000798) (l 0x103d338f39535630d3122d12cc2d329029425124a25421220d2111cf1d219019514e1531140d50960560000717) (l 0x1034f34e35230e3132cf2cc2d429128e29525124f2522102131d01d11921531140d40950550000656) e) (n (l 0x113d139039434e35631030f3132d22d02d529228d29725324f2522112151d41d31941551160d60970570000718) (l 0x133d03d434e35131030e3132d12cd2d629228e2972552522522112151cf1d41901971561531140d50960570000758) (l 0x114113d238f39335034e35631430f3172d52d02d42922952532512121d31941551160d60970570000698) e) (n (l 0x123d239039534e35431030f3132d12d02d729128f29625324d2542112161d51d21931541150d60970570000718) (l 0x134514123d239334e35530f30d3172d02ce2d629428f2902542092121d11d61951931541150d60970570000718) e e)) (n (n (l 0x1140e30d30f2cd2d128e28b29024f24c25321220d2141d21ce1d519318f1941501551111120d30940550000716) (l 0xf38e34f3112cd2cc2d229028c29325024d24e20f1d01911511120d20930530000554) (l 0xf39034d3112ce2cc2d228f28c29325125024d20e1cf1901511120d20930530000554) e) (n (l 0x124533d339039435034f35431130e3162d22d02d729528f2912552092121d31941551160d609705700006d8) (l 0x154543d738f39235034f3533103132d22ce2d629128c2902542092121d11d61951931541150d60970570000718) (l 0x133d03d439138f3953513503563123103172d22d12d329424a2522131d41951551160d60970570000698) e) (n (l 0x113d139039435034f35530e3132d22d02d629228c29725324f2522112141d31d41951551160d60970570000718) (l 0x1538f39235134f35631030f3172d02ce2d42932912912502532122141d21d61951941531150d60970570000718) (l 0x818e34f3102cd28c28b29124e24b24c20d1ce18f14f1100d00910510004492) e) (n (l 0x1238f39535034e35431030f3132d12cf2d72912902962532522542112161d51d21931541150d60970570000718) (l 0x1141234f34e35530e3132d02ce2d429228c29325124f25621420f2151d01d11921531140d509605600006d7) e e)) (n (n (l 0x1641241139134f35330d3132cf2ce2d429228e29525424f25721520c2111d01d71961921531140d50960570000758) (l 0x1039135034f35231130e3132ce2d428f28b29525224f2562142102171d51d11d31921961531541150d60970570000798) (l 0x114133d138f35230e30d3152cd2d229028b29625424e25020f2141d11d31921931541150d509605600006d7) e) (n (l 0x103cf39434e35231130d3132d12ce2d529329229725625025220f2111d01d41931961551541150d60970570000758) (l 0x124143d139335030e30d3152d12cd2d629228f28e2532092101cf1d21911951541531140d509605600006d7) (l 0x124554113d339334f35430f30e3162d02cd2d729228e2912502542122131d41951551160d609705700006d8) e) (n (l 0x103d139235330e2cd2cc2d128f28c29020920f1cd1d018e1891511120d20930530000594) (l 0x124123d538f39335134e35431130f3172d62d02d12902942532522131d41951551160d60970570000698) e e) (n (l 0xf38e30f2d028c28b29124d24b25220d20c2101cd1ce18f1501110d10920520000553) (l 0x123d239039334e35531030f3132d12cf2d429129029625424d2572152112121d61871931541150d60970570000758) e e))))

private def g5_s0 : List Nat := [0x118112061815a1442908a2220a4946111111242c48c22204198612192056850010c3110a922908869891844404110,0x2303220cc82b49986261488458ca8c8a20408a194191041801409608c0c883320aca2218085021195544d21913ce30d2d024a207141103080000c1185544d21913ce30d2d024a207140103081000c018,0x22212486191584419110c322b088321814605780040421230cca292884a4616485491120a43220af06209185921524444508,0x1181860579442a3030c0af08b84946111195944d254640c3ce34b2894481c10851030000b0461651349519030f38d2ca2512070021440c1002c018,0x118191066415e2303220cc82bc12e222140860211d55649350740f38d44b28c2090441460030800f047155924d41d03ce3512ca3082401051810c2003c01c,0x8c0c883040cc82bc88860214086211192303320c883040af22218085021884464018,0x2aa0e92689e71a61681441230a188b0408000ba52544961251d,0x24c24b0cc43490c2421c4984961988692184843800c,0x186148862210a2443220c4421c284115189461111d,0x10c0cc83220af22619986211215945524c840f38d44b30a243187085101000230c8165154932103ce3512cc2890861c3144040008c220,0x4242490b2224888b212124859112444580142242490c2421a12230679c4985946903a0288aa890202c9804e28611212486121090d11823ce24c2ca3481d01444d4481016540274902490c2421a284112124861210d4cc2430b2433088c89218484911988459444518f40c28b24834e1c30814c44970165401f0450490c242488cc422aa2228c7a061459241a70e184026224b82b2a00f8921848491198845401445408f18e30b24a3502031c54844d65410001308510c0a303108a8a2a0c79c81859251a40e18498a224a82000368a878c11c61649481a40638a9a422a0800038a109a82181460621151428a890c2421a18c09214486121094cc2c90cc223224861218885911161243090c442c888b0028248512184843514c33c638c2c928d408087545484594040005d50c1242890c2421a8a631e7206164946903841a828892a08000da8188a619e31c6164946a040438a908b2aa0200026248512184843514cf18338c2c929034808715548450100007543114cf18338c2c929034808715448454100007503050c43028c0c4229a46062114d428a890c242129985921984464218,0x22830a0ad121188441825822830a0aca111444444330811145198408500292348892221a64849219a05683308084185246911244434110,0x88962218844694a8c8a20408c2941910418018,0x8105041850569559349444f38c40d2ca1882471421035c1000330961020a0830a0aca1254986921195544d21913cc38d2d028920714110308000bc1185544d21913cc38d2d028920714010308100bc018,0x121144461111e5d551358734f40c2ce49124a20218510304000cc21c,0x116599464511e42c2310b242528891115858592112184001c,0x14c8a4830a0ad2ab26922a2031e71a61649440e0842881ae0007e0ac29914906141595564d24544063ce34c2c92881c00851035c100fd4c8a4830a0ac80b09545151414605119,0x8c0c902ca0c302bc888612144862510d43028c0c902ca0af2221848512189443400c,0x1132c4230889121558486661884448420,0x11615485121988459242a2c2890cc422c40a24854585521988458714,0x1148ca22888c2223cb283a68a4a9e59c61a51280440a308b8608002784388a4651144461111d,0x2591a1464512145392c8d0a322890a29c0262591a14645121446454863d04472cc24a3483814c20c4580554014c1184b23428c8a24288c8a90c7a088e598494690700984188b02aa8029a591a14645121446401848c2528c2a22aa18486148444110e1d44833d114b28c25034e2020445c05954c6012c10c50c2430a422208868ea2419e88a59461281a71010022e0acaa630096a18486148444110d0030910c8831108882a2910622111054421448c2528c2a22a4a565158a547542090832208282b4a10484191041415a016143092421290c11e2a061649a52270e42a1a622ca020008ea84286124842521823c540c2c934a44e1c85034c4595040011d430924212a040c90a7a089661269471038408622602aa00860840c90a7a08966126947103840062260aaa0086004284121041415a1925853d008c2c935128e2070c11135c055400ec15850824208282b2324b0a7a01185926a251c40e180226b82aa801da841210414159016143092430a284a431e28481859269489c3901aa988a020006ea842431e28481859269489c3901a8988a820006ea040610964685191466211950a3228cc4232965646185445451c,0x2281a79871651240e22430628408002b9291944629111,0x2043310c0423c998626162442811c,0x116148466110e0d651255140f34e30b24a2131c6141102017017c10c22c2908cc221a1aaa24b2281e69c61649442638a3002040ae02f9445458661148443400c,0x45852119844588b0a4233088b0028908442148466212222c24c8cc224888b024045849919844911160080214,0xb2842a9a489c79a62059448c38a204b86080033916591561652151655348844e3cd3102ca2460471440800c063048145954d221138f34c40b2891801c5102043018c020,0x22959246115265955d25132503cc38d44b2812061470040c2013c1245955d25132503cc38d44b2802061470440c2013c024,0x4c2310892422498aa2079091671a614892200a8e302bac1840378020a0a9a079091671a614892206a8e304bac0800378620a0a9a079091671a614892204a8e306bac0800378420988625184851211530c2b2890c23c9a838a42481c59a61e52248c088aacb8018403382386185651218475315421240f2ce34c2912470061150560c201ac01c5054c84903cb38d30a4491c31845425810006b0c71415321240f2ce34c2912470861150d604001ac21c1851310c4a3090a2422a9996125848512121,0xa486691584601112488a222a2221c92159450a0830010,0x20218906221125150d24113ce58434c24b2932001c615704201dc0104043128c4421aa2c22482279ca8669849652640238c2ae00403ba881220624188844410c,0x8986021888458c489123128c4421c08a18912246251888438014,0x2ca10aa482689e69859471230a20e12e182000fea196465215165484904d13cd30b28e2461440470800c07b0481459521241344f34c2ca3891851001c204301ec020,0x50c32308b2ab0aa1e7248a069859499240e30222e006100fe08a2861918455551648f44e41334c2ca2450081c60440c2020c0145945523d13904cd30b289143207182101000830c51651548f44e41334c2ca2450881c60c4040020c214,0x20218946221162942c40c4831108d0828a1168812206241888468314,0xa196465265955d42514d240e34c2cf2871812050040c2022c1245955d42514d240e34c2cf2871802050440c2022c024,0x492a4c3132891621884601119,0x4d232a0c082bc858512158462251d51559348738f35129024c2c80461440020c093047145564d21ce3cd44a40930b200185101083024c01c,0x115194465511622a3288caa22c85868111a94790a2d08a422830238851684521140801c1050214,0x1161a4865611e5974d551244740f38d30a2c92011441800c2026c11c5974d551244740f38d30a2c92001441810c2026c01c,0x2ab289908a47146985a049e38cb8a2020061013e8156291215544d621148e28d30b4093c7046005103080970481551358845238a34c2d024f1c01811440c2025c020,0xc90c4a2245254a618586951889468310,0xa646265225955c845349440f38d30b24a1460470040c2029c1205955c845349440f38d30b24a1460070440c2029c020,0x42231308d2caaea248a681e71a61649430240e00a2061015608c211189846955d61934915103ce34c2ca247202043005100a704602185955d44914d03ce34c2c92860081c11440c202ac018,0x224b230ccab4b08d1441910458318,0x2461184611198444961154d24503ce50c34b2891881c31425c1000b30c412308c23088cc2222b08aa692281e72861a59448c40e10a1ae080059a4611846111984444210,0x24415106581860579220a8832c0c302bc02e106199465111d5945534113c738b34c48a2480c6085101000b70c7165154d044f1ce2cd31228920218314404002dc21c,0x418665119465111220c33288ca3288890020504619182454494d251140e3cd30b2881c61150c204058502ec450282b0cac12a4aa269128a071e69859440e30828610202ca8176520619182454442428230c8c122a2941610521092b1488f244a898e81c51689821e41a30202eb2a2861015e08e244a898e81c51689821e41a3000aeb2a2861015e00e24415106581860545348950e40f34a44430b2071955850c2040028d5504882a20cb030c0a8a6912a1c81e69488861640e30ab2a184080051a4415106581860544550282b0cac12a4a4186195944444420,0x2442281c69e61651238a3061262020017e51946059096105214a43090891292611a81e7105185a2388a8a32eb020281811ea882691211a81e7105185a2388a0a32e18202ca811ea082691211a81e7105185a238818a32ea0202ca811e1882651194425325220d40e08f28c2d11c5181100503595021c1084c94883503823ca30b4471460040540d6540870021208c322a48a6a19152453520ac32aa4a929905841474220,0x1048c102bc899606148861911142c2c88c222146496151944454110,0x1220cd03240af212148465651d59551344748f39028d30b2481411840c2000c7047165544d11d23ce40a34c2c9205006103081031c01c,0x12b0c4822c88861914645491124468014,0x8416165225d559421245340f38d30b24a1851c11020c0033c1205d559421245340f38d30b24a1851c01020c1033c020,0x42231308921118984482105945d355149030f38d2c92840472060050c2034c1105945d355149030f38d2c92840072060450c2034c010,0x45869214486a11904439490d423242871045984654502143000c,0x42c32b08f2ea2692caa23a069e71859448240610c288001b608e2ea2692caa23a069e71859448040610c288081b600e1161a4851211a44ab022a08b2a28302308956045411654502006061c,0x4443330c4c22caac2a892281e71499a61649008e308b8018406f8228888666189845555855124503ce29334c2c92001c6117043080df4443330c4c22a00a2ab282a282479c5266984963103ae202006101ae888666189845555944454123d338a34c24b1880471000c2032c11455651115048f4ce28d3092c62001c4043080cb0050614,0x289a092279c69859449030e286108080b2a07190819606881514b03440a8a221999626519,0x3222488cb223ca65621192540801c]
private theorem g5_ok0 : verifyRange 24 280 g5_gt 0 g5_s0 = true := by decide +kernel
private def g5_s1 : List Nat := [0x262184865210e5945d34954503cd38c2ca2430481c614010203ac10c5945d34954503cd38c2ca2430081c614110203ac00c,0x12c8cb02b4aaca229a481e71a59851239018a20c12e08007786b09646581595565114d240f38d2cc2891c80851060d704003bd2c8cb02b212c2225a4861211d,0x12c8c923208912125964649125,0x4b03240d083220af216184848554d459244f40e30d28b2012401441c60c203dc1205944d549140f38d30b2880890c7185101000f7088154d459244f40e30d28b2002411441c60c203dc020,0x49118540d30b28f3892071144d6543081000fb20a288890a34888ca22a432069661c51e41238222a028986101e608c10514444851a44465115219034b30e28f2091c01150544c3080f3490a428d2223200c115144465111548545038d2cc28920f1c3184093040039c31422a2888ca222a90a8a071a59851241e3843081a6080073a485944454214,0x22c3508c823290891161a846085948448310,0x4b22820c123020ad2245a18606141844945514d059210e3cd30b2092811d718314008103044145514d059210e3cd30b2092801d71831410810300404584b22820c123020ac92918846291215103240cb02b49115061514449450a943110ab222c88b0220a2854a188854911244580101161440c9032c0ac94a1888652116490b222c22a0c08a24859116115020050342d103240cb02b22ac10459486611825424220,0x930c0a3108c2220c91552618146211844418604,0x252584961111a5d551359148640e3cb34c20a2470421440c0042c1185d551359148640e3cb34c20a2470021440c1042c018,0x1248c3032c8af249186065915e0971248c3032c8af2caa88a4ba67a071a61651240a18c3881020021e1ae2caa88a4ba67a071a61651240a10c3881820021e12e0ab8a585111889606121,0xa64514182461415e53228a0c1230a0af2ab84646151864475251340f44734c38b2092811061405950c2044c11c4944d03d11cd30e2c824a0041850565430811300712c8a323120c322a29268a881e41a61671250e08c2aa20018408382a0964519189061915149345440f20d30b3892870061551010c2041d2c8a323120c322a20281091864609121,0x4996511854479208c2a234925438910b0422491440811048820c008081818c2185608649512106051c,0xa4961214846565225975544c849044f38d2ca3091c11851000c2046c1205975544c849044f38d2ca3091c01851010c2046c020,0x12618886661898478930c443330c4c23c00e1261888666189847965574911d44133cd38c28b1812480051030811f047165574911d44133cd38c28b1802480451030811f007061c,0x2aa2692281e71a61651240e30a20610202eb0246524508196468815521032c8d102aa4986221998626121,0x129188466918a4488292c88a830d0c24c26165216246611a11448124130b290b123308d08a2401208404a462119a4629121,0x8c0ca832c0c302ac460654196061815609508c0ca832c0c302a29a292881c398696794486a9032c10a202002561a811819506581860545345251038730d2cf28909520658314404004ac8c0ca832c0c302a2128115194447534521d038c34b3ca243206502144040049c31c22a32888ea68a43a071869679448440ca06288080093915194447421c49345038f30d2c92871481840400c2045c51c49345038f30d2c92871081850400c2045c41c,0x103a031e7144966981849820242a22025ea4968211920740f3862892cd3010c2012151100ff046081d03ce18a24b34c00308148544403fc018540aa92c40a3a81078e69c61651290a30698488808005f94818905041492a430908a86385a95425a9162452140e20d30f2c92911c40861520c1000c32882a40c4828a5485091848444220,0x38a2cc3491c80831903c4141001334cc2410cca312886a661984621109,0x24a3288891891844408110,0x212588860211a5975154c64113cc38d48b24a1c80450c400204ec1185975154c64113cc38d48b24a1c80050c404204ec018,0x8495221884468432a242c488b02302195121624458018,0x424b490a2430908f2921448689184843841c,0x599452585449965545d34893ce44d30b2900481c600510308147049165545d34893ce44d30b2900081c6045103081470090888c2223c44461111e0870888c2223cbacaa83a679271a8a091859050c18a2040800a18638bacaa83a679271a8a091859050c10a2060800a1843830e224544461111e5d65531d43ce24d44c49020b2850c610204004fc31c5d65531d43ce24d44c49020b28508610304004fc21c1470824,0xcaa6a2489e71469859281038a20418202eb0296814505194462511912ca8b2c8c30b28f2445258516182461610a5870b4a912a30aa42b0a89084308145051944625119,0x890a223128d422344895921a51458218,0x5243288c2233088929219446111984448210,0x424288892431488f2a2a88a678e91c62051a59240620c12eb02002ae18e2a2a88a678e91c62051a59240420c1aeb02002ae10e22118445111154442910ad2aa26b2089e90a71a598512310386b88102002a61ac2221488565551359044f48538d2cc2891881c25c40c1001534442910ac84b030a2211844511115,0xc90c222888c4a21ca60688165064415e1030c90c222888c4a21a8445111894438ca2d2232228908186485611911425440b283220af211144462510d102020c,0x2d23448d4a32288f292586451918a548831c,0x490c222888c4a22cb2aa0c8a07a499c69661448a18e42e2040800b18628b2aa0c8a07a499c69661448a10e42e2060800b184289486211195954d44113d218e34c24b2872031050810015f0c61655351044f48638d3092ca1c8084143040057c218,0x4a43108c222349486211844468418,0x43228c8c14b0ca9326915946491914488224,0x4242890a8c31288b2ca12aa482299e71851a58a18e40c12e202002de18a2ca12aa482299e71851a58a10e40c1ae202002de10a220584149565544c949044f38d28c2c71881440c2040059c624,0x4c230888d2aa263224a091a59e718510b0eb8a206102002d6b0c261184446544d544949034b3cc28e1812161c01440c205cc11851355125240d2cf30a38600858704510308173006154d418945048b34c38f2881d65c30851010016b128b308c222329a8a9232282459a61c79440e0ac00610a202ce08c26a2a48c8a091669871e510380b021842880b3803038c1161a4960612555449345024d2cf38c2852071060c2040056c52455449345024d2cf38c2842071460c2040056c424,0x4c0b0a8892415884408010,0x246158445219844292308a42b08cc221448548914846425144468308102034acd2b04a92a1658184511909468420ca822c6054815458479609318715424b31239140d28f5432040570017b0471609318715424b31239140d28f5432040170417b00704140c60312c923028ca8a4420c219591856119844243109422488ca22241884a1124465111200410b29122288c84a328a044819905791408903320af00b892460519514844180c20224,0x1946651814469230ac230c2cc2224920604141061815e450a242cc0b210c20a0402e0a2020c06519946051195944d544f40e48d30b2860c92070851010017f0c6165135513d039234c2ca1822481c314404005fc218,0x4886161888479110a4432228d149144462212210c24908a422c090086124845211600804180c710b0a4a32488b086162464910e105061c,0x29255856515265955174c949138d40c28b3c80471801440c2061c1245955174c949138d40c28b3c80071811440c2061c024,0x6959a560952a5d55942924d140d38f30b207243182144040062c3285d55942924d140d38f30b207242183144040062c228,0x165199444511e2ca332888a23c10e2aa0c99e72092269859438a41222eb061020031e28e2aa0c99e7209226985943884122aeb061020031e20e2021a44661184446554d41913d039234c2ca2090c7582144040060c3184043488cc230888caa9a83227a072469859441210eb062880800c1a021a446611844464218,0x26462114846921164ac24489423448810828a485511444611109,0xa205081820578a22d103040a102bc02e21614946125194d65115503d218e34c2ca2480471440800c1970461355445640f48638d30b2892001c4142043065c018,0x50a2828c0a23ca256161861408ac2b10b1108b2115484438314200001c,0x10b0a4a30928f2caae9a88a090e79c69859448240c20a0061033e08e2caae9a88a090e79c69859448040c20a0861033e00e25212246121a2444821c,0xb264aaa2482271a61679438c290184b880800d1a9255856515254d655448941138d30f2ca1c61412030801019b0491359551225044e34c3cb2871850080c2044066c024,0x5242b08ca2234aac3289a27a071a616914490382288b801840d18230a485611944465551359140f48e34c2ca1802481c11440c2069c0185944d54503d238d30b2860c9207085101001a70c61651355140f48e34c2ca1822481c3144040069c218,0x890ca430908125212106121a104184002243290c2420c94861212146851021010300,0x615a4965152a5955174ca4523ce40d30b2090470061440c206bc1285955174ca4523ce40d30b2090070461440c206bc028,0x82892433288f2aa149ac8a091a71e61638041208cb8a2061036600e2ca149aa8a091a71e61638641210cb8a2020036618e2ca149aa8a091a71e61638441218cb8a2020036610e24659a556952959551348a45034e3cc2c82451c6103081001ab14a165544d229140d38f30b2091071850c204006ac428,0x103092230b0d2223c819612522168858914a851c,0x818612144862111a5954d74944503ce30d2c600a2480471440c206ec0185d54d64944503ce30d2c60ca24808714404006ec3185d54d64944503ce30d2c608a2480c714404006ec218,0x20616a44a911a1094864d038d28c2cf4480450170c250759506fc11840c2d4895223221290c9a071a51859e89000a0ae184a0eb2a0dfa0616a44a91190060425349038d3cc28b4460c814204050759506dc3181094d240e34f30a2d11822050c10141d6541b708610b0ca42224a69087a069c6145a240a32a184080a0e0c98a2085865211125348440f38d30a2d12061550c204050705dc842c2c3290888c208596525251134893d034e30a2d12051870c2040554064ca48c2c329088a161948444524]
private theorem g5_ok1 : verifyRange 24 280 g5_gt 59 g5_s1 = true := by decide +kernel
private def g5_s2 : List Nat := [0x1140838f30d2ca2461d3105483081001c343232088ca48a031c79869649440e20a98610202aa02ee51061919045250c8c82292921619190446441848cb08290a4615186421898418048140838c34a3c92c44470c51825d44d65414b0c11230a8c3210c4c20a0240a041c61a51e49622238428c1aea26b2a0a5a461518642189841420448c2a30c84313080a480041c89869e49650838608a32a1289829e18024615186421898405240020e44c34f24b2841c20451950d44c14f48c2a30c843130808400920544186064414928830c0c882924186195905444420,0x2c42aa268a479c69851681238c20612e2820015e9996515215885544d148f38d28c2d0247183102141000970c8162155134523ce34a30b4091c60840c5040025c220,0x912c32b448890861484408110,0x22218084911125971154934113cb38d24c2941c8146043002073c1105971154934113cb38d24c2941c8146003042073c010,0x1288aa234888b29214485891848438214,0x332a24b0b08f2cbaaa263a079c91a61652249008c288006103ae08e2cbaaa263a079c91a61652249000c288086103ae00e12214446111162442888c2222c10a12214446111165d61554d03ce1cd49131418b2892040c2040074c3145d61554d03ce1cd49131418b289204083040074c214105061c,0x2cca312c2c23c849492144861211a12434c8aca309087103020e2261958652192449881c5223288892185a446511120c4061c,0x818506194862610a5474c249140f2ce34c2942451881170d6040077c50840c2830ca43130848965459649185948924292c28b0c2c21c1216061988519189842960c14808ca892a30ac0c30b08ca4852586121858438242c0c2830a323130852c182596191924616521146030840ca832cb231328e84aa690e8a079671a614a1228c40818202eb03b681850619246261091243248ca424492149619885091858439620232a44a8c2a90ac2c2321842061418649189842451c,0x825509596462952659755425349030f38d2d12861c81440400c2076c624,0x4122848c8a22c8a9102a692280e69661479c4a808c18402eb2a203ce0a8102a692280e69661479c4a800c1840aeb2a203ce02820914246451164455048a1232408b22a442898a92281a79661470e48630212c02ea880ef82a082450919204591512144c549140d3cb30a387243180096057544077d048a1232408b22a2028062882450919144591152074d245034b30a3ce2411460c2014544078c1142074d245034b30a3ce2401460c2054544078c014412b20acd2a20a90a921a144a518144490a894a20a885215129441510a0021510524342894a302888a8558544a558154350a894ab02a9286405094425945451581947442a894b02a930a99240482261e59c52468e32cb8818202aa013eb120a99240482261e59c52468e308bac18202aa013e21210952544595091484c245034c3cb292387246043016115501cb0420521309140d30f2ca48e1c91800c1584554072c008482a20acd2a14a90a629242282439859c51e68430622caa8080051a1511296055250c803108b22848c8a2a28c2422a1645091914545184845421c,0x91866119884288c2c8c3308cc4214284211144460611d2923310852421844492116484308892422c00a06105246621094243210c2222c24556452486121284448114122ab22924309094222400a1185524662109142041c,0x20c3088c0c31288f1061844606189447841c,0x12619086061108468930c84303088423410c12658596445220c43290c4c20494844418984185001c805184b230b2c0ca4a99846219486261024cc32908903130830a0099846219486261010c43290c8831308326619486261012000424,0x4c23088a2222ca886191284418014,0x1292a24b0928f255141446975545931c64503ce3522cc289205042103001fb046175545931c64503ce3522cc289205002103041fb006051c,0x4a42890c2422caa89a48a079c61669449038c282206100bac0ff8228aa89a48a079c61669449038c280206102bac0ff80288646091a106641554123420cc82aa4a8621184462a119,0x1090c4a3310872485848625198843840c42cb290cc423a8486611924429128c9221c89464910e530310aaf2e183060a10848661192442441c,0x2591a24649125061815a22c2c10a4a2888c2222295451519444752c0d103040a1030c0ad2185458511184444441c,0x8b08c430b0cc223442161614584621984468318,0x1290a243090892822a9a242071679869291438232c28602e1041e088252144861211150455344840e2cf30d2522870065850c15c2083d290a243090888020960618162059415e4b030c0b102ca0af00b8a11544515864450d09429108a425108b0865158584111847811409429108a425108a9a2148845212884582328ac2230b102c208e80281060620849512548861a12151355141220e3cc34b24a0471061400c2082c12051355141220e3cc34b24a0071061410c2082c020,0x5123248cb230c0af11519546511214102840cb030c0af11614446185844464620,0x48858218445111858458910b043088a2230b08b0428a186151994655121,0x9308c43290a2430908312611886521448612101,0x25218496261263242a488923090c422341122595a616121884468624,0x2511444622184448955944c84913cd40e2cc289047197144003082230481288a223110c22242aaca2642489e6a071661448038cb8a202184111a51144462218444840202103108cd03040af2511844511188848555944914c83d038d2cc2852411c61000c2087c12055651245320f40e34b30a1490071840430821f0080520,0x259146462258644a8430a0c2310ca42890c24224094086141846219485121848448028,0xa18646121844111e50c323090c22088f003899032482271851679a48e188284aa8bac080115863899032482271851679a48e108286aa8bac08011584386586651254485318849044e30a2cd3c90c7105096554040089c32032c332892a24298c42482271851669e484388286b2aa020044e658665125448422051033089303040af24219984421111924ce40810c44b28d24f0561470030955021b044064d238815131034b28910f5d61c3081015501f348c330ac10a2308a8a2032499c81021889651a49e02c28e08612aa04360081961821665125448442050c3330c0c2329a892089071879459a3123ae20a184b2a080091a4456586651214d449140e20c3ca3462c90c7144096541000e30c81351245038830f28d18b2421c5103595040038c2205083220a883310c242a291054419886121512061430ccc30308ca88182048415e51030409082bc02e2881991608121057875c508b210908b330889092681c308622594792682a0e280184b2a10b82204249a070c21889651e49a02838a08612ca842e00819619944951214c848640e44c28b3cd2440c7154095040084c32032c332892a24299090c81c89851679a48810e2a81aa08010999619944951210881430ccc30308c950198061015a290aa80cc03080ad0ab011449419106451554d25503843113c634b20a243507156081002070d502289283220c8a2aa9a4aa070862278c696414484a0e2ac1820040e11449419106451550950cb0cca2429a480871062279650c69218ea0a102004061902692021c41889e59431a4843a82860801018440a1164219896661112060418,0xd02c734c3ca2483821444860404d108bd328a4a312886a49116444914a28433009043120af1421980482189057935c45212488b22248a48830681878e51241671a90210a022b2aa260fb829020c1a061e39449059c6a40042828acaa8983ee024122148464119a444111911540c1c32ca08f24818e3514850405d651307cd3108242c209483020aa81216104a418105542182442908c82334888223261849618184452408903108af1885920448188457815c310b2408903108af00b8984521188442544041cc0c22ca2483cd3860511524c059507bc10851010730308b28920f34e180445493056541ef0021088b083020a89861594521110458511630c2b28a422208b0a22c00a12218406441553002400c803210ad26a84886101910554c009003308ad18615944588a2b08aa30928a0c08a114561154612514080144d60c009003308ac914548861019105545544541088b083020a891416104941810558c20928b020a89861594521110464451515410c2a442908c8233488c8c20618496181844420c20c30308ea079839a59c5124063082a49a2102003d6898549190444119a44650908243288c0c22228e265149462510d,0x1e68c616714490384288806080119a591924666519,0x2446111884428488c88b1088508104886111898526115,0x125181061914645794c2c3228c8af04b84546151215944d521148d38a30b40f2461c30851010023b0c81651354845234e28c2d03c918708314404008ec220,0x4a23088c422148446145884428508,0x211189852611e5d55935111d03d22ce30d2890c8146084040090c31c5d55935111d03d22ce30d2890881460c4040090c21c,0x25154546151265d55164c948e3cb34c4502880c7086144040091c3245d55164c948e3cb34c4502880870c6144040091c224,0x99856212486121060111013ce35020b30a2521c61555930c25d4092c6044cc2b109243090808288801e71a81059851290e30aa2c98612ea849699856212486121051800c3090c3210cc230888898652194790c2a2c2910b30a4c28706388615161488598526142821c2c42490c2420a02208879c6a04166144a438c2a6a8612ca047e30216212486121010510043ce35020b30a2521c61535030965423f2c42490c2420a3000a2099852615884921848415330a4c2b10924309080a421984611111,0x2ca2308cc232888f2caa83a692279c698816512310288b86102001de30e16511846611944474b10a242490c2422c2485121848458890c9221288708152615945064541112043040a930aca28322a0889001820a10284615651984461194447431c,0x54a2c88cc224888b1185a9459119844911160c508c2d4a2c88cc224888b0428854645199848552144504d238d30b2893c31441c6096040094c32042a3228ccc242a90a2282691c69859449e10a20e306b02004a68546451998484220,0x1248cb230c0ad2911444611116230b488a2230888b0428444611116424ac909222342256045411418118112b022a08a0400c2e2888443910a83021888540800c08503141161248cb230c0aca55141461511d,0x4902840c303040ad112585861251d5154914d01ce3cd2cc24a0481061400c2096c11c5154914d01ce3cd2cc24a0081061410c2096c01c,0x5123248cb230a0af1151958616121]
private theorem g5_ok2 : verifyRange 24 280 g5_gt 113 g5_s2 = true := by decide +kernel
private def g5_s3 : List Nat := [0x9906241850578892c24b0a890aa9a889291079c6a061650632c3842880801318640aa6a224a441e71a81859410cb0e18a202004c6110119194561912551549344938f40c34a2c52071060400c2097c52451549344938f40c34a2c42071460400c2097c424,0x888ca230888f1045444651184447851c,0x11919646191265955d349425044e3cd2cc2811881c01440c209ac1245955d349425044e3cd2cc2801881c11440c209ac024,0x2242490c2422444849218484480104931d044f30d28b3882431060855d655404009bc3104931d044f30d28b3882421060c55d655404009bc21052432888ea49a088e79869c51641232c184288aa808007d8c38a4865111d4934113ce30d28b2091c3182144554040099c31c4934113ce30d28b2091c2183144554040099c21c4d24503ce34c2ca2481c51840c2040554099c51c4d24503ce34c2ca2481c41850c2040554099c41c48832c0c3029a92079c9a21986945904aa12838c28808012ba245448610584843434c48832c0c3029a92079c9a21186945904a81aa38c28808012ba44196061814d448a890c20b09084849885861112149140e3c830b28d2451871030810024f1481245038f20c2ca3491061c50c2040093c420,0x2c9aaa1092271a6145a049e38c2ae184202001be84460152159351255120e28d30b40f2421c6143101000cb088164d551121238d30a2d03c9147183084040025c520,0x484b088912ab264a4a1071459a62281e20e32e2820061023e2102ab26a1242471669462281e30eb882820061013e310246594462912555459348945038b34c28f2011c614010308277049155164d225140e2cd30a3c80071850440c209dc024,0x8446015265d55164d224f38d2cc450283207086144040035c3245d55164d224f38d2cc4502822070c6144040035c2245d55944894cf38d30b4502872060c214404002bc724,0x52cb110d2222ca5948a18a44211a21468214,0x4acb008a0224c994465189445965d24d55093cb38c35044a14010818704308283005175924d55093cb38c35044a143108187081002830c5175924d55093cb38c35044a1421081870c1002830850424,0x2461844612144846965541924504cc3ce34b2891481d7103081002871461230c223090a24232b2aa0c92282661e71a59448840eb8a184080143a4618446121448464418,0x1230a322c88c2c28b08f24619246121448458728,0x1886461118408744448e20f28930b40d0141571814c30965428f5000744448e20f28930b40d0131571815030965428f4c00c428c4323088c20418850819184461065000310a10323088c20c9800c008496665199484744448e3c828930b40d0451805130c25950a2c1201d111238f20a24c2d03401460544c30965428b0081088a2224c8c3223a9106665448488445548e20f1cc24a2cd4050460175830944c27f0480445548e20f1cc24a2cd4050060575830944c27f0081110cc82290c882aa9088aa71e3a061459269028632c128982004f61aa22219904521910555211154e3c740c28b24d20508658351304009ed110cc82290c882aa12a0a38844511126461911d44c3108a423330cc22228845211998661111,0x16618584521a146451122cc30b08a43428c8a2240082161a146451821448710,0x868592184451111e4342c90a2230888f1661a186a51218458b30d0c352890c22c00a28612186a51861458814107031c,0x21258485121265944974554c93d034e2cc04a1842001c50c20a6c1245944974554c93d034e2cc00a1842011c50c20a6c0245975125534493d034e2cc20a1841c50400c2052c824,0x2a3a88a692071669879449030818a12eb020053e9a465118a452911d488b308c2c28b0892aa2681238889a71661e914290b2e3061020052e2881165911616591849555134044491cd38b30f48a58815718308100297488b048cc230b0a2c222b1208389a465118a452911d,0x1330ca43130a4c21ca0488682479c5986a650a49020eb8cb2a08014f8a18998652189852610d5024434123ce2cc3532842481475c65950400a7d330ca43130a4c21a2062661948626149842544504823d338c34b285243215107181002a31421330ca43130a4c212a2282411e99c61a594212190a8a38c080151a6619486261498424408,0x1288cd23148a5224c911616545964612a4123308c88b0b0a2c234b940c4894466918a4529125,0x24419604581860539220cb022c0c3029c0262441960458186052483d04523462892ce3014c75800c21445540aac14848832c08b030c0a4907a08a468c51259c60098eb02184288aa8155a4419604581860524048482334888224278c89081a51649c606384a0202690a2054e19024119a44411213c644840d28b24e3021c3501013485102a74823348882242110206194446513c640d30b24a3832070921440400a4c31840c32888ca278c81a61649470440e1a4288080149a061944464218,0x99069416504c9202cc834a0b282644982641a5059412d4c834a0b28264600692164868015e24c1320d282ca0989a5899069416504b4c00d222c88d002b49016641a5059412d24b0a80d282ca094a271430e20600408a41849a5a881e9a4039985054069416504a5138a18710300204520b24d31440f4d201cca80d282ca094965061060014006041454002800c0828a600484e10c1471830420082cd2912503c05b308b002a00a62610184180050018104e5000a0030209c9801213842c51c60c108020c34a3c9450016cc20c083000a0027281060014004e4c22c00a802969801212c80e18a1c40c008114824d3cc2d14002b3082800c082724006041392a03022949801811484a202a0b0288e919185451811942a28c08c940515,0x718a0c41410022c921140d30f382af28718b10300108520948d30f391402732a03022c2825a59015018504a4718a0c414100234b24840c3ce08ccd282a030a0948e28c18808011851241a59e7046e6140e30829418210081089649a61e7038e8046401412a03022c2825241420511d1851c40c10802c824e28d301372c710288e8c28e20608401441271669809ba0511d28710a88ca15119]
private theorem g5_ok3 : verifyRange 24 280 g5_gt 153 g5_s3 = true := by decide +kernel

private theorem g5_all {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 280) (hN : Fintype.card V ≤ 24) :
    ∀ eid < 174, ∀ gb, g5_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE g.edges 0 0 0
      let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := by
  have h0 : ∀ eid < 0, ∀ gb, g5_gt.get eid = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := verifyRange_sound ctx hN 0 g5_s0 h0 g5_ok0
  have h2 := verifyRange_sound ctx hN 59 g5_s1 h1 g5_ok1
  have h3 := verifyRange_sound ctx hN 113 g5_s2 h2 g5_ok2
  have h4 := verifyRange_sound ctx hN 153 g5_s3 h3 g5_ok3
  exact h4

private def tritf_gt : RT := open RT in
(n (n (n (n (l 0x1034f34f30e3102ce2cc2d128d29224e24a25320f2141d01c81d21911911521130d30940540000655) (l 0x1345441239234f34e35331030f3152d12cf2d729628e2922502542112131d41951551160d609705700006d8) (l 0x103d235230e30d3102cf2ce2d329128e29525424d25120f2111d01d21931531140d40950550000656) e) (n (l 0x123d03d139039235134e35331030f3152d42d12d72962922932542092131d41951551160d609705700006d8) (l 0xf34f30e30d3102cd2d128e28b29225024e25421320f2121d11d01911521130d30940540000615) (l 0x134903d139038f39535234f3563133103172d42d12d129424a2522131d41951551160d60970570000698) e) (n (l 0x124503d438d30d2cc2d328b29324e24c25020f20a2121d11cd1d418e18f1501110d20930540000655) (l 0x1245038f39135034e35330f3142cf2cc2d62952902922512522131d31941541150d50960560000657) e e) (n (l 0xe30d3102cd2cc2d128f28d29224f24e25321121020e1d218718f1501110d209305300005d4) (l 0x134944503d038f39134e35530f3132d22cc2d629528d2972542502512121d31941551160d609705700006d8) e e)) (n (n (l 0x1349038f39135034e35431130f3132d22cf2d52942902972562512532121d41951551160d609705700006d8) (l 0x113d039034e35330d3122cf2cc2d529428e29024f2522112111d21931531140d40950550000616) (l 0x144d24554103ce30d30f2ce2cc2d229128d29425324d25621520e2161cf1d01921511140d309505600006d7) e) (n (l 0x1349445540d30e2cc2cf28c28b28f24e24d25421120d2151d01ce1d319218f1901511051120d30940550000716) (l 0x124503d038f39134e35330d3142cf2cc2d62952902932522512121d31941541150d50960560000657) (l 0x1241038f39134f34e35431330f3162d52d12d22902912522131d31941541150d50960560000617) e) (n (l 0x1140f38f34d2cc2ce28c28b29125024c25220d2131ce1cf1901511120d20930530000594) (l 0x1038d30e2cc2cf28d28c29124b25320f2092121d01cd1d118e19214f1501110d20930530000614) e e) (n (l 0xe34f30e30d3122cd2d129028e29325024b25421120f2121cf1d01911521130d30940540000615) (l 0xd30e28e24b24a25020f20a20d1cc1cb1cf18b18c14d10e0cf09005000004d1) e e)) (n (n (l 0xc28b28d24b24a24f20e20b20e1cd1cc1d018c18d14e10f0cf09005000004d1) (l 0x92124113d138f39334e35431030d3162d52cf2d229324a2512102121d31941541150d50960560004657) (l 0x134944503d038f39134e35431230f3162d32d02d729528d2912552092121d31941551160d609705700006d8) e) (n (l 0x1349445034f34f30e3102ce2cc2d128e28d29325224f2562152102141d11d21931541150d509605600006d7) (l 0x113d139038f39235035330f3142d02cd2d529328c2972562512542122151d21d31941551160d60970570000718) (l 0x71861070c60c50840420430020010004248) e) (n (l 0x103d038f39134e35130f3122cc2d328d28b2952542502512121c81d21931531140d40950550000656) (l 0x124503d038f39134e35330d3142cc2d528f28b2962522502532112121d31941541150d50960560000697) e e) (n (l 0xf34e35030f30d3132ce2d528e28b29225124f2542112102121d01d41931911521130d40950550000696) (l 0x1445038f39135034e3523132cc2d228f28c29324f24b2562152102141d11d21931541150d509605600006d7) e e)) (n (n (l 0x1244f34e35030e3102cf2cc2d428e28d29225124f2552132102111d31871921531140d40950550000696) (l 0x708d30f2ce2cd28c29024e24a24c20b2111cd1ce18f14f1100d009105100044d2) (l 0x1245340e34f30e30d3112d02cd2d329228e29525424f24f2141c81d01911521130d40950550000656) e) (n (l 0x103d038f39134e35130f3122d02d328c29424d24a25521220b2111d31871921531140d40950550000696) (l 0x114103ce30d30f2ce2cc2d328d29424d24a25221120e2121cf1d01911521130d30940540000615) e e) (n (l 0x1245440f38f34e35330d3132d02ce2d229128c29625524f2542102121d11931541150d50960560000697) (l 0x80c808800d30f2ce2cd28c29125024a24c20b20e1cd1ce18f14f1100d0091051000c4d2) e e) (n (l 0x103d038f39134e35330f3142d22cc2d529128d2962522502542132111d21931541150d50960560000697) (l 0xf39035130e2cc2d028d28b29124f24c25321220d20e1cf1901511120d20930530000594) e e))) (n (n (n (l 0x1139039034f35130f30d3122ce2d328f28b2942502552112092121d31871921531140d40950550000696) (l 0x1245038f39134f35331030e3152d32cd2d629228f2972542502522112141d31d41951551160d60970570000718) (l 0x1245039034f34e35231130f3152d32ce2d629428f2902532092141d11d21931541150d50960560000697) e) (n (l 0x113d03d239039235134e35331030f3152d42d12d72962922932532141d41951551160d60970570000698) (l 0xd30e2cd2cc2cf28c29024e24a25221120d20f1ce1cf1901501110d10920520000553) (l 0xe34f30e30d3112d02cd2d329228f28e25020920f1d01911511120d20930530000554) e) (n (l 0x144d24503d038f39534e35530f3122d12cc2d429329029725624d2522111d41931551160d609705700006d8) (l 0xd30e2cd28c28b28f24e24b25121020c20d1ce18f14f1100d009105100004d2) e e) (n (l 0x124503d038f39134e35230f3132d02d428d29524b24a25621320c2141d11d21931541150d509605600006d7) (l 0x1445038f39135034e35230f3132cf2d528b29625024a25321220c2141d11d21931541150d509605600006d7) e e)) (n (n (l 0x1138d30e2cc2cf28d28c29024f24b25221020d2111ce1d318f1901511120d209305300005d4) (l 0x1345541239234f34e35331130f3142d02cf2d729628e2922502542112131d41951551160d609705700006d8) (l 0x1349140f34f30e30d3112d02ce2d329228e29525424d24f2141c81d01911521130d40950550000656) e) (n (l 0x134914143ce2cd2cd28c28e24c24a24f20c20b2111d01cd1d319218e19414f1501110d20930540000695) (l 0x103cf38d2cc2ce28d28b29224c25320c2092111d01cd1d118e19315214f1100d10930520000614) (l 0x92080c808800f34e30e2cc2d129028b28d24d20c2091ce18f14f1100d00910510010492) e) (n (l 0xf38f35030c2cd28b28e24b24a25020c2111cd1d218e18f1501110d10920520000553) (l 0x114123ce34e30d30f2cc2d028d29324b25420a2092121d11ce1d318f1901511120d30940540000655) e e) (n (l 0x103d038f39334e35530f3122d12d02d429128d29625224c2542132111d21931541150d50960560000697) (l 0xe34f30f2ce2cc2d028d29124d24a25121020e2131d21cc1cf1921461511100d20930530000614) e e)) (n (n (l 0x1244f38e35030d3102cf2cc2d328d29424f24e2522112102151d31ca1d11941461521130d409505500006d6) (l 0x134954113d138f39234e35431030d3172d62cf2d12902942532522131d41951551160d60970570000698) (l 0x1244f39034f34e35331130e3142d22cf2d62952902932502512121d31941541150d50960560000657) e) (n (l 0x1348f39034e35130e30d3112d02cf2d329228f2952542502562112131d21941541150d50960560000697) (l 0x1140f34e35030f30d3122ce2d328e28b29525424f2512102131d21d11931521140d40950550000656) (l 0x71871461471061091881870c60c5084042043002001001428a) e) (n (l 0x123d03d239138f3933513503553103162d12cc2d72942922932542092131d41951551160d609705700006d8) (l 0xc2cd28c28b29024e24b25120f20d20f1cc1ce18d18e14f1100d00910510000512) e e) (n (l 0x1134f34e30e2cc2d028b29225024a25320f20c20e1cd1d219118f1501110d209305300005d4) (l 0xe34d30f2d028c28f24c24b25020e20a2121d11cb1ce18d18f1501110d10920520000593) e e)) (n (n (l 0x1244f34e35030e3102cf2cc2d328e28d29225124f2552142102111d21931531140d40950550000656) (l 0x92091c81cb18a18718814a1051090ca08b04b000034c) (l 0x91d34944503d038f39634e35231130f3142d32d02d729528d2912552092121d31941551160d609705700046d8) e) (n (l 0x1038f39134f34e35230f3132d12d02d529029625124a25421220c2141d31d21931541150d509605600006d7) (l 0x1349141139038f39534f35630f30d3142d22d02d72932912922542092131d41951551160d609705700006d8) e e) (n (l 0x1245340f39034f34e35330e3122d12cc2d529428f2962502512121d31941541150d50960560000657) (l 0xe3502cf28f24c24a25120b20a20e1cd1cc1cc18b19115014d10e0cf0900510000552) e e) (n (l 0x114113d03d238f39535035631230e3142d32cd2d72932912922542092131d41951551160d609705700006d8) (l 0xe30f2cd2ce28d28c29024f24b25221120c2101cd1ce18f1501110d10920520000553) e e))) (n (n (n (l 0xf30d30f2ce2cc2d028e28d29124d25220e2092131d01cf1d01911511120d209305300005d4) (l 0x133d039034e35130d3122cf2cc2d529428e29024f2522112111d21931531140d40950550000616) (l 0x1141239234f34e35131030f3142d32cf2d629528e2932502512121d31941541150d50960560000657) e) (n (l 0x134903d139134f34e35231030e3142d02cf2d62952912922492131d31941541150d50960560000657) (l 0x1245039034f34e35330f3142ce2cc2d229128f2962552502532112121d31941541150d50960560000697) (l 0x134903d038f39134e35331230f3152d42cd2d72962902942512552112121d31951541160d609705700006d8) e) (n (l 0x103d139234c2ce28c28b29124d24b25020f20c2121cd1d318e19014f1110d209305300005d4) (l 0xe2cc2cd28d24c24a25020f20a20c1cb1cd18e14e10f0cf0900500000491) e e) (n (l 0x103ce34e30d30f2cc2d028d29225124e25321120b2141d21ca1d318f1901511120d30940540000655) (l 0x71123d039135130e30d3132cd2d228f28e29425024b25020f2151d11d21931531140d40950550004656) e e)) (n (n (l 0x1344f39034f34e35130e3122d02cc2d429228f2962552502532112121d31941541150d50960560000697) (l 0x124143d139035130e30d3132cf2cd2d629528e29124f2522102131d21d31941541150d50960560000697) (l 0xf39035030d3112cc2cf28e28b29325224d24e20f1d01911511120d20930530000554) e) (n (l 0x1551348f39034e35130e30d3112d02cf2d329228f2952542502572162112121d31941551160d60970570000718) (l 0x124503d034f34e35330e3142ce2cc2d529128f2962522502542132111d21931541150d50960560000697) (l 0x60c608600b28b24a24d20c20920a18718714b10c0cc08d04d000c38e) e) (n (l 0x1034e35030f30d3112cf2ce2d228e29324f24a2552142102121d11d31911921531140d40950550000696) (l 0xe30d30f2cd2cc2d228e29324f24a25121020d2101ce1d118f1901511120d209305300005d4) e e) (n (l 0xf39134f34e35330e3122d02cf2d429028c2952522512502111d21931531140d40950550000616) (l 0x1444f39034f35131030d3122ce2d328e28b29325224f2562152102141d11d31921541150d509605600006d7) e e)) (n (n (l 0x103d138c2cd28d24b24a24e20c20a2121cc1cb1d018f18d19114e15010f0d109205200005d3) (l 0x124113d138f39334e35431030d3162d52cf2d12902922522131d31941541150d50960560000617) (l 0x1240f39134f34e35231030e3152d42cf2d62932912902532092141d11d21931541150d50960560000697) e) (n (l 0x1240f34e35030e3112cf2cc2d128e28d29425324f2522102151d11d21931531140d40950550000656) (l 0xe30e2cd2cc2cf28d29024d24a25221120c2101cf1ce18f1501110d10920520000553) e e) (n (l 0x123d03d239138f39335035431130d3152d12d02d72962922932532141d41951551160d60970570000698) (l 0x1034e30f2ce2cc2d329228c29124f24d24e20d2111d01cf1901511120d20930530000594) e e) (n (l 0x103ce34e30d30f2cc2d228d29125024e25321120b2141d21ca1d318f1901511120d30940540000655) (l 0xf35030e30f2ce2cd2d129028c29325124e25421220d20f1d21871931501511120d30940540000655) e e)) (n (n (l 0x1140e34f30f2cd2cc2d028e28c29224e24d25421320f2111d01d11921521130d30940540000615) (l 0xe34f30f2cd2cc2d028e28c29124e24d25321220f2101d01911511120d20930530000594) (l 0x103cf38e30d3112cd2cc2d229028d29425325125220e20f1d01911521130d309405400005d5) e) (n (l 0x144d54503d038f39234e35630f3162d02d529128b29725224d25421320c2111d21871931541150d60970570000758) (l 0x1349141139038f39434f35530f30d3162d22d02d72932912922532141d41951551160d60970570000698) e e) (n (l 0x114123ce35030e30d3112cf2cd2d429328e29224f2552102111d21931531140d40950550000616) (l 0x103d139034f34e35230e3132cf2d529128b29625125025421220c2141d31d21931541150d509605600006d7) e e) (n (l 0xf3102ce2cd28d24c24a25120e20a20d1cb1cf18c18e14f1100d00910510000512) (l 0x144514133d239035230e30d3132cf2cd2d629528e28f2502092121d11d31941541150d50960560000697) e e))) (n (n (n (l 0x114133ce30e2cd2cc2cf28c29224d24a25121020d2141d21ce1d318f1901511120d30940540000655) (l 0x123cf39035030d3112ce2cc2d429328d28e2512092101cf1d11921521130d309405400005d5) (l 0xf39035030d3112cc2cf28e28b29325224d24e2111c81cf1901511120d20930530000594) e) (n (l 0xd2cc2ce28c28f24c24a24e20d20b2101cd1d118e18f14f1100d00910510000512) (l 0x1140f38f34e35030d3122cc2d328e28b29525424f2512102121d11d21931531140d40950550000656) (l 0x134903d139038f39335234f3563153103172d42d12d129424a2532121d41951551160d60970570000698) e) (n (l 0x1245440f38f34e35330d3132d02ce2d229128f29625524c2542102121d11931541150d50960560000697) (l 0x103d134e30e2cc2cf28b29224d24a25321020c20e1cd1d219118f1501110d209305300005d4) e e) (n (l 0x1140f38f34e35030d3112ce2d329228f29425224c25521320b2101d41871911521130d40950550000696) (l 0x1245440f39034f34e35330e3152cf2d229128c29625324b2542102111d21931541150d50960560000697) e e)) (n (n (l 0xe30d30f2cd2cc2d129028d29024f24e25220e2131cf1d01911511120d20930530000594) (l 0x124533d039034e35230d3142cf2cc2d629528e29024f2532112141d11d21931541150d50960560000697) (l 0x1245340f38f34e35030d3132d12ce2d529228f29625424c2542102111d21931541150d50960560000697) e) (n (l 0x1141238d2cc2ce28c28f24d24a24f20c20b2111d01cd1d218e19314f1501110d20930530000614) (l 0xe30e2cd2cc2d028d29124d24a25220f20c20e1cf18719115014f1110d00920520000593) (l 0x92091c81cb18a18718814910a0ca08b04b000030c) e) (n (l 0x1138f39135034e35230f3132d02cf2d429028c2962552512532122121d31941541150d50960560000697) (l 0xf39034f34e3523132ce2cc2d429028c29525124f2512102131d21d11921531140d40950550000656) e e) (n (l 0x1334f34e30e2cc2d128b29024f24c25221020a20e1cd1d219118f1501110d209305300005d4) (l 0xf34f30e30d3102d128b29024e24b25120e20a2131d21cd1cf1921461501110d20930530000614) e e)) (n (n (l 0xf34c2ce28c28d24b24e20b2092101cc1ca1cf18d19114e14f1100d00910510000552) (l 0x1139038f34f30d3122d02cc2d429328d28f24e2502111d11921521130d30940540000595) (l 0x113cf34e35030e30d3132d22ce2d529429029124f2522102111d21931531140d40950550000616) e) (n (l 0x103ce34e30d3112cc2d128d29224a25320b2092101cf1ce1cf1921461501110d20930530000614) (l 0x1245340f38f30e30d3142cd2d528d28b29125024e25321220f2101d41871911521130d40950550000696) e e) (n (l 0x103d038f39134e35130f3122cc2d328d28b2952542502512121d21931531140d40950550000616) (l 0xd30e2cd2cc2d129028c29224f24e24f20d20e1cf1901501110d10920520000513) e e) (n (l 0xe34f30e30d3102cd2d229128e29325024b25421120f2121cf1d01911521130d30940540000615) (l 0x1039034f34e35130f3122d12cc2d429228f29525324e2502131c81d11921531140d40950550000656) e e)) (n (n (l 0x1349138f39034f35131030d3122cf2ce2d52942902972562512532122141d31d41951551160d60970570000718) (l 0xd30d2cc2ce28e24b24a24f20c20a2111d01cd1ce18f14f1100d00910510000512) (l 0x134903d038f39134e35631230f3172d32d02d529428d2942512552112121d31941551160d609705700006d8) e) (n (l 0x124544133ce34e30d3152cc2d528d29324f24a25421020e2121d11cb1cf1901461511120d309405500006d6) (l 0xf34f30e30d3112ce2d228e28b29325024d24f2101c81d01911511120d20930530000594) e e) (n (l 0x81c818d2cc2ce28c28b28f24c24e20d2101cd1d118e18f14f1100d009105100084d2) (l 0x1349440f38f34e35130d3122ce2d429028c29525124b25621320f2111d01d21931541150d509605600006d7) e e) (n (l 0x1441139134f34e35230f3132d02cf2d329228c29625524e2512102121d31941541150d50960560000697) (l 0x1140f34f30e30d3112d02ce2d429228e29525324d24f2131c81d21901921511531140d40950550000696) e e))))

private def tritf_s0 : List Nat := [0x5811a48f8586158f898418b023491f0b0c2b1f13080a0a55223d6295483c60a1483e221560400b023491f0b0c2b1f1308296046923e1618563e26101,0x44c30b08b08909643e2248443e2148443d6841444c30b08aa2658594750344921f0542921eb481a2488f82a1488f88846451c,0x10c0c102ac86060815601510c0c102a28052108f8151108f9085695504303040a8a48a631c69e5185a03924280aa00a2061000e0a8248a631c69e5185a039242802a08a2061000e0282061808465245318e34f28c2d01c92015001440c2000c11840c30108ca48a631c69e5185a0392400a02288184001a061808464018,0x50c2d10a442430872861688522121843800c3408c8c7a408c8c7c8c2222244044fa185a2148848610e0440d023231e9023231f2308884910113e8616885221218438d023231e9023231f2308880204946111444661119,0x48c23c8621108f6128444fa08642110846801c43108847d0942227d04321088423418e21884423e84a1113e82190844211a087113422c9e93422c9f410c8422108d0a3889a1124f49a1124fa08642110846841c,0x5534901d13cd2cc2893881941050c20405d6004c8c0d082420cc82aaa104841990555090b422908c4423292682238c6965187927100a820a0061001e08c249a088e31a59461e49c400a082821840078030994525198451111d,0x2caa89109a079871a5a2512b8c38a206102000264946611844511121,0x2a4185051415e2243110a44309090a89a292041e69859c494386304288080b2a00d8640a268a481079a61671250e10c18a20202ca803611029814606a414105448c0d482820a8912148861211d4914d038734b3cc24a0481801440c2005c11c4914d038734b3cc24a0081811440c2005c01c45349034f38c2c92072860c2040144002c81c,0x82279c61a59251038a3081849a408000fa9814606a414105148c0d482820a29121488612115,0x1020a289f09092232888521189053e0459053e05112142108c4829f022c829e210a0a2228105144f848651109,0x2884164f85053851082c9f0a0a728981251611f2884164f85053844c0928b0c78688841443e4841443c4841443e1044643d88152334a2c278928b0c7c4a210a788a6181251618f0d0921503cd2cc20a24e1c64430444c0554009c10c0921503cd2cc20a24e1c64430044c1554009c00c42c2126945860f9a51610f1251610f8944490f49055892420a1e51082c9f0a0a684945863e1444493d1210d42888927a2421a20421610949082c8794420a07c4a22407a4420a07af12484143e111850534d28b0c1e928b0c1e24a2c21f12888a1ea24945860f1251610f8944450f51428888a7a242221842211484625115,0x22214884391124241e9124241e088a508188885221094103110a4421c9042221488424248898120f4898120f4445296102c4888c7a44888c7a4c888c790c2a4a8816244453d2244453d2644453c851565040b122229e9122229f1322229e4288102205891110f4891110f8991110f210418010444291086a2192193d2192193c1911248311124241e9124241ea40a508188885221092c342887c4490c87a4490c878c82b48864864f4864864f1884452080c20420c883110a4421c8892120f4892120f92052820c44490907a4490907a222240a4884188852210d102142090830c0a68841860534d08a4231288aa088c78a49461059c39a0a4200184015822882231e29251841670e6809080861005600a2651894521119,0x28811203e4811203c4811203e2585103e2445103d791290a21f1348a21f220aca2691913e2148513e51111,0x11088f22111e58711348c29e90a4229e42881023889a4610f4852110f21041801c44d230a7c42908a790a21418e22691843e2148443c8410e08711088c92521143e2691143e1415e44d230a7a42908a7a8a2024948450f89a4450f8505791348c29e90a4229ea2880820008c2211195135514903ce34c2ca2481801c11440c200cc0185535114903ce34c2ca2481831c214404000cc3185535114903ce34c2ca2481821c314404000cc218,0xa2692239e51a716612810a8c28818408001ba25188452111d,0x110d2889f1328889e9328889e348811224f4811224fa24478620,0x222148869111e5d655425349140f38d30b2872061440c204000fc91c,0x4442910912aa2cba68a481e71a61459001208610e30a20086010222148848955165c84d14903ce34c28b2410030871851003f048155165c84d14903ce34c28b2400430871851003f00809205545d64d14903ce34c28b2032420401c6144010c3205545d64d14903ce34c28b2022430401c6144010c220,0xb2a4a6a2261e81a71691428838cb90184080023a255885521525,0x9207a231a5184167123aab0200a206128980968606141450555108a4230888ca481e88c69461059c48e080288184a2601d82309207a231a51841671238008a2061289807600c25818605241494302920a4a51148861111d44f40e1cc2ca34824318214404000bc31c44f40e1cc2ca34824218314404000bc21c,0xa221414f2491414f9084085124a31e5104231f2093289f2093089e122882118f9049944f9049844f09,0xd1528c1e91528c1f42088c1f22088c1eb468a9449f063454a20fa454a20fd082220fc882220f852e0812c1a2a5183d22a5183e8411183e4411183d640a8a4a0a9a041a71251858c39e202a801060298808824a0a9a241a71251858c39e182a80108029860890a8a0a2669c41849459e30e080206a8402980088845211844511115,0x248929110f4929110f4861110f51041801044308927a4308927c2422c38822184493d2184493e1211e18411252229e9252229f10c2229ea288506208929110f4929110f8861110f510438210,0x5534864503ca34b3082473851035020405d6016d0c0a3034409102aa46068812205554a892a3108a4222a9a432280a51a41259878e702206a04000ae08a2690c8a029469049661e39c0081a810202b80288946111444521119,0x2caa83a692051e61c59a4a240c2ae206102000b6844511188452111d,0x20830a0a282bca0464118885221215545924c840f30b38d44a2411c600510308063048155164932103cc2ce3512890071811440c2018c020,0xaa899092279871a5168123ac30a206102000ce8945211844511121,0x20659053d2159053c4214146111124a300a87b082420c103020aa984121060818105548512a09f030a309e410c4a292886a4051913e0618513e51109,0x26256493e25520947884b4911f04b4911f0288d0638425a488f825a488f81446821c212a0a27c12a0a279242224254884f9895050f92462415e44b110a7cc4a910fc0a23218810950513e0950513c92111212a4227cc4a8287c923120ad22584853e6254847e091814464210,0xb284a21f12c4321f0444321e320af16508513e0a66193e0962193c62119,0x12820c89f0a08289f2821289e244145044f8144844f284428710,0x2aa692281e6987105944a838c28818402eb00f6a051414f9051414f9086111054b124a27c2824a27a9140a2792820a27870c08a051414f9051414f908611105,0x4908a4431e2483089f0a44889f0240889e04b0820490613c8911853c9214844195100933d419140b30d1c928848e1035401415d601ec31024889227a890c227912224c78102202124184f2244494f24844514844180104222126658618fa044224f9044224f48861110e48424a2792508a278a308a27892a186658618fa044224f9044224f48861110d542108884a68a0a0c91e69661251039c284a80206080fe2842688c81e92869859449c390004288a86080fe0042689ea0c92069661251039c204a80286080fe20422914a46211484611119,0x10888b04a25a13e4481913e2112513d84a2513c7801440c888a7a0c888a7c2430888d10281289684f9150644f8844944fa128944f1e0c502512d09f2220c89f1089289f4251289e3c10a20644453d0644453e121844468714,0x154d140f1d230b28e24d2065021440c1017580874b022c0c2828a0c082aa16061414506041554422908c8222088ca689e82438c61459271a402a0428818004182309a27a090e31851649c69002810a2060810600c26118845211a4452911d,0xb2a9a4890a1e71a6168144ae20e30a184080043a21148461118a4529121,0x2283420c502940af2111444621148448544d23d044830b28e3491c3144182040595023c32051348f41120c2ca38d2470851060c10165408f08814a0c2828a0d0828c0a8a1414506841460545088a2229088ea499e82268e61459c48240a20c0061011608e2499e82268e61459c48040a20c0861011600e18816105691222421f028b102c20af2ab04911210f814588161057945822088a4792294247a442450810ab0454465348419038d30b2893c81d15455940c204001dd51822a2329a420c81c69859449e40e8a82aca86102000ee4544654181134903cc2ca38d2481d118314204055401cc3181134903cc2ca38d2481d118214304055401cc2181124d03cc28b34e2472111811400c255401cc1181124d03cc28b34e2472111801410c255401cc0185222224a12220fa548890f2848890f562a110f4848890f22056842b10a1ea2b10a1ec40b082aa562a118f2952224f4952224f22469111511222427a4422a27a2a2a888c8620a44445348f41130b28e3481c91021460c10006f084124cf41130a2cd3872091011460030806f044124cf41130a2cd3872091001460430806f004081c,0x92281079c69651260e30a988184080049aa516846811494521121,0x44429287a4429287c102b48899659f4899659f894606119,0x8889620f4889620f9605791130cb1e9130cb1f09088a2248413d2248413e061884468710,0xaa899092069879c5a251238cb0a2061020013e89552552155449321030d38f44a2c91471060c2040026c52055449321030d38f44a2c91071460c2040026c420,0x431232c7d2329247b2c3290851195a487e1891963e9194923d961948428308,0x8586121125944d75524503ce2cd30a1011402481c60c2029c1105944d75524503ce2cd30a1001412481c60c2029c0105d44d65524503ce2cd30a1031422481c6040029c3105d44d65524503ce2cd30a1021432481c6040029c210,0x155084d240d30f38b291247185117583081000ab44a292890aaa2642481a61e71689448e32c28818408004f8e408945251215544d24503ce34c2ca2481871440c2040028c62055449345038f30d28b2481441c60c2040028c52055449345038f30d28b2481051c60c2040028c420,0x2211484458a2430c9f1288921e9288921e4c8af0e282122918f8844484f4844484f2184784144890c227c4889227a488922792222430a22914a46111884521121,0x8c0c0830a0a282bc804501188452112555459345224f34e3102ca0481c6005103080b3049155164d14893cd38c40b2802071811440c202cc024]
private theorem tritf_ok0 : verifyRange 24 65808 tritf_gt 0 tritf_s0 = true := by decide +kernel
private def tritf_s1 : List Nat := [0x2aa268a44a071a61679442c30e28818408005ba611a445291884521125,0x14c0b1030c0a302820ad12218485121194133d120d18c28b3890474801445540c202ec1184133d120d18c28b3890074811445540c202ec0184cf45020c2ca38d1c62520c204014455402bc7182d02320b082940a4829a19058414a052414d0c42b08a44290892a281e91c69859449038c98a2061020003e4a15245494891140f20e34930b2851c64840c2040025c5244503c838d24c2ca107192143081000971090912a44289090a9815904641410569448a8c2230a4423280a22268c49461c416782380a24aa6184035823080a22268c49461c416780382a24aa61840358030888612146850a1154443090a34285088a0a2228869c49851641e30e9a4080b2a184033a9815904641410544b208c82820a8a5918646891488465044414d18928c3882cf0474d20030805f0461044414d18928c3882cf0074d20430805f00605104443090a3428508aa22184851a1428444920,0x24b232c7ccb232c794424908726246587d0454044a2124845850c4d3214c794c3090a2433108890849453d90a2503c6612503d45191457934c8441f0c0b282440a8a1811013e6120493c4914044a2116094151012ca912a24b4c8cc4a3a6194484f9219848f1189204f28849210e290cc247cc24432794430c8b0228088aa6122193ca21864581140445441c4d321107d3030c09102ca0a8a6990a63e121448662111,0x4924329f32490a9f128c0c2348294608f8259284f898642115,0x141134903ce34c2ca2484471850c2595040031c8c30311f312b0c9f090c32290888a6256193e121864521111,0x10a18913c4295193e6255193e2218484489248509e8429289f0c8c091f110c2425088690852513e1918123e2218484a110d,0x12422088b089884a3e09884a3c4a124846801410a308a794c2c28c8a21418a08518443ca6161064410e08513242249e40908a1f00908a1f0c0b282ac30a1261a4844484c22c9e4429109f28c22c9e49088222c0881261a48444220c489f1093311e3089289f1109242344261124f1214884f9461124f88849211044542429109f28c2249f11092422088a8020a268a03a4718696794490206a8c2840800678620a268a03a4718696794490204a8c2860800678420898622140860211d4d441148738d30f2ca209044146003080cb047135104521ce34c3cb2882401051810c2032c01c,0x20a61963e221848469222c311eb08c4430908f08308298658f8886121192c3108c7c2c32cc7c2244a478cc2048161961f5846221848474718,0x11109242448262118f11862212484680204cc908c788c311092423419026648463c46188849211a08812c2c4424909120988863e68588849211a048104c4431f342c4424908d00403102221408626180847544d51d048f38d44c2c92811885801440c2035c11c4442810c4c30108ea89aa3a091e71a898592500310b0228818406ba221408626180847401c,0x1351244f40c38b2872483461050c2595040035d4ccb0c9f0c8a2a2828c0a2a2a665864f864515141460515120cb3288ea622478689871650e49081a32c284aa8080063a9996197d92181546510d220c0c47d22a8327ac2309088a9154193d61184844431c,0xa314909e8294909f0330d31ed30c422145819859f888522194861211d,0x330c281e32d22a1e920ac03280af1151854485181456530a882a3a22292678e61459c4a041a08c280106aa8071823822292678e61459c4a041a00c282106aa80718038458462194461611124c30a0790830a0789108a07a482b00ca02b44544851854605155452222c7882a3a108116118865118584454948921e5228921f2848921e440c902c20ad11521223ca4a4493e5094493c461948425284b329f2488ca21a4586511858444610,0x26151993e21111845902a3321e310cc82bc10a26151993e21111845530a30c9f110c2430c8a422229851864f8886121864521111,0x4d2cccc7cb24ccc78526966487e5926487e26149846860848890447c893042789431108b08104145661f9a59921f9649921f8884585082303040cb22aa5185488f4145488f9185488f9898590f8885683542303040cb22aa5185484f4145484f9185484f9898590f8845688c0c1032c8aa84a8888522140860211d4d441148738d30f2ca209044146003080eb047135104521ce34c3cb2882401051810c203ac01c,0x26161a63e12188840902c2449e250ac43088c4223420026161a63e12188840530b0d31f4c2c2431108320586987d62184462111a181130b0d31f4c2c2431108082008161a10f8886121a1041902c3421f110c2434208300088161a61f5886111884464600,0x12852289f124a289f2888d225144a3e5120513e111884478818,0x820c483020a5104189060414a4d21111540e18a3493073cb2120c50975944c1000f70d21111540e18a3493073cb2120850d75944c1000f70920ca8a0a24a8c0a2aa88882a70c51a4983967901a42ac128982001e61aa19514144951814555111054e18a3493072cf20248558351304003ccca8a0a24a8c0a2aa12a196511547501113861ca24d3083cb0521405130c203bc11c40444e18728934c20f2c04850544c3080ef0070830c22303088a222031c69651261e40e18a904982001ce188106184460611144440638d2ca24c3c81c21520d3040039c830c22303088842042464118a4609119,0x4222888cd223c6225518f9148884f214511124846811c4222888cd223a6125518f9148484f248512111451111a0071424aa31f2290909e490a242228a2223418e28495463e4521213c921448445144446821c,0x44925247a4925247c4432908920884863d0884863e4119a4498710,0x9342911f4910d11e890c242248411125f4486185848448710,0x1292c2c28b091161106449941d354921238c34b40f44a18100511758308107049141d354921238c34b40f44a18004511758308107009151d350921238c34b40f44a183085117581001070c9151d350921238c34b40f44a1820c51175810010708906205541d349020f30e34b44a2451845d60c2040040c5205541d349020f30e34b44a2441855d60c2040040c42042c28b0cca23a8544848f4544848f65064815a44890907a4890907c402900cc42bc32c21512123d1512123d94192056461c42c28b0cca23aaa89a43a079871a8964144ac30a206102001fe858516199447481c44a2928c902b48a61910f4a61910f98862015e1961128a4a3240aca055858516199447491c,0xa269128a079a61671439032a288184080085a115445699125,0x10a90c41e8a90c41f2c0c902b48921880f4921880f988520188862015e19610a90c41e8a90c41f2c0c902b218861614584450a90c41e8a90c41f108cb03240ad062185851611140a2320c2a28a89082b48a61458f4a61458f21949461014410a90c41e8a90c41f308cb03240ad21858585161112040310c2c28b0c8822c86546218156161458444910,0x22a18663d2a18663e461518449150c331e950c331f230a8c2248a84488f4a84488f9446165261840510,0xb2aa2642291e69c62059448eb8c28818408008b992199161514544844240c91f14b2931e94b2931e4308921511947d1511947d111918474620,0x22496893d2496893d1815e4528c0c7a528c0c7a0c30c894224c32e21525a27d1525a27e56199464611d,0x21614584690a42231e8a42231ec32c0ca4420c22448443d2448443e11192466415e1c610aa4321e8aa4321f088cc82bc40c21918595165255955124c94503ce34c2c82851871030810011f1491655449325140f38d30b20a1061c50c2040047c424,0x65861514544890a4b0b1e8a4b0b1f032c3230b0950a408525848f4525848f81961918484a8420,0x42c28b08d2caa4a0c9a281e71a61650a3ae2124061020024e28c216145846565525064d140f38d30b2841d71492030810012742c28b08c8830b2aa2692281e71a61648c51038a2061020024648c2caa89a48a079c69859031448e2881840800919030961648585851611e5954941911d034f39330b2855c42480c2040045c51c5954941911d034f39330b2845c52480c2040045c41c490b0b0a2c232b2a9283229a079a71859438a2124061020023628c2caa4a0c8a681e69c61650e20a49018408008d883038c096185851619104790aa4311e8aa4311f310c202bc48e096185851619104750aa4309e8aa4309f308c202bc258616145864411d2070a18,0x2899092279c6985a051238c288b2a184080095a11144448544d22113ce34c2d02891c6545103081001131c81088a22242a2691089e71a61681448c3aa288184080089a1114444846205134523ce40d30b2881491071830810010f148144d148f39034c2ca2042451c60c2040043c420,0x49140f38c2cd2891c81851030810144c12f2103220c303040a4a44186060814920a34888ea07a271839651a49008c00a206101f608e207a271839651a49000c08a206101f600e1e92271081469839219612a30202898a201b62256651213d244e40828d3072432c10860144c5100d30480f49139020a34c1c90cb002181513144034c0202223440d302927a48a071859468e48640230402628806f82904446881a60524f49140e30b28d1c90c80060814c5100df2223440d302920242185421644582143431c,0x3cb30a2481071850c238d04045004cc840a8830c0c1027a51061818204f4828ca221a89879619439048a308004802aa871a9a406d919112464913d44c3cb2831c824518401008150e353480d340f08c889232489ea261619428e41230801e7048026a69018671e2261619428e41230801e6848027269018669e111112065814509032c0a2a1854214a2124860850120a2288ca221a1254891150031448c9230a098a4918504c48c8c3222271650628e41230861a102020780462505141a404e48a0d20272524619131428a1a848454310,0x9a488c81e71a61651240eaaca0a20610200096898622148846534911873ca34e2cc250215505103081000371c61130c4429108ea261888522119,0x45018f34a24c2c83871444d20c204004ed128a4a30a88ca251494615119,0x11290c81e9290c81f100ad22444047d2444047e265849662148847845844a43207a4a43207c8a3100af0cb08889620f4889620f9105551108229e9108229e9108b22889223d2889223e26584952211d11511112c41e9112c41f220aaa261498612119,0x248a032669471660e79242eb2aa0a206102001568605181210535244641334a38b30724f2055845540c2040027c54c43028c090829a92232099a51c59839279022c2aaa061020013e860518121053444c44c29308ca488c80e6945987127902a62281840800a18a308985261194911901cd28b30e24f2044c55030810014344c29308c8830898622148860211d,0x1090a243130a4c22c8884620f4884620f8885785104242890c4c293088a2584913d2584913e461844478610]
private theorem tritf_ok1 : verifyRange 24 65808 tritf_gt 46 tritf_s1 = true := by decide +kernel
private def tritf_s2 : List Nat := [0xaa89a442279871a5948123ac30a2061020029689452518544854909243130a4c2248951220f4951220f8885685105242490c4c29308aa9212486261498444620,0x8945251854489130a4c34909242243102251494615121,0xb288d09e3088d09f4909422148612494f1912494f1922494f9884085082ca234278c223427d2425088486165193d6065193c9110d4a244507c22445079323088c502a49444444f8444444f4885111114089230faca234278c223427d2425088484181859464f5819464f2444350a23249e4d44929f0c24929e3224929f310c9220411869212844248c89243e488868a188845211944611119,0xc230cc7ac030cc7a4431108106118663d6018663d22188841900c330be3088cc3eb008cc3f1088d0c0866449918844688040400308c331eb00c331e910c442024991984f992a484f848a484f1246484f9926484f1224c8cc27cc952427c245242789232427cc9324278910201844661f5804661f884465300c331ec3090c2910c4420c40c0c004522658f8046624f992a484f9926484f624448800,0x4944113c630e34b24a1c81531030965410015b4aa2828c2a3028a8905185460515142aaa0ac0aa3a8a091e30e61a59c5124022a62001840ab82388a091e30e61a59c5124002a62021840ab80389545051854605119,0x830ac89e310c4c29308d22599223d2599223c961488458718,0x85851611a5541922133ce30d2902d12471561170c2040058c51842c28b08caaa0c99091e718696814892388b0ab86102002c686161614584644182902240c2828a0ad0e309446211484611121,0x4a830a0c082820ad2151814465244f41318c34b389288547505103081001675461244f41318c34b38928850754510308100167506114d03d204c38d2ca2462075801445540c2056d2a2c08b0a2a08a0a08c254185060414105350a0c082820a6a15181446513d048e34c2c92881801c11440c2057c01848f41138d30b24a2060c70851010015f0c6123d044e34c2c92881821c3144040057c218,0x44851227a0a310894c22c964a924f48561911d,0x8512460f8112460f4605690a220c9f02220c9f490942224aac25841213e1841213e92128444865812222a8884844f218692128444831412222aa2680e92259c69851241e28422a3060800b784289a880e92259c69849441e28222a3001840b782289a880e92259c69849441e28022a3021840b780289444444f8444444f44861514444690a23423f0223423e4888a8828884521194461111d,0x10892131f0092131e910c442049121264f8121264f885498700,0x11089122112218812c2c4224429025858844884205955174934113ce34c28b2012401c61440c205dc1205955174934113ce34c28b2002411c61440c205dc020,0x135524501cd3ce30b2882541851030975810017b20a32a8c2a3028aaa551854605155282b0aac0aa429229a039069c61e594482a0c00a206102e6090248a680e41a7187965120283022881840b98040414655185460511d,0x21614584890b0a2c244310258585851612214812c2c2c28b09108408845211944611125,0x2141450484181057930888223a8a078ca0e61651a71242caa690a20610200306b0e2281e32839859469c490aac9a42881840800c1aa3882878c88261a594712390b809a4288b2a1840bda145451484581141411c42828a09083020a8a141450484181054530888223a81e32269661471240e0029a42881840bf803889e32069661471240e1849a42880800bf863889e32069661471240e1069a42880800bf84389446161458465140f18d2cc28e2481474840c204005ac5184a230b0a2c2328a078c6966147124083a4286102002d69446161458464418,0x40f38734a3092c81911440c2040061d028a0a23a81e72250e61a48c5909a428818408009da9418105041455283020a0828a815505581446461c,0x8924309f2308c230a88b26116417e86524951251e08508924309f2308c230a88a91521223e6260923d1244493e6619484288924309f230c2a22a30a22582443e2486183e4418605453122529e8924309e49092a2308c2a22c9041819fa19606544964551d0d4112c1221f12430c1f220c302a28548618f958646111,0x49a22a071469858e792424308b06080aa8063a6659267e91184845488a3089f1249109f110c222128924884f888611109,0x45134123cd38c2c7289211183142040595031d12a3031f052c949f03088a0a59293e06111,0x24861111612430888b2c282929921f2486111160c505253243e490c2222c10a0a21844444b230909f1110909e490c2222c0880a218444449230909f1090909e490c2222c288611111004108888c1f2222241f348c302220ab21112183e4448483d18111054451030c2890a2233108ea692088c39a59871e512406a082840800cb86389a482230e69661c79449012820a1820032e10e21219885121194904d138634b3cc24a2011c40050c2064c1184904d138634b3cc24a2001c40450c2064c018,0x11218123e2182163e6218884088c84a41f2292c41f310c4420c28011218123e2182163e621888414890c091f10c10b1f310c442025808580f1919880f8860480f6105783233109eb04c2c1e890c441f10c0909f240ac91218123e2182163e621888404c4cb089f1111109f310c4430888d11909483e6218896221051400100,0x20a59263d261848622106414b24c7a4c3090c442024941484f8159260f8248620f984579052c931e930c24311080a2589423d6250113e1485213e0121213d2111a1c00100,0x44422888b22211444580140a22c407c88b0207a402480c402ac18a05112203e4448103d2012406201560850930c4c2230c4423282822270c59851a41e39208a02692ca861034608c20a0889c31661469078e4802829a4b2a1840d180309906041410545045410e34b30a3c72091931525410030819f4d41320c082820a8a08a821c69661478e4123242a6a820061033e990604141054525024c33308e888a070e69651841e48c18a1020269033618e088a070e69651841e48c10a1820269033610e2088871668e61431e4122a69020061001630e222188452111141110e18c3cb28d2091c14c54800c2063c9308b22428c4c22308c82208886211484445044438630f2ca3482470121530430818f4442908922310888926111852211244451898464010,0x1348645038d30b3c92881c5115503081001134322b08c4c2930c0c2325846261498606119,0x8a090e31a79859c4944289aca8200a206102568985261118475140648734f30b3892880550144c51030810b0471130a4c22308ea280c90e69e61671251002a0a898a20610216898526111847401c4504861cc34b3883c92955130401440c202bd322c4c293088c23a40e22219846211484465141218e34f30b2892011d3005103081ab0461110cc23108a422328a090c71a79859449000e9822881840d5a2219846211484464018,0x7a281c41a5184963a430610200a2035e213d039120d28c24b1c10060c2144069c120,0x15218103c9486203d2018805394a892a32088519224653c9448453c861548545106002144c2a4302079290c407a403100a69291190609125444815e2a80832792ac0247c54a9088c82985486040f2521880f4806201521290c407c90aaa2a403100a684984925804f88460110d288b2127c122320c88294892a2b451164a9f8a9516148446400c2492c027c4230088689486203c6449503c5486203e2014e0a90c407c90b0a2c4029c126164a9493d2496013e0618846011112492c027c0c3108c0222282562114a560110d1831240ca82aa0a083020a4a54155050418105254a8caa320884a9524613c9562213e2210212a49087aa431128b0200a549184f2558884f8884042c82409f008d022241641204f8046811124c414a92309e4ab1109f110808a0092055412546041492a824a8c082925904818f28460110d142300886a095a546551904424608,0xb0a4a21f292c321f1324321e320af16149513c621998626119,0x144828c7ca5030c7c4a234499616589966111d,0x10a8c4a24485462512208805028d11f0941491f0892491f3088291f130a4c21439010618493e2644493e121984478620,0x4ca84227c532ca27c2c224944611181462111d,0x850608181057922888a30088ea6a2a42439a71889481259e08cb001842880e382389a8a9090e69c62252049678032c08610a2038e00e0a240453e5285853d26112128b0a2c08b0428a8a388445265819661121,0x81861611240290907a02909078903020c282bc00824449913e0511123c9612886261161c408422249f0c0c249e890cc223c30810518045011814621121,0x254155044818105794a8caa2a0888221a12098c69819449c59039ea8a22ca020248839ea860482631a60651271640e7a8288b2a0809220e7a81898430269881c49441639e180288bac922aa80e1a54555160451484485050431150a4423298481a70c61651240e78a188080922aa80e58a3098481870c69651240e78818a080922aa80e5883095055414104481810534aa0a082240c0829aa546551104435308600d3103892882c73c30451145d2456541c30942410c4423298468080c61c51259039e18a0a82248aca837e28c2611802031a71449640e786202a0a922b2a0df883095055418105041120534aa0c08282089029a9515545811562124844850152a32a888221a006281110445940888222cb0a04120453e22121440811408240887c442420830028a044411114c211030638a2c91c83c3341140592455501bb044140888222298422060c714592390786680282b248aaa0376a0444111100412a0aa82240c0829a55044818105354a8caa304288221a30616218846911944425008e34c2cf2892071811440d1001b70420b10c423488ca221280471a61679449038c00a2068820db96218846911944424008,0xa426494f984611148844892d0a49f0332889f32aa82a20a8d04205299290f4219290fa426690f860644155210c9487d2133487c303220aaa9099293e2118444341109309f484c929e910cc224888929099a47e1852484250334889f12aa82a20a8c84188545151414605115,0x85851611242c24c27a2c24c2792c33088d0a20844511188452111d,0xa422444f894611149844890d2a49f0488889f02aa82a20a8d042052a5910f4225910fa429110fa506441552112c887d2148887d283220aaa9089113e2518444341109089f4844889e93094a308889290a4447e4452484250488889f0aaa82a20a8c84189546151414605115,0x85851611242c24227a2c2422792230888d0a20944611188452111d]
private theorem tritf_ok2 : verifyRange 24 65808 tritf_gt 83 tritf_s2 = true := by decide +kernel
private def tritf_s3 : List Nat := [0x4a83020a082bc2946151154915101852cc24f38834a1d64c4543081001e35851245440614b3093ce20d2875531160c2040078d51442928b4792ca8b47c44291085214945a3c96545a3e2214884292928a41e48a8a41f110a4421c0040610251654581150450504504a0ca83020a082a29506041410544528c2a22a8a480c79859271069438a0262021840ef802892280c79859271069438a1a62040800ef862892280c79859271069438a1262060800ef84288596115804501119,0x14a46213d0846213e9085113d221848621124442884288c9f484b0c9f088c242224545051854605119,0xa422188fa445111844469150c431f230c2ca4aa912c30a422188fa4451118444641108889f1222489f1089222888c2422c20c2551454505185460511d,0x5083220c2828a09082b4844511121845521d33d140b34a309388140106055503081ef005131d23d140b34a309388143106095501001ef0c5131d23d140b34a3093881421060d5501001ef0851088a2223a444486116243430c7c24230c7c402900ad2e28a11484588052015a58510a2d08a8a2908a0c08a284185051412105550a0a282420aa911121845521d33d140b34c2893881401060540c207ac0144c748f4502cd30a24e2050c4182501001eb0c5131d23d140b34c2893881421060d404007ac2141071088a2223a9a4a1e8a039669461c49028832ca86102001fe850514191062114845448a0c883108a422a2911611144447451c,0x2489e72039859a51242620c286102003e694962914a4475244f3901cd30b2892041850c2040079c41c2283020a082bc29462511949150540630d2ca3893c72164c4543081001db5861245415018c34b28e24f1c85531160c2040076d51844428b4791228b47c44291085222145a3c89145a3e2214884292428a41e3228a41f110a4421c0040610851514581150450504610a0a283020a082a24506041410544528c4a2328a42a071a59851278e40c0262021840eb80309222a071a59851278e40c1a62040800eb86309222a071a59851278e40c1262060800eb8430944604541145451c,0x1148c831e948c831f0b0a2c22c9464188f9421920f8a45060f4a45060f188578510452320c7a52320c7c2c28b088a1522213d1522213e511a84468810,0x14a86063d0886063e90a1063e221a4865210e2950c0c7a110c0c7d21420c7c443490ca4212414615145460511d,0x10a0a283020a082b485851611951355140f48e34c2ca2460081c11440c207fc01855351140f48e34c2ca2460c81c214404007fc31855351140f48e34c2ca2460881c314404007fc218,0xa428914f4186211a484690449089ea0a882b0b2a2ca4c28c25514146151454605121,0x10a0a283020a082bc954616145847545535914123ce34c28b1c02480460c2144081c01c5164d545048f38d30a2c70c9202181005102070c7145935514123ce34c28b1c22480c6040144081c21c,0x9a420e81e71669852249030aaaca06102004169446161458445148c881e948c881f100a402b48881984f4881984f618582110846955845232207a5232207c402900aca581a20644188852215114410c8c8a30b2a2ca3a9a422039c79669852248c40aaa8184080101a1614584452c09102240c442910a921488647d1488647c4211942910c47a2910c478a4a422880c382886511858516111,0x291194442910a2209e90a2209f408c822208890c102844918f9111244f5111244f24441800814223427c8888a27a8888a27d2425088102108845211944551184451111d,0x1551854515141460515e52ab2aad0ab22aa82a42aa892682239069c61e594482b0c288184004260902aa249a088e41a71879651202c30a20610210980409545551854515141460511d,0x1408c822c3090c2348516045411514561148450200608a2c08a822c28ac22908a1c18c11458115045851584521142821842c28b08aa69082a079c59a61489240e32caa818408010590288585161154d210540e3cb34c2912472065955030810020b42c28b08aa690880a79c59a61489240e32aa061020040640a0e28960688192062114845690a23109e8a23109e430ca233088f2ab0960688192062114845650a22909e8a22909ec3090c23ca2c2045411616145845461442c28b088984121060414106141450568b08c423408c8223292679c20a81669889448c02aa1038218410b80309a479c20a81669889448c1aaa1038408010b86309a479c20a81669889448c12aa1038608010b84309616885921616145845451042c28b088a692281e71a61651240838c2861020041e4082692281c79a61651238840c2861020041e38821614584590a21309e8a21309ec30ca231088f2c2885851611542882c27a2882c27ca231088f2a289a4a1e80889c69661449028c3aca86102003f640a2692872022279a59851238a310b2a1840800fd8e2896068819206211484545440c903108a422a286160454116161458444610,0x908d2431088b288a1863d29184462111e1050908d2431088a91844513e2492123e1844513e211844468714,0x4955155895498c450a31f4850a31f1088f02486228518fa428518f884478024,0x2302840c302bcaa8b2692249e71a818594b8040e30228818411180b8b28aa692249e71a818594b8640e30428808011186b8b28aa692249e71a818594b8440e30628808011184b8898646190862212555459349124f38d40c2ca0481c60051030821f049155164d24493ce35030b2802071811440c2087c02459455349124f38d40c2ca0c81c60851010021f0c9165154d24493ce35030b282207183144040087c224,0x85130b1e8482091f48210b1f310c442910870a261623d0a08583e5159883d0904883e90a0483e4815e0c2085130b1e8482091f48210b1f310c44291084a1451513e90a2613d4a19886221544448808,0x85851611e1094c2c7a1114247b11442c7944311089084a6163d088a123d88a2163ca218884488445091f228b041ea28b041f11091028408b2e202881088a123e4516143ca890843d141210584116044011c42c28b08ea89a4a9282271a61e59438042c08c2881841158038aa69284a089c69879650e190b0430a2020045618e2a9a4a1282271a61e59438442c18c28808011584389845611844511125,0x52130ca794c3308c4224888729098693e611484491125844820c52130d2792c3308a42248888a9098653e61188449110d21222527ccc22527c242948cc229089222344261961fa426194f984621124443440c,0x530a0a3108c2223c2891128f8186944f1249144f8481144f8849644f94444801c,0x50892223498aa1e42481869689471230022a382bac18411b8030a0a99e42481869689471230622a384bac08011b8630a0a99e42481869689471230422a386bac08011b84309884444f5884444f448615121447841830c3230c2428908a98891a13ea212844921123112a32794224888c88911113d6211113d12185448511e106011430c3230c2428908aa6a209107a269859c5122803aa20c0861046600a289a09107a269859c5122863aa20c1020046618a289a09107a269859c5122843aa20c1820046610a22258445111984561121,0xa302331e8282331e910c4430908129611987d9211987e211844468600,0x919642589962252a5955174d22903ce44d30b0492070061440c208fc1285955174d22903ce44d30b0092070461440c208fc028,0x418542189862211e4915534083cd38c24b2870141815d61440c2090c01c4d15524083cd38c24b2870d41825d6144040090c31c4d15524083cd38c24b2870941835d6144040090c21c20a3328aca3028aaa6922aa041e69c6125943a832c2881840801138ea84146651594605155282b248cccab3292a69227a041269c61650aa0c38818408011d8a489a489e81049a71859422830e2861020047621226254146651594605121,0x1108a4230888d04492923e2444513d2444513c511484458418,0xa09642588952252a5955d44932903ce44d2cc2412070061440c2092c1285955d44932903ce44d2cc2402070461440c2092c028,0x3442910c242890932aa26b1492279c6a0616480b9008e30a2061049e0122ca26a9492279c6a0616486b9010e30a2020049e1922ca26a9492279c6a0616484b9018e30a2020049e11225659845611844511129,0x10c0a303240a902bc91454511924f45050818b38c28d5925430810051131c253586093d14142062ce30a3554960c20401444c7094d5184403240a903080a202ac921548586051814948610c0a303240a902a2860518192054815a30a3228a8a2328a049ea9640c91c628694bac28898e184080023a4815206101440555240a903080a202aa90c24a0860518192054815148a2a288c927a089071661468c0a400610a2263848e08c127a089071661468c02408610a2263848e00c127a281071661468c1a410200a2263848e18c127a281071661468c12418200a2263848e10c2105441494f45024838b30a3464870c204014406bc62410a1814606481520568428c8a2a288c927a08a640c59c6146aa0a800610a2243845ea8c127a08a640c59c6146a80aa00610a2243845ea0c127a688681071661431a084b00aa828890e1139185861648552143431843028c0c902a40a6a1814606481520534428c8a2a288c927a688481071661431a086a00b2a28890e113918186064815205350c0c902a40a69185248618592154850910a3228a8a23210c2101950554144054893d04555082c638c05328d5d60030851121c0135541080ca82aa0a202aa840654155051015111028c0c902a40a6918192054814d222b228a8a23208c2105441494f40944838b30a3460401c3085101a71890120]
private theorem tritf_ok3 : verifyRange 24 65808 tritf_gt 121 tritf_s3 = true := by decide +kernel
private def tritf_s4 : List Nat := [0x34c14b1ca24838644440f0c2040095d0a8a2a27269829630e49441c2207861020031631c2151454454d3112c53892861c840f1134830810021b43228c8a29a60a5a089238c51c424988786102003e69506145451504d3052d044624728e21210f0c2040079d24041110c8a3228a69879c58c48e50a422220906102003ee95061454514f4f444cd31114e10928b18721240f583081015500b7410a042c3228c8b1228a69898a71230889652439081eaa818408001ba488810404184051014d0083080a2029a820408186051814940a2028c28a8a28888881930d2c538624a2070503c4003081d304612a2c2a28a89c9c2885451511534c3852ca1c920610f4500c204006cca20c2a28a89ca1514544e40a2c2a28a88a882869871630e49440a2207861020031695061514544e50a8a2a27230a2195465475120c2828a0a122418505141424501120c2828a09e9a62629e71259430e210920b22aa81840800a9a47889061414504f4d31314f3892ca1871084505925540c2040054d120c2828a09ea278a5059418405101524300c007a300c0078023400ad24a08601400f4601400f00468015a4541120c2828a0a09a62629e81231650e21c424b22aa81840800a5a48069898a7a048c5943887108ac92aa06102002968a0224185051413d34c4c53ce24b2861c42104915540c2040053d23c34c4c53ce24b2861c42104525540c2040053d13c40f10c0a302040c2829a860518102061414d42aa8aa889a60a70849458c39081e9221840800a3a02069829c21251630e41e8248861020028e788222185451511534c38524a2c710621140f0c204004fc41444430a8a2a22a86451913943228c89ca1211934c38524b28718420f4500c204004fd0a0c3028c09ca1814604e50a8a2a22a855515511146041c,0x2ca2091c63043450c2040096d0c0a302621128b2091c61001410c204dc0102ca2091c610314204004dc3102ca2091c610214304004dc210,0x28f24310204014620738d45030b02fc820c202c20b2027a84058416404f4808b402c80909449e18420231000a3a281c6985809e410610161059013d4202c20b2027a4045a016404846200c82b00b4024a51c48818400228c3906a07985804619056016804e4b00b4027258466011805a11151890320ac02d009291419406401294a0320094a451414474b088c022a11,0x1c60420031442482ca097c3a1d]
private theorem tritf_ok4 : verifyRange 24 65808 tritf_gt 150 tritf_s4 = true := by decide +kernel

private theorem tritf_all {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 65808) (hN : Fintype.card V ≤ 24) :
    ∀ eid < 154, ∀ gb, tritf_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE g.edges 0 0 0
      let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := by
  have h0 : ∀ eid < 0, ∀ gb, tritf_gt.get eid = some gb →
      let g := decodeGoal gb; let res := buildInitE g.edges 0 0 0; let X := buildMask g.nonedges 0
      let sat := initSat res.2.2 g.k 0
      ∀ f, Labelling G g.k res.1 X res.2.2 sat f → False := fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := verifyRange_sound ctx hN 0 tritf_s0 h0 tritf_ok0
  have h2 := verifyRange_sound ctx hN 46 tritf_s1 h1 tritf_ok1
  have h3 := verifyRange_sound ctx hN 83 tritf_s2 h2 tritf_ok2
  have h4 := verifyRange_sound ctx hN 121 tritf_s3 h3 tritf_ok3
  have h5 := verifyRange_sound ctx hN 150 tritf_s4 h4 tritf_ok4
  exact h5

private theorem g5_hrA : ∃ gb, g5_gt.get 172 = some gb ∧ decodeGoal gb = cycleRootA 5 2 := by
  refine ⟨(g5_gt.get 172).getD 0, ?_, ?_⟩ <;> decide

private theorem g5_hrB : ∃ gb, g5_gt.get 173 = some gb ∧ decodeGoal gb = cycleRootB 5 2 := by
  refine ⟨(g5_gt.get 173).getD 0, ?_, ?_⟩ <;> decide

private theorem tritf_hrA : ∃ gb, tritf_gt.get 152 = some gb ∧ decodeGoal gb = triTfRootA := by
  refine ⟨(tritf_gt.get 152).getD 0, ?_, ?_⟩ <;> decide

private theorem tritf_hrB : ∃ gb, tritf_gt.get 153 = some gb ∧ decodeGoal gb = triTfRootB := by
  refine ⟨(tritf_gt.get 153).getD 0, ?_, ?_⟩ <;> decide

theorem g5_ge_26 :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 8) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 5) →
      Even (Fintype.card V) → 26 ≤ Fintype.card V := by
  intro V G _ _ hdeg hno hC5 heven
  have hctx : Context G 280 := context_of_g5 hdeg hno
  have h25 : 25 ≤ Fintype.card V :=
    g5_card_ge_of_roots hctx hC5 g5_hrA g5_hrB
      (fun hN => g5_all hctx hN 172 (by omega))
      (fun hN => g5_all hctx hN 173 (by omega))
  rcases heven with ⟨m, hm⟩; omega

theorem tri_tf_ge_26 :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
      (∃ a b c u : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj a u ∧ (∀ x y, G.Adj u x → G.Adj u y → ¬ G.Adj x y)) →
      Even (Fintype.card V) → 26 ≤ Fintype.card V := by
  intro V G _ _ hdeg hno htri heven
  have hctx : Context G 65808 := context_of_tritf hdeg hno
  have hgt : 25 ≤ Fintype.card V :=
    tritf_card_ge_of_roots hctx htri tritf_hrA tritf_hrB
      (fun hN => tritf_all hctx hN 152 (by omega))
      (fun hN => tritf_all hctx hN 153 (by omega))
  rcases heven with ⟨m, hm⟩; omega

theorem h2_conj :
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 8) →
      (∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 5) →
      Even (Fintype.card V) → 26 ≤ Fintype.card V) ∧
    (∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) →
      (∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8 ∧ c.length ≠ 16) →
      (∃ a b c u : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj a u ∧ (∀ x y, G.Adj u x → G.Adj u y → ¬ G.Adj x y)) →
      Even (Fintype.card V) → 26 ≤ Fintype.card V) :=
  ⟨g5_ge_26, tri_tf_ge_26⟩

end H2Certs

end CubicCert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R6_H1_R1.H2 :=
  CubicCert.h2_conj
