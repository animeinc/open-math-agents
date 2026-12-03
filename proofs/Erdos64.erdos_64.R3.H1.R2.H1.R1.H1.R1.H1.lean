import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card

-- Step Erdos64.erdos_64.R3.H1.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos64.erdos_64.R3.H1.R2.H1.R1.H1.R1
-- Credit: @animeinc

/-!
Verified monotone minDegree >= 3 ZeroDFS certificate proofs for `H1` of
`Erdos64.erdos_64.R3.H1.R2.H1.R1.H1.R1`:
1. Every finite `{C3, C4, C5, C8}`-free graph with `3 <= G.degree v` and a `C_6` has `28 <= |V|`.
2. Every finite `{C3, C4, C5, C6, C8}`-free graph with `3 <= G.degree v` and a `C_7` has `36 <= |V|`.
-/

namespace TFCert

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
  exact3 : Nat
  deriving DecidableEq

def hasBit (M u v : Nat) : Bool := Nat.testBit M (u * 64 + v)
def addEdgeM (M u v : Nat) : Nat := M ||| (1 <<< (u * 64 + v)) ||| (1 <<< (v * 64 + u))
def rowM (M p2k v : Nat) : Nat := (M / (1 <<< (v * 64))) % p2k
def getDeg (deg v : Nat) : Nat := (deg / (1 <<< (v * 3))) % 8
def getNbr (adj u idx : Nat) : Nat := (adj / (1 <<< (u * 24 + idx * 6))) % 64

def addAdjEdge (adj deg u v : Nat) : Nat × Nat :=
  let du := getDeg deg u
  let dv := getDeg deg v
  let adj1 := if du < 4 then adj + (v <<< (u * 24 + du * 6)) else adj
  let adj2 := if dv < 4 then adj1 + (u <<< (v * 24 + dv * 6)) else adj1
  let deg1 := if du < 4 then deg + (1 <<< (u * 3)) else deg
  let deg2 := if dv < 4 then deg1 + (1 <<< (v * 3)) else deg1
  (adj2, deg2)

def updDeg3 (deg deg3 w : Nat) : Nat :=
  if 3 ≤ getDeg deg w then deg3 ||| (1 <<< w) else deg3

def updExact3 (_ _ _ exact3 _ _ : Nat) : Nat := exact3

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
  let (nonedges, bs2) := readPairs nx bs1
  { k, edges, nonedges, exact3 := bs2 }

def checkPairsWF (k : Nat) (needNe : Bool) : List (Nat × Nat) → Bool
  | [] => true
  | (a, b) :: rest =>
    decide (a < k) && decide (b < k) && (!needNe || (a != b)) && checkPairsWF k needNe rest

def checkGoalWF (g : DecGoal) : Bool :=
  decide (g.k ≤ 48) && decide (g.exact3 < 1 <<< g.k) &&
  checkPairsWF g.k true g.edges && checkPairsWF g.k false g.nonedges

def buildInitE (p2k : Nat) :
    List (Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat × Nat
  | [], E, adj, deg, deg3, exact3 => (E, adj, deg, deg3, exact3)
  | (a, b) :: rest, E, adj, deg, deg3, exact3 =>
    if hasBit E a b then buildInitE p2k rest E adj deg deg3 exact3
    else
      let E' := addEdgeM E a b
      let (adj', deg') := addAdjEdge adj deg a b
      let exact3' := updExact3 E' p2k deg3 exact3 a b
      let deg3' := updDeg3 deg' (updDeg3 deg' deg3 a) b
      buildInitE p2k rest E' adj' deg' deg3' exact3'

def buildMask : List (Nat × Nat) → Nat → Nat
  | [], M => M
  | (a, b) :: rest, M => buildMask rest (addEdgeM M a b)

def followCyc (E adj k p2k allk : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, cur, seen, _ => rowM E p2k cur &&& (allk ^^^ seen)
  | s + 1, cur, seen, code =>
    let nxt := getNbr adj cur (code % 4)
    if !decide (nxt < k) || !hasBit E cur nxt || Nat.testBit seen nxt then 0
    else followCyc E adj k p2k allk s nxt (seen ||| (1 <<< nxt)) (code / 4)

def followCycRaw (E k p2k allk : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, cur, seen, _ => rowM E p2k cur &&& (allk ^^^ seen)
  | s + 1, cur, seen, code =>
    let nxt := code % 64
    if !decide (nxt < k) || !hasBit E cur nxt || Nat.testBit seen nxt then 0
    else followCycRaw E k p2k allk s nxt (seen ||| (1 <<< nxt)) (code / 64)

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
        if bs2 % 2 == 0 then
          let bs3 := bs2 / 2
          let cyc' := if Nat.testBit fmask 6 then
              cyc ||| followCyc E adj k p2k allk 4 u (1 <<< u) (bs3 % 256)
            else cyc
          readWits fmask E adj u k p2k allk wf cyc' (bs3 / 256)
        else
          let bs3 := bs2 / 2
          let tag := bs3 % 4
          let bs4 := bs3 / 4
          if tag == 0 then
            let cyc' := if Nat.testBit fmask 4 then
                cyc ||| followCycRaw E k p2k allk 2 u (1 <<< u) (bs4 % 4096)
              else cyc
            readWits fmask E adj u k p2k allk wf cyc' (bs4 / 4096)
          else if tag == 1 then
            let cyc' := if Nat.testBit fmask 5 then
                cyc ||| followCycRaw E k p2k allk 3 u (1 <<< u) (bs4 % 262144)
              else cyc
            readWits fmask E adj u k p2k allk wf cyc' (bs4 / 262144)
          else if tag == 2 then
            let cyc' := if Nat.testBit fmask 6 then
                cyc ||| followCycRaw E k p2k allk 4 u (1 <<< u) (bs4 % 16777216)
              else cyc
            readWits fmask E adj u k p2k allk wf cyc' (bs4 / 16777216)
          else
            let cyc' := if Nat.testBit fmask 8 then
                cyc ||| followCycRaw E k p2k allk 6 u (1 <<< u) (bs4 % 68719476736)
              else cyc
            readWits fmask E adj u k p2k allk wf cyc' (bs4 / 68719476736)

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

def calcRem (fmask E X adj deg deg3 exact3 u k p2k allk cyc : Nat) : Nat :=
  let eu := rowM E p2k u
  let xu := rowM X p2k u
  let sat := exact3 &&& deg3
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

def checkMaskPerm (M permBits mask : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let ok := if Nat.testBit mask i then
        Nat.testBit M ((permBits / (1 <<< (i * 6))) % 64)
      else true
    ok && checkMaskPerm M permBits mask i

def verifyStream (N fmask curIdx : Nat) (gt : RT) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, k, E, X, adj, deg, deg3, exact3, bs =>
    let op := bs % 4
    let bs1 := bs / 4
    if op == 0 then
      let u := bs1 % 64
      let v := (bs1 / 64) % 64
      let bs2 := bs1 / 4096
      if decide (u < k) && decide (v < k) && (u != v) && !hasBit E u v then
        let E' := addEdgeM E u v
        let (adj', deg') := addAdjEdge adj deg u v
        let exact3' := updExact3 E' (1 <<< k) deg3 exact3 u v
        let deg3' := updDeg3 deg' (updDeg3 deg' deg3 u) v
        match verifyStream N fmask curIdx gt fuel k E' X adj' deg' deg3' exact3' bs2 with
        | none => none
        | some bs3 =>
          verifyStream N fmask curIdx gt fuel k E (addEdgeM X u v) adj deg deg3 exact3 bs3
      else none
    else if op == 1 || op == 2 then
      let u := bs1 % 64
      let bs2 := bs1 / 64
      if decide (u < k) then
        let p2k := 1 <<< k
        let allk := p2k - 1
        let (cyc, bs3) := readWits fmask E adj u k p2k allk 32 0 bs2
        let du := getDeg deg u
        let rem := calcRem fmask E X adj deg deg3 exact3 u k p2k allk cyc
        if op == 2 then
          if decide (du + (N - k) < 3) && popLt rem (3 - du - (N - k)) then some bs3 else none
        else
          if decide (k + 1 ≤ 48) && decide (du < 3) && popLt rem (3 - du) then
            let E' := addEdgeM E u k
            let (adj', deg') := addAdjEdge adj deg u k
            let deg3' := updDeg3 deg' deg3 u
            verifyStream N fmask curIdx gt fuel (k + 1) E' X adj' deg' deg3' exact3 bs3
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
             checkPairsPerm X permBits g.nonedges &&
             (g.exact3 == 0 || checkMaskPerm exact3 permBits g.exact3 g.k)
          then some bs3 else none
      else none

def verifyRange (N fmask : Nat) (gt : RT) : Nat → List Nat → Bool
  | _, [] => true
  | idx, sb :: rest =>
    match gt.get idx with
    | none => false
    | some gb =>
      let g := decodeGoal gb
      let (E, adj, deg, deg3, exact3) := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      checkGoalWF g &&
      match verifyStream N fmask idx gt 256 g.k E X adj deg deg3 exact3 sb with
      | none => false
      | some _ => verifyRange N fmask gt (idx + 1) rest

/- Soundness proofs -/

structure Context {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (fmask : Nat) : Prop where
  hmin : ∀ v : V, 3 ≤ G.degree v
  hnoCyc : ∀ (w : V) (c : G.Walk w w), c.IsCycle → Nat.testBit fmask c.length = true → False

structure Labelling {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k E X deg deg3 exact3 : Nat) (f : Nat → V) : Prop where
  hk : k ≤ 48
  inj : ∀ ⦃i j⦄, i < k → j < k → f i = f j → i = j
  edge : ∀ ⦃i j⦄, i < k → j < k → hasBit E i j = true → G.Adj (f i) (f j)
  E_symm : ∀ ⦃i j⦄, i < 64 → j < 64 → hasBit E i j = hasBit E j i
  E_irrefl : ∀ i, hasBit E i i = false
  E_bound : ∀ ⦃i j⦄, i < 64 → j < 64 → hasBit E i j = true → i < k ∧ j < k
  missing : ∀ ⦃i j⦄, i < k → j < k → hasBit X i j = true → ¬ G.Adj (f i) (f j)
  X_bound : ∀ ⦃i j⦄, i < 64 → j < 64 → hasBit X i j = true → i < k ∧ j < k
  deg_capped : ∀ ⦃i⦄, i < k →
    getDeg deg i = min ((Finset.range k).filter (fun j => hasBit E i j = true)).card 4
  deg_zero : ∀ ⦃i⦄, k ≤ i → i < 48 → getDeg deg i = 0
  deg3_ok : ∀ ⦃i⦄, i < k → Nat.testBit deg3 i = true → 3 ≤ getDeg deg i
  deg3_bound : deg3 < (1 <<< k)
  exact3_ok : ∀ ⦃i⦄, i < k → Nat.testBit exact3 i = true → G.degree (f i) = 3
  exact3_bound : exact3 < (1 <<< k)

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

private theorem getDeg_add_one (d w : Nat) (hdw : getDeg d w < 7) (j : Nat) :
    getDeg (d + (1 <<< (w * 3))) j = getDeg d j + (if j = w then 1 else 0) := by
  unfold getDeg at hdw ⊢
  simp only [Nat.shiftLeft_eq, one_mul] at hdw ⊢
  by_cases hj : j = w
  · subst hj
    simp only [↓reduceIte]
    rw [Nat.add_div_right _ (Nat.two_pow_pos _)]
    omega
  · simp only [hj, ↓reduceIte, add_zero]
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hmul : 2 ^ (w * 3) = 2 ^ (j * 3) * (8 * 2 ^ ((w - j - 1) * 3)) := by
        rw [show (8 : Nat) = 2 ^ 3 by decide, ← pow_add, ← pow_add]
        congr 1; omega
      rw [hmul, Nat.add_mul_div_left d _ (Nat.two_pow_pos _)]
      omega
    · have hsub : d = 2 ^ (j * 3) * (d / 2 ^ (j * 3)) + d % 2 ^ (j * 3) := (Nat.div_add_mod d _).symm
      have hle : d % 2 ^ (j * 3) + 2 ^ (w * 3) < 2 ^ (j * 3) := by
        have hgap : w * 3 + 3 ≤ j * 3 := by omega
        have hsplit : d % 2 ^ (j * 3) =
            2 ^ (w * 3 + 3) * ((d % 2 ^ (j * 3)) / 2 ^ (w * 3 + 3)) + (d % 2 ^ (j * 3)) % 2 ^ (w * 3 + 3) :=
          (Nat.div_add_mod _ _).symm
        have hmod_eq : (d % 2 ^ (j * 3)) % 2 ^ (w * 3 + 3) = d % 2 ^ (w * 3 + 3) :=
          Nat.mod_mod_of_dvd d (Nat.pow_dvd_pow 2 hgap)
        have hslot : d % 2 ^ (w * 3 + 3) / 2 ^ (w * 3) = (d / 2 ^ (w * 3)) % 8 := by
          rw [pow_add, show (2 ^ 3 : Nat) = 8 by decide, Nat.mod_mul_right_div_self]
        have hrem : d % 2 ^ (w * 3 + 3) = 2 ^ (w * 3) * ((d / 2 ^ (w * 3)) % 8) + d % 2 ^ (w * 3) := by
          rw [← hslot, ← Nat.mod_mod_of_dvd d (Nat.pow_dvd_pow 2 (by omega : w * 3 ≤ w * 3 + 3)),
            Nat.div_add_mod]
        have hlt1 : d % 2 ^ (w * 3) < 2 ^ (w * 3) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hlt2 : d % 2 ^ (w * 3 + 3) + 2 ^ (w * 3) < 2 ^ (w * 3 + 3) := by
          have h8 : 2 ^ (w * 3 + 3) = 2 ^ (w * 3) * 8 := by rw [pow_add]; rfl
          have hmul_le : 2 ^ (w * 3) * ((d / 2 ^ (w * 3)) % 8) + 2 ^ (w * 3) + 2 ^ (w * 3) ≤
              2 ^ (w * 3) * 8 := by
            have : ((d / 2 ^ (w * 3)) % 8) + 2 ≤ 8 := by omega
            have h2 : 2 ^ (w * 3) * 2 = 2 ^ (w * 3) + 2 ^ (w * 3) := Nat.mul_two _
            calc 2 ^ (w * 3) * ((d / 2 ^ (w * 3)) % 8) + 2 ^ (w * 3) + 2 ^ (w * 3)
                = 2 ^ (w * 3) * ((d / 2 ^ (w * 3)) % 8 + 2) := by
                  rw [Nat.mul_add, h2, Nat.add_assoc]
              _ ≤ 2 ^ (w * 3) * 8 := Nat.mul_le_mul_left _ this
          omega
        have hdiv_lt : (d % 2 ^ (j * 3)) / 2 ^ (w * 3 + 3) < 2 ^ (j * 3 - (w * 3 + 3)) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
            show j * 3 - (w * 3 + 3) + (w * 3 + 3) = j * 3 by omega]
          exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have hpow_eq : 2 ^ (w * 3 + 3) * 2 ^ (j * 3 - (w * 3 + 3)) = 2 ^ (j * 3) := by
          rw [← pow_add, show w * 3 + 3 + (j * 3 - (w * 3 + 3)) = j * 3 by omega]
        have hle_q : (d % 2 ^ (j * 3)) / 2 ^ (w * 3 + 3) + 1 ≤ 2 ^ (j * 3 - (w * 3 + 3)) := hdiv_lt
        have hmul_q : 2 ^ (w * 3 + 3) * ((d % 2 ^ (j * 3)) / 2 ^ (w * 3 + 3)) + 2 ^ (w * 3 + 3) ≤
            2 ^ (j * 3) := by
          calc 2 ^ (w * 3 + 3) * ((d % 2 ^ (j * 3)) / 2 ^ (w * 3 + 3)) + 2 ^ (w * 3 + 3)
              = 2 ^ (w * 3 + 3) * ((d % 2 ^ (j * 3)) / 2 ^ (w * 3 + 3) + 1) := (Nat.mul_succ _ _).symm
            _ ≤ 2 ^ (w * 3 + 3) * 2 ^ (j * 3 - (w * 3 + 3)) := Nat.mul_le_mul_left _ hle_q
            _ = 2 ^ (j * 3) := hpow_eq
        omega
      have hdiv_same : (d + 2 ^ (w * 3)) / 2 ^ (j * 3) = d / 2 ^ (j * 3) := by
        conv_lhs => rw [hsub, add_assoc]
        rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hle, add_zero]
      rw [hdiv_same]

private theorem getDeg_addAdjEdge (adj deg u v : Nat) (huv : u ≠ v) (i : Nat)
    (hdi_le : getDeg deg i ≤ 4) :
    getDeg (addAdjEdge adj deg u v).2 i =
      min (getDeg deg i + (if i = u then 1 else 0) + (if i = v then 1 else 0)) 4 := by
  unfold addAdjEdge
  dsimp only
  set du := getDeg deg u
  set dv := getDeg deg v
  set deg1 := if du < 4 then deg + (1 <<< (u * 3)) else deg
  have hdeg1 : ∀ j, getDeg deg1 j = getDeg deg j + (if du < 4 ∧ j = u then 1 else 0) := by
    intro j
    dsimp only [deg1]
    by_cases hdu : du < 4
    · rw [if_pos hdu, getDeg_add_one deg u (by omega) j]
      by_cases hju : j = u <;> simp [hdu, hju]
    · rw [if_neg hdu]
      simp [hdu]
  have hdv_eq : getDeg deg1 v = dv := by
    rw [hdeg1 v]
    have hvu : v ≠ u := Ne.symm huv
    simp [hvu, dv]
  by_cases hdv : dv < 4
  · rw [if_pos hdv, getDeg_add_one deg1 v (by omega) i, hdeg1 i]
    by_cases hiu : i = u
    · subst hiu
      have : i ≠ v := huv
      by_cases hdu : du < 4 <;> simp only [du, hdu, this, ↓reduceIte, true_and, false_and] at hdi_le ⊢ <;> omega
    · by_cases hiv : i = v
      · subst hiv
        simp only [hiu, ↓reduceIte, and_false, add_zero] at hdi_le ⊢; omega
      · simp only [hiu, hiv, ↓reduceIte, and_false, add_zero] at hdi_le ⊢; omega
  · rw [if_neg hdv, hdeg1 i]
    by_cases hiu : i = u
    · subst hiu
      have : i ≠ v := huv
      by_cases hdu : du < 4 <;> simp only [du, hdu, this, ↓reduceIte, true_and, false_and] at hdi_le ⊢ <;> omega
    · by_cases hiv : i = v
      · subst hiv
        simp only [dv, hiu, ↓reduceIte, and_false, add_zero] at hdv hdi_le ⊢; omega
      · simp only [hiu, hiv, ↓reduceIte, and_false, add_zero] at hdi_le ⊢; omega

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
    {k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (r : Labelling G k E X deg deg3 exact3 f) :
    ∀ l : List Nat, (∀ z ∈ l, z < k) → l.IsChain (fun a b => hasBit E a b = true) →
    (l.map f).IsChain G.Adj
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.IsChain.singleton (f a)
  | a :: b :: rest, hlt, hc => by
    rw [List.isChain_cons_cons] at hc
    exact List.IsChain.cons_cons (r.edge (hlt a (by simp)) (hlt b (by simp)) hc.1)
      (map_chain_adj r (b :: rest) (fun z hz => hlt z (List.mem_cons_of_mem a hz)) hc.2)

private theorem walk_of_index_path {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (r : Labelling G k E X deg deg3 exact3 f)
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
  | 0, cur, seen, _, v, _, hv, hsc, hb => by
    simp only [followCyc, Nat.testBit_and, testBit_rowM E k cur v, Nat.testBit_xor,
      testBit_allk, hv, decide_true, Bool.true_and, Bool.and_eq_true, Bool.true_bne,
      Bool.not_eq_true'] at hb
    refine ⟨[], rfl, by simp, hb.2, ?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        List.nodup_nil, not_false_eq_true, or_false, and_true]
      intro h; subst h; rw [hsc] at hb; cases hb.2
    · simp [hb.1]
  | s + 1, cur, seen, code, v, _, hv, hsc, hb => by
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
    {fmask k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
    {adj u s code v : Nat} (hs : 1 ≤ s) (hfm : Nat.testBit fmask (s + 2) = true)
    (hu : u < k) (hv : v < k)
    (hb : Nat.testBit (followCyc E adj k (1 <<< k) ((1 <<< k) - 1) s u (1 <<< u) code) v = true) :
    ¬ G.Adj (f u) (f v) := by
  intro hadj
  have hsu : Nat.testBit (1 <<< u) u = true := by rw [testBit_one_shl]; simp
  obtain ⟨mid, hlen, hmem, _, hnd, hch⟩ := followCyc_path s u (1 <<< u) code v hu hv hsu hb
  obtain ⟨c, hc, hclen⟩ := walk_of_index_path r hu hv hadj mid (fun z hz => (hmem z hz).1) hnd hch (by omega)
  exact ctx.hnoCyc (f u) c hc (by rw [hclen, hlen]; exact hfm)

private theorem followCycRaw_path {E k : Nat} :
    ∀ (s cur seen code v : Nat),
      cur < k → v < k → Nat.testBit seen cur = true →
      Nat.testBit (followCycRaw E k (1 <<< k) ((1 <<< k) - 1) s cur seen code) v = true →
      ∃ mid : List Nat, mid.length = s ∧
        (∀ z ∈ mid, z < k ∧ Nat.testBit seen z = false) ∧
        Nat.testBit seen v = false ∧
        (cur :: mid ++ [v]).Nodup ∧
        (cur :: mid ++ [v]).IsChain (fun a b => hasBit E a b = true)
  | 0, cur, seen, _, v, _, hv, hsc, hb => by
    simp only [followCycRaw, Nat.testBit_and, testBit_rowM E k cur v, Nat.testBit_xor,
      testBit_allk, hv, decide_true, Bool.true_and, Bool.and_eq_true, Bool.true_bne,
      Bool.not_eq_true'] at hb
    refine ⟨[], rfl, by simp, hb.2, ?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        List.nodup_nil, not_false_eq_true, or_false, and_true]
      intro h; subst h; rw [hsc] at hb; cases hb.2
    · simp [hb.1]
  | s + 1, cur, seen, code, v, _, hv, hsc, hb => by
    unfold followCycRaw at hb
    dsimp only at hb
    split at hb; · simp at hb
    rename_i hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, decide_eq_true_eq,
      Bool.not_eq_true] at hok
    obtain ⟨⟨hnxt_k, hadj⟩, hnxt_ns⟩ := hok
    set nxt := code % 64
    have hsnxt : Nat.testBit (seen ||| (1 <<< nxt)) nxt = true := by
      rw [Nat.testBit_or, testBit_one_shl]; simp
    obtain ⟨mid, hlen, hmem, hnv, hnd, hch⟩ :=
      followCycRaw_path s nxt (seen ||| (1 <<< nxt)) (code / 64) v hnxt_k hv hsnxt hb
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

private theorem followCycRaw_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
    {u s code v : Nat} (hs : 1 ≤ s) (hfm : Nat.testBit fmask (s + 2) = true)
    (hu : u < k) (hv : v < k)
    (hb : Nat.testBit (followCycRaw E k (1 <<< k) ((1 <<< k) - 1) s u (1 <<< u) code) v = true) :
    ¬ G.Adj (f u) (f v) := by
  intro hadj
  have hsu : Nat.testBit (1 <<< u) u = true := by rw [testBit_one_shl]; simp
  obtain ⟨mid, hlen, hmem, _, hnd, hch⟩ := followCycRaw_path s u (1 <<< u) code v hu hv hsu hb
  obtain ⟨c, hc, hclen⟩ := walk_of_index_path r hu hv hadj mid (fun z hz => (hmem z hz).1) hnd hch (by omega)
  exact ctx.hnoCyc (f u) c hc (by rw [hclen, hlen]; exact hfm)

private theorem readWits_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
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
              · exact followCycRaw_sound ctx r (s := 2) (by omega) hfm hu hw h2
            · exact hcyc w hw hbw
          · split at hb
            · apply readWits_sound ctx r hu wf _ _ _ v hv hb
              intro w hw hbw
              split at hbw
              · rename_i hfm
                rw [Nat.testBit_or, Bool.or_eq_true] at hbw
                rcases hbw with h1 | h2
                · exact hcyc w hw h1
                · exact followCycRaw_sound ctx r (s := 3) (by omega) hfm hu hw h2
              · exact hcyc w hw hbw
            · split at hb
              · apply readWits_sound ctx r hu wf _ _ _ v hv hb
                intro w hw hbw
                split at hbw
                · rename_i hfm
                  rw [Nat.testBit_or, Bool.or_eq_true] at hbw
                  rcases hbw with h1 | h2
                  · exact hcyc w hw h1
                  · exact followCycRaw_sound ctx r (s := 4) (by omega) hfm hu hw h2
                · exact hcyc w hw hbw
              · apply readWits_sound ctx r hu wf _ _ _ v hv hb
                intro w hw hbw
                split at hbw
                · rename_i hfm
                  rw [Nat.testBit_or, Bool.or_eq_true] at hbw
                  rcases hbw with h1 | h2
                  · exact hcyc w hw h1
                  · exact followCycRaw_sound ctx r (s := 6) (by omega) hfm hu hw h2
                · exact hcyc w hw hbw

private theorem autoC3_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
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
    {fmask k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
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
    {fmask k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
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
    {fmask k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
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
    {fmask k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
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
    {fmask k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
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
    [DecidableRel G.Adj] {k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (r : Labelling G k E X deg deg3 exact3 f) {u v : Nat} (hu : u < k) (hv : v < k)
    (hnotE : hasBit E v u = false) (hadj : G.Adj (f u) (f v)) :
    getDeg deg v + 1 ≤ G.degree (f v) := by
  classical
  have hle_card : getDeg deg v ≤ ((Finset.range k).filter (fun j => hasBit E v j = true)).card := by
    rw [r.deg_capped hv]; exact Nat.min_le_left _ _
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
  calc getDeg deg v + 1 ≤ S.card + 1 := Nat.add_le_add_right hle_card 1
    _ = (S.image f).card + 1 := by rw [Finset.card_image_of_injOn hinj]
    _ = (insert (f u) (S.image f)).card := (Finset.card_insert_of_notMem hfuNot).symm
    _ ≤ (G.neighborFinset (f v)).card := Finset.card_le_card hsub
    _ = G.degree (f v) := G.card_neighborFinset_eq_degree (f v)

private theorem inside_neighbor_bound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
    {u adj cyc : Nat} (hu : u < k) (hdu_lt3 : getDeg deg u < 3)
    (hcyc_sound : ∀ v < k, Nat.testBit cyc v = true → ¬ G.Adj (f u) (f v))
    (s : Finset V) (hs : ∀ w ∈ s, G.Adj (f u) w ∧ ∃ i < k, f i = w) :
    s.card ≤ getDeg deg u +
      ((Finset.range k).filter (fun i =>
        Nat.testBit (calcRem fmask E X adj deg deg3 exact3 u k (1 <<< k) ((1 <<< k) - 1) cyc) i = true)).card := by
  classical
  let p2k := 1 <<< k
  let allk := p2k - 1
  let du := getDeg deg u
  let sat := exact3 &&& deg3
  let r0 := allk &&& (allk ^^^ ((1 <<< u) ||| rowM E p2k u ||| rowM X p2k u ||| sat ||| cyc))
  let r1 := if r0 != 0 && Nat.testBit fmask 3 then r0 &&& (allk ^^^ autoC3 E adj u k p2k du 0) else r0
  let r2 := if r1 != 0 && Nat.testBit fmask 4 then r1 &&& (allk ^^^ autoC4 E adj deg u k p2k allk du 0) else r1
  let r3 := calcRem fmask E X adj deg deg3 exact3 u k p2k allk cyc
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
        dsimp only [sat] at hsati
        rw [Nat.testBit_and, Bool.and_eq_true] at hsati
        have hdg := r.exact3_ok hi hsati.1
        have h3 := r.deg3_ok hi hsati.2
        have hlt := deg_lt_degree_of_adj_not_in_E r hu hi hEf_iu hadj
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
  have hSE_eq : SE.card = du := by
    have hcap := r.deg_capped hu
    change du = min SE.card 4 at hcap
    omega
  calc s.card ≤ ((SE ∪ SR).image f).card := Finset.card_le_card hsub
    _ ≤ (SE ∪ SR).card := Finset.card_image_le
    _ ≤ SE.card + SR.card := Finset.card_union_le SE SR
    _ = du + SR.card := by rw [hSE_eq]

private theorem updDeg3_sound {k deg d3 w : Nat} (hw : w < k)
    (hd : ∀ ⦃i⦄, i < k → Nat.testBit d3 i = true → 3 ≤ getDeg deg i)
    (hd_bd : d3 < 1 <<< k) :
    (∀ ⦃i⦄, i < k → Nat.testBit (updDeg3 deg d3 w) i = true → 3 ≤ getDeg deg i) ∧
    updDeg3 deg d3 w < 1 <<< k := by
  unfold updDeg3
  by_cases hc : 3 ≤ getDeg deg w
  · rw [if_pos hc]
    refine ⟨?_, or_lt_shl hd_bd (shl_lt_shl hw)⟩
    intro i hi hb
    rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with h | rfl
    · exact hd hi h
    · exact hc
  · rw [if_neg hc]; exact ⟨hd, hd_bd⟩

private theorem Labelling.withEdge {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k E X adj deg deg3 exact3 : Nat} {f : Nat → V}
    (r : Labelling G k E X deg deg3 exact3 f)
    {u v : Nat} (hu : u < k) (hv : v < k) (huv : u ≠ v)
    (hnotE : hasBit E u v = false) (hadj : G.Adj (f u) (f v)) :
    let E' := addEdgeM E u v
    let deg' := (addAdjEdge adj deg u v).2
    let exact3' := updExact3 E' (1 <<< k) deg3 exact3 u v
    let deg3' := updDeg3 deg' (updDeg3 deg' deg3 u) v
    Labelling G k E' X deg' deg3' exact3' f := by
  intro E' deg' exact3' deg3'
  have hk64 : k ≤ 64 := le_trans r.hk (by decide)
  have hnotE_vu : hasBit E v u = false := by rw [r.E_symm (by omega) (by omega)]; exact hnotE
  have hE'_edge : ∀ ⦃i j⦄, i < k → j < k → hasBit E' i j = true → G.Adj (f i) (f j) := by
    intro i j hi hj hb
    rw [testBit_addEdgeM E u v i j (by omega) (by omega) (by omega)] at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact r.edge hi hj h
    · exact hadj
    · exact hadj.symm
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
  have hdeg_cap : ∀ ⦃i⦄, i < k →
      getDeg deg' i = min ((Finset.range k).filter (fun j => hasBit E' i j = true)).card 4 := by
    intro i hi
    have hdi_le : getDeg deg i ≤ 4 := by rw [r.deg_capped hi]; exact Nat.min_le_right _ _
    rw [getDeg_addAdjEdge adj deg u v huv i hdi_le, r.deg_capped hi]
    let S := (Finset.range k).filter (fun j => hasBit E i j = true)
    let S' := (Finset.range k).filter (fun j => hasBit E' i j = true)
    by_cases hiu : i = u
    · subst hiu
      simp only [↓reduceIte, huv, add_zero]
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
      have hcard : S'.card = S.card + 1 := by rw [hEq, Finset.card_insert_of_notMem hvNot]
      change min (min S.card 4 + 1) 4 = min S'.card 4
      omega
    · by_cases hiv : i = v
      · subst hiv
        simp only [hiu, ↓reduceIte, add_zero]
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
        have hcard : S'.card = S.card + 1 := by rw [hEq, Finset.card_insert_of_notMem huNot]
        change min (min S.card 4 + 1) 4 = min S'.card 4
        omega
      · simp only [hiu, hiv, ↓reduceIte, add_zero]
        have hEq : S = S' := by
          ext j; simp only [S, S', Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hjk, hb⟩
            refine ⟨hjk, ?_⟩
            rw [testBit_addEdgeM E u v i j (by omega) (by omega) (by omega)]; simp [hb]
          · rintro ⟨hjk, hb⟩
            rw [testBit_addEdgeM E u v i j (by omega) (by omega) (by omega)] at hb
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              Ne.symm hiu, Ne.symm hiv, false_and, or_false] at hb
            exact ⟨hjk, hb⟩
        change min (min S.card 4) 4 = min S'.card 4
        rw [hEq]; omega
  have hdeg_zero : ∀ ⦃i⦄, k ≤ i → i < 48 → getDeg deg' i = 0 := by
    intro i hik hi48
    have hdi0 : getDeg deg i = 0 := r.deg_zero hik hi48
    rw [getDeg_addAdjEdge adj deg u v huv i (by omega), hdi0,
      if_neg (by omega), if_neg (by omega)]; rfl
  have hdeg3_base : ∀ ⦃i⦄, i < k → Nat.testBit deg3 i = true → 3 ≤ getDeg deg' i := by
    intro i hi hb
    have hdi_le : getDeg deg i ≤ 4 := by rw [r.deg_capped hi]; exact Nat.min_le_right _ _
    rw [getDeg_addAdjEdge adj deg u v huv i hdi_le]
    have := r.deg3_ok hi hb; omega
  obtain ⟨hd3u, hbd3u⟩ := updDeg3_sound hu hdeg3_base r.deg3_bound
  obtain ⟨hd3v, hbd3v⟩ := updDeg3_sound hv hd3u hbd3u
  dsimp only [exact3', updExact3]
  exact ⟨r.hk, r.inj, hE'_edge, hE_symm, hE_irrefl, hE_bound,
    r.missing, r.X_bound, hdeg_cap, hdeg_zero, hd3v, hbd3v, r.exact3_ok, r.exact3_bound⟩

private theorem Labelling.withoutEdge {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (r : Labelling G k E X deg deg3 exact3 f)
    {u v : Nat} (hu : u < k) (hv : v < k) (hnadj : ¬ G.Adj (f u) (f v)) :
    Labelling G k E (addEdgeM X u v) deg deg3 exact3 f := by
  have hk64 : k ≤ 64 := le_trans r.hk (by decide)
  refine ⟨r.hk, r.inj, r.edge, r.E_symm, r.E_irrefl, r.E_bound, ?_, ?_,
    r.deg_capped, r.deg_zero, r.deg3_ok, r.deg3_bound, r.exact3_ok, r.exact3_bound⟩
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
    {k E X adj deg deg3 exact3 : Nat} {f : Nat → V}
    (r : Labelling G k E X deg deg3 exact3 f)
    {u : Nat} (hu : u < k) (hk1 : k + 1 ≤ 48)
    (v : V) (hadj : G.Adj (f u) v) (hfresh : ∀ i < k, f i ≠ v) :
    let E' := addEdgeM E u k
    let deg' := (addAdjEdge adj deg u k).2
    let deg3' := updDeg3 deg' deg3 u
    ∃ g, (∀ i < k, g i = f i) ∧ Labelling G (k + 1) E' X deg' deg3' exact3 g := by
  intro E' deg' deg3'
  let g (i : Nat) := if i = k then v else f i
  have hsame : ∀ i < k, g i = f i := fun i hi => if_neg (by omega)
  have hlast : g k = v := if_pos rfl
  have hk_shl : 1 <<< k < 1 <<< (k + 1) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
  have rLift : Labelling G (k + 1) E X deg deg3 exact3 g := by
    refine ⟨hk1, ?_, ?_, r.E_symm, r.E_irrefl, ?_, ?_, ?_, ?_,
      fun i hi hi48 => r.deg_zero (by omega) hi48, ?_, lt_trans r.deg3_bound hk_shl,
      ?_, lt_trans r.exact3_bound hk_shl⟩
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
        symm
        have h0 : ((Finset.range (i + 1)).filter (fun j => hasBit E i j = true)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj hb
          have hjk : j < i + 1 := Finset.mem_range.mp hj
          have := (r.E_bound (by omega) (by omega) hb).1; omega
        rw [h0]; rfl
      · have hik : i < k := by omega
        rw [r.deg_capped hik]
        congr 1; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · intro ⟨hjk, hb⟩; exact ⟨by omega, hb⟩
        · intro ⟨hjk, hb⟩; exact ⟨(r.E_bound (by omega) (by omega) hb).2, hb⟩
    · intro i hi hb
      by_cases ei : i = k
      · subst ei; rw [testBit_of_lt_shl r.deg3_bound le_rfl] at hb; cases hb
      · exact r.deg3_ok (by omega) hb
    · intro i hi hb
      by_cases ei : i = k
      · subst ei; rw [testBit_of_lt_shl r.exact3_bound le_rfl] at hb; cases hb
      · rw [hsame i (by omega)]; exact r.exact3_ok (by omega) hb
  have hnotE : hasBit E u k = false := Bool.eq_false_iff.mpr fun h => by
    have := (r.E_bound (by omega) (by omega) h).2; omega
  have rEdge := rLift.withEdge (adj := adj) (u := u) (v := k) (by omega) (Nat.lt_succ_self k)
    (by omega) hnotE (by simpa only [hsame u hu, hlast] using hadj)
  have hd3_lifted : ∀ ⦃i⦄, i < k + 1 → Nat.testBit deg3 i = true → 3 ≤ getDeg deg' i := by
    intro i hi hb
    have hdi_le : getDeg deg i ≤ 4 := by rw [rLift.deg_capped hi]; exact Nat.min_le_right _ _
    rw [getDeg_addAdjEdge adj deg u k (by omega) i hdi_le]
    have := rLift.deg3_ok hi hb; omega
  obtain ⟨hdu3, hbu3⟩ := updDeg3_sound (by omega : u < k + 1) hd3_lifted (lt_trans r.deg3_bound hk_shl)
  exact ⟨g, hsame, rEdge.hk, rEdge.inj, rEdge.edge, rEdge.E_symm, rEdge.E_irrefl, rEdge.E_bound,
    rEdge.missing, rEdge.X_bound, rEdge.deg_capped, rEdge.deg_zero, hdu3, hbu3,
    rLift.exact3_ok, rLift.exact3_bound⟩

private theorem need_fresh {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg deg3 exact3 : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
    {u adj cyc : Nat} (hu : u < k)
    (hcyc_sound : ∀ v < k, Nat.testBit cyc v = true → ¬ G.Adj (f u) (f v))
    (hdu : getDeg deg u < 3)
    (hfew : popLt (calcRem fmask E X adj deg deg3 exact3 u k (1 <<< k) ((1 <<< k) - 1) cyc)
      (3 - getDeg deg u) = true) :
    ∃ v : V, G.Adj (f u) v ∧ ∀ i < k, f i ≠ v := by
  classical
  have h3 : 3 ≤ G.degree (f u) := ctx.hmin (f u)
  by_contra hnone
  push Not at hnone
  have hcnt := inside_neighbor_bound ctx r (adj := adj) hu hdu hcyc_sound (G.neighborFinset (f u))
    (fun w hw => ⟨(G.mem_neighborFinset _ _).mp hw, hnone w ((G.mem_neighborFinset _ _).mp hw)⟩)
  rw [G.card_neighborFinset_eq_degree] at hcnt
  have hlt := popLt_sound (k := k) hfew
  omega

private theorem room_contradiction {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask k E X deg deg3 exact3 N : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
    (hN : Fintype.card V ≤ N)
    {u adj cyc : Nat} (hu : u < k)
    (hcyc_sound : ∀ v < k, Nat.testBit cyc v = true → ¬ G.Adj (f u) (f v))
    (hduN : getDeg deg u + (N - k) < 3)
    (hfew : popLt (calcRem fmask E X adj deg deg3 exact3 u k (1 <<< k) ((1 <<< k) - 1) cyc)
      (3 - getDeg deg u - (N - k)) = true) : False := by
  classical
  have h3 : 3 ≤ G.degree (f u) := ctx.hmin (f u)
  have hdu : getDeg deg u < 3 := by omega
  let s := (Finset.range k).image f
  let t := G.neighborFinset (f u)
  have hcnt := inside_neighbor_bound ctx r (adj := adj) hu hdu hcyc_sound (t ∩ s) (fun w hw => by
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

private theorem checkMaskPerm_sound (M permBits mask : Nat) :
    ∀ n, checkMaskPerm M permBits mask n = true →
      ∀ i < n, Nat.testBit mask i = true →
        Nat.testBit M ((permBits / (1 <<< (i * 6))) % 64) = true
  | 0, _, _, hi, _ => by omega
  | n + 1, h, i, hi, hbi => by
    simp only [checkMaskPerm, Bool.and_eq_true] at h
    by_cases ein : i = n
    · subst ein
      have h1 := h.1
      rw [if_pos hbi] at h1
      exact h1
    · exact checkMaskPerm_sound M permBits mask n h.2 i (by omega) hbi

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
    {k X : Nat} {f : Nat → V}
    (ps : List (Nat × Nat))
    (hp : ∀ p ∈ ps, p.1 < k ∧ p.2 < k ∧ p.1 ≠ p.2 ∧ G.Adj (f p.1) (f p.2))
    (E0 adj0 deg0 deg30 ex30 : Nat)
    (r0 : Labelling G k E0 X deg0 deg30 ex30 f) :
    let res := buildInitE (1 <<< k) ps E0 adj0 deg0 deg30 ex30
    Labelling G k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f := by
  induction ps generalizing E0 adj0 deg0 deg30 ex30 with
  | nil => exact r0
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    have hab := hp (a, b) (by simp)
    simp only [buildInitE]
    by_cases hhas : hasBit E0 a b = true
    · rw [if_pos hhas]
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) E0 adj0 deg0 deg30 ex30 r0
    · rw [if_neg hhas]
      have hf : hasBit E0 a b = false := Bool.eq_false_iff.mpr hhas
      have r1 := r0.withEdge (adj := adj0) hab.1 hab.2.1 hab.2.2.1 hf hab.2.2.2
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        (addEdgeM E0 a b) (addAdjEdge adj0 deg0 a b).1 (addAdjEdge adj0 deg0 a b).2
        (updDeg3 (addAdjEdge adj0 deg0 a b).2 (updDeg3 (addAdjEdge adj0 deg0 a b).2 deg30 a) b)
        (updExact3 (addEdgeM E0 a b) (1 <<< k) deg30 ex30 a b) r1

private theorem goalLabelling_of_map {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (g : DecGoal) (hwf : checkGoalWF g = true)
    (f : Nat → V)
    (hinj : ∀ ⦃i j⦄, i < g.k → j < g.k → f i = f j → i = j)
    (hE : ∀ p ∈ g.edges, G.Adj (f p.1) (f p.2))
    (hX : ∀ p ∈ g.nonedges, ¬ G.Adj (f p.1) (f p.2))
    (hex3 : ∀ ⦃i⦄, i < g.k → Nat.testBit g.exact3 i = true → G.degree (f i) = 3) :
    let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
    let X := buildMask g.nonedges 0
    Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f := by
  unfold checkGoalWF at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨⟨hgk, hex3_bd⟩, hEwf⟩, hXwf⟩ := hwf
  have hEp := checkPairsWF_sound g.k true g.edges hEwf
  have hXp := checkPairsWF_sound g.k false g.nonedges hXwf
  have hXres := buildMask_sound hgk g.nonedges (fun p hp => ⟨(hXp p hp).1, (hXp p hp).2.1⟩) 0
    (fun _ _ _ _ h => by simp [hasBit] at h) (fun a b => ¬ G.Adj (f a) (f b))
    (fun _ _ h e => h e.symm) (fun _ _ _ _ h => by simp [hasBit] at h) hX
  have r0 : Labelling G g.k 0 (buildMask g.nonedges 0) 0 0 g.exact3 f := by
    refine ⟨hgk, hinj, fun _ _ _ _ h => by simp [hasBit] at h,
      fun _ _ _ _ => by simp [hasBit], fun _ => by simp [hasBit],
      fun _ _ _ _ h => by simp [hasBit] at h, hXres.2, hXres.1,
      ?_, fun _ _ _ => by simp [getDeg],
      fun _ _ h => by simp at h, by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.two_pow_pos g.k,
      hex3, hex3_bd⟩
    intro i _
    simp [getDeg, hasBit]
  exact buildInitE_labelling g.edges
    (fun p hp => ⟨(hEp p hp).1, (hEp p hp).2.1, (hEp p hp).2.2 rfl, hE p hp⟩) 0 0 0 0 g.exact3 r0

private theorem verifyStream_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N fmask curIdx : Nat} {gt : RT}
    (ctx : Context G fmask) (hN : Fintype.card V ≤ N)
    (hprev : ∀ eid < curIdx, ∀ gb, gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False) :
    ∀ (fuel k E X adj deg deg3 exact3 bs : Nat) (f : Nat → V),
      Labelling G k E X deg deg3 exact3 f →
      (verifyStream N fmask curIdx gt fuel k E X adj deg deg3 exact3 bs).isSome = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [verifyStream] at h
  | fuel + 1, k, E, X, adj, deg, deg3, exact3, bs, f, r, h => by
    unfold verifyStream at h
    dsimp only at h
    by_cases hop0 : (bs % 4 == 0) = true
    · rw [if_pos hop0] at h
      by_cases hcond : (decide ((bs / 4) % 64 < k) && decide (((bs / 4) / 64) % 64 < k) &&
          (((bs / 4) % 64) != (((bs / 4) / 64) % 64)) &&
          !hasBit E ((bs / 4) % 64) (((bs / 4) / 64) % 64)) = true
      · rw [if_pos hcond] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne] at hcond
        obtain ⟨⟨⟨hu, hv⟩, huv⟩, hnotE⟩ := hcond
        set u := (bs / 4) % 64
        set v := (bs / 4 / 64) % 64
        set bs2 := bs / 4 / 4096
        cases hres : verifyStream N fmask curIdx gt fuel k (addEdgeM E u v) X
            (addAdjEdge adj deg u v).1 (addAdjEdge adj deg u v).2
            (updDeg3 (addAdjEdge adj deg u v).2 (updDeg3 (addAdjEdge adj deg u v).2 deg3 u) v)
            (updExact3 (addEdgeM E u v) (1 <<< k) deg3 exact3 u v) bs2 with
        | none => rw [hres] at h; simp at h
        | some bs3 =>
          rw [hres] at h
          by_cases hadj : G.Adj (f u) (f v)
          · exact verifyStream_sound ctx hN hprev fuel k _ X
              (addAdjEdge adj deg u v).1 (addAdjEdge adj deg u v).2 _ _ bs2 f
              (r.withEdge (adj := adj) hu hv huv hnotE hadj) (congrArg Option.isSome hres)
          · exact verifyStream_sound ctx hN hprev fuel k E (addEdgeM X u v) adj deg deg3 exact3 bs3 f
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
                popLt (calcRem fmask E X adj deg deg3 exact3 u k (1 <<< k) (1 <<< k - 1) rwRes.1)
                  (3 - getDeg deg u - (N - k))) = true
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
              exact room_contradiction ctx r hN (adj := adj) hu hcyc_sound hst.1 hst.2
            · rw [if_neg hst] at h; simp at h
          · rw [if_neg hop2] at h
            by_cases hgr : (decide (k + 1 ≤ 48) && decide (getDeg deg u < 3) &&
                popLt (calcRem fmask E X adj deg deg3 exact3 u k (1 <<< k) (1 <<< k - 1) rwRes.1)
                  (3 - getDeg deg u)) = true
            · rw [if_pos hgr] at h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hgr
              obtain ⟨⟨hk1, hdu⟩, hfew⟩ := hgr
              obtain ⟨v, hadj, hfresh⟩ := need_fresh ctx r (adj := adj) hu hcyc_sound hdu hfew
              obtain ⟨g, _, rg⟩ := r.grow (adj := adj) hu hk1 v hadj hfresh
              exact verifyStream_sound ctx hN hprev fuel (k + 1) _ X _ _ _ _ _ g rg h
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
                checkPairsPerm X permBits g.nonedges &&
                (g.exact3 == 0 || checkMaskPerm exact3 permBits g.exact3 g.k)) = true
            · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
              obtain ⟨⟨⟨⟨hwf, hperm⟩, hEp⟩, hXp⟩, hEx3p⟩ := hchk
              obtain ⟨hpmem, hpinj⟩ := checkPerm_sound k permBits g.k 0 hperm
              let f' (i : Nat) := f ((permBits / (1 <<< (i * 6))) % 64)
              have hwf' := hwf
              unfold checkGoalWF at hwf'
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf'
              obtain ⟨⟨⟨_, _⟩, hEwf⟩, hXwf⟩ := hwf'
              have hEwf' := checkPairsWF_sound g.k true g.edges hEwf
              have hXwf' := checkPairsWF_sound g.k false g.nonedges hXwf
              have hex3' : ∀ ⦃i⦄, i < g.k → Nat.testBit g.exact3 i = true → G.degree (f' i) = 3 := by
                intro i hi hbi
                rcases hEx3p with h0 | hmp
                · rw [h0, Nat.zero_testBit] at hbi; cases hbi
                · exact r.exact3_ok (hpmem i hi).1 (checkMaskPerm_sound exact3 permBits g.exact3 g.k hmp i hi hbi)
              have rg := goalLabelling_of_map g hwf f'
                (fun i j hi hj eq => hpinj i j hi hj (r.inj (hpmem i hi).1 (hpmem j hj).1 eq))
                (fun p hp => r.edge (hpmem p.1 (hEwf' p hp).1).1 (hpmem p.2 (hEwf' p hp).2.1).1
                  (checkPairsPerm_sound E permBits g.edges hEp p hp))
                (fun p hp => r.missing (hpmem p.1 (hXwf' p hp).1).1 (hpmem p.2 (hXwf' p hp).2.1).1
                  (checkPairsPerm_sound X permBits g.nonedges hXp p hp))
                hex3'
              exact hprev eid heid_lt gb hgt f' rg
            · rw [if_neg hchk] at h; simp at h
        · rw [if_neg heid_lt] at h; simp at h

theorem verifyRange_sound {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N fmask : Nat} {gt : RT}
    (ctx : Context G fmask) (hN : Fintype.card V ≤ N) :
    ∀ (lo : Nat) (sbs : List Nat),
      (∀ eid < lo, ∀ gb, gt.get eid = some gb →
        let g := decodeGoal gb
        let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
        let X := buildMask g.nonedges 0
        ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False) →
      verifyRange N fmask gt lo sbs = true →
      ∀ eid < lo + sbs.length, ∀ gb, gt.get eid = some gb →
        let g := decodeGoal gb
        let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
        let X := buildMask g.nonedges 0
        ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False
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
          (buildInitE (1 <<< (decodeGoal gb0).k) (decodeGoal gb0).edges 0 0 0 0 (decodeGoal gb0).exact3).1
          (buildMask (decodeGoal gb0).nonedges 0)
          (buildInitE (1 <<< (decodeGoal gb0).k) (decodeGoal gb0).edges 0 0 0 0 (decodeGoal gb0).exact3).2.1
          (buildInitE (1 <<< (decodeGoal gb0).k) (decodeGoal gb0).edges 0 0 0 0 (decodeGoal gb0).exact3).2.2.1
          (buildInitE (1 <<< (decodeGoal gb0).k) (decodeGoal gb0).edges 0 0 0 0 (decodeGoal gb0).exact3).2.2.2.1
          (buildInitE (1 <<< (decodeGoal gb0).k) (decodeGoal gb0).edges 0 0 0 0 (decodeGoal gb0).exact3).2.2.2.2 sb with
      | none => rw [hst] at hrest_all; cases hrest_all
      | some _ =>
        rw [hst] at hrest_all
        have hlo_ref : ∀ gb, gt.get lo = some gb →
            let g := decodeGoal gb
            let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
            let X := buildMask g.nonedges 0
            ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False := by
          intro gb hgb g res X f rf
          rw [hgt, Option.some.injEq] at hgb; subst hgb
          exact verifyStream_sound ctx hN hprev 256 _ _ _ _ _ _ _ sb f rf (by rw [hst]; rfl)
        have hprev' : ∀ e < lo + 1, ∀ gb, gt.get e = some gb →
            let g := decodeGoal gb
            let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
            let X := buildMask g.nonedges 0
            ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False := by
          intro e he
          by_cases ee : e = lo
          · subst ee; exact hlo_ref
          · exact hprev e (by omega)
        exact verifyRange_sound ctx hN (lo + 1) rest hprev' hrest_all eid (by simp at heid ⊢; omega)

end CoreSoundness

/- Context constructors and sun-graph root-embedding soundness theorems for TFCert -/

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

private theorem testBit_eq_true_lt {m n k : Nat} (hm : m < 2 ^ k) (h : Nat.testBit m n = true) : n < k := by
  by_contra hge
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ n)))
  rw [h] at this; cases this

theorem mk_ctx_g5 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 8) :
    Context G 0x118 := by
  refine ⟨hmin, fun w c hc hbit => ?_⟩
  have hlt : c.length < 9 := testBit_eq_true_lt (by decide : 0x118 < 2 ^ 9) hbit
  have hmem : ∀ n < 9, Nat.testBit 0x118 n = true → n = 3 ∨ n = 4 ∨ n = 8 := by decide
  have h := hno w c hc
  rcases hmem c.length hlt hbit with h1 | h1 | h1
  · exact h.1 h1
  · exact h.2.1 h1
  · exact h.2.2 h1

theorem mk_ctx_g6 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8) :
    Context G 0x138 := by
  refine ⟨hmin, fun w c hc hbit => ?_⟩
  have hlt : c.length < 9 := testBit_eq_true_lt (by decide : 0x138 < 2 ^ 9) hbit
  have hmem : ∀ n < 9, Nat.testBit 0x138 n = true → n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8 := by decide
  have h := hno w c hc
  rcases hmem c.length hlt hbit with h1 | h1 | h1 | h1
  · exact h.1 h1
  · exact h.2.1 h1
  · exact h.2.2.1 h1
  · exact h.2.2.2 h1

theorem mk_ctx_g7 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧ c.length ≠ 8) :
    Context G 0x178 := by
  refine ⟨hmin, fun w c hc hbit => ?_⟩
  have hlt : c.length < 9 := testBit_eq_true_lt (by decide : 0x178 < 2 ^ 9) hbit
  have hmem : ∀ n < 9, Nat.testBit 0x178 n = true → n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 := by decide
  have h := hno w c hc
  rcases hmem c.length hlt hbit with h1 | h1 | h1 | h1 | h1
  · exact h.1 h1
  · exact h.2.1 h1
  · exact h.2.2.1 h1
  · exact h.2.2.2.1 h1
  · exact h.2.2.2.2 h1

private theorem exists_third_nbr_ge3 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {v a b : V} (hd : 3 ≤ G.degree v) (hab : a ≠ b) (_ha : G.Adj v a) (_hb : G.Adj v b) :
    ∃ c : V, G.Adj v c ∧ c ≠ a ∧ c ≠ b := by
  classical
  have hcard : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
  have hlt : ({a, b} : Finset V).card < (G.neighborFinset v).card := by
    rw [hcard, G.card_neighborFinset_eq_degree]; omega
  obtain ⟨c, hcN, hcNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcNot
  exact ⟨c, (G.mem_neighborFinset v c).mp hcN, hcNot.1, hcNot.2⟩

private theorem checkPairsWF_of_forall (k : Nat) (needNe : Bool) (ps : List (Nat × Nat))
    (h : ∀ p ∈ ps, p.1 < k ∧ p.2 < k ∧ (needNe = true → p.1 ≠ p.2)) :
    checkPairsWF k needNe ps = true := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    have hp := h (a, b) (by simp)
    simp only [checkPairsWF, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hp.1, hp.2.1⟩, ?_⟩, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩
    cases needNe
    · simp
    · simp [hp.2.2 rfl]

def sunAdj (L a b : Nat) : Bool :=
  (decide (a < L) && decide (b < L) && (b == a + 1 || (a == 0 && b == L - 1))) ||
  (decide (a < L) && b == L + a)

def sunGoal (L : Nat) : DecGoal :=
  { k := 2 * L,
    edges := lexPairs (2 * L) (sunAdj L),
    nonedges := [],
    exact3 := 0 }

private theorem sunGoal_wf {L : Nat} (hL : L ≤ 24) : checkGoalWF (sunGoal L) = true := by
  unfold checkGoalWF sunGoal
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by omega, by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.two_pow_pos _⟩, ?_⟩, rfl⟩
  apply checkPairsWF_of_forall
  intro p hp
  obtain ⟨h1, h2, hlt, _⟩ := mem_lexPairs hp
  exact ⟨h1, h2, fun _ => Nat.ne_of_lt hlt⟩

private theorem mod_add_inj {L a t1 t2 : Nat} (ht1 : t1 < L) (ht2 : t2 < L)
    (heq : (a + t1) % L = (a + t2) % L) : t1 = t2 := by
  set r := a % L
  have hr : r < L := Nat.mod_lt a (by omega)
  have h1 : (a + t1) % L = (r + t1) % L := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ht1]
  have h2 : (a + t2) % L = (r + t2) % L := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ht2]
  have hred : ∀ x < L, (r + x) % L = if r + x < L then r + x else r + x - L := by
    intro x hx
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, hred t1 ht1, hred t2 ht2] at heq
  split at heq <;> split at heq <;> omega

private theorem mod_dist_add {L i j : Nat} (hi : i < L) (hj : j < L) :
    (i + (j + L - i) % L) % L = j := by
  by_cases h : i ≤ j
  · have h1 : (j + L - i) % L = j - i := by
      rw [show j + L - i = (j - i) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i + (j - i) = j by omega, Nat.mod_eq_of_lt hj]
  · have h1 : (j + L - i) % L = j + L - i := Nat.mod_eq_of_lt (by omega)
    rw [h1, show i + (j + L - i) = j + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private theorem mod_dist_symm {L i j : Nat} (hi : i < L) (hj : j < L) (hne : i ≠ j) :
    (j + L - i) % L + (i + L - j) % L = L := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (j + L - i) % L = j - i := by
      rw [show j + L - i = (j - i) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (i + L - j) % L = i + L - j := Nat.mod_eq_of_lt (by omega)
    omega
  · have h1 : (j + L - i) % L = j + L - i := Nat.mod_eq_of_lt (by omega)
    have h2 : (i + L - j) % L = i - j := by
      rw [show i + L - j = (i - j) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem isChain_map_range {α : Type*} {R : α → α → Prop} (g : Nat → α)
    (hstep : ∀ t, R (g t) (g (t + 1))) :
    ∀ (d start : Nat), ((List.range d).map (fun t => g (start + t))).IsChain R
  | 0, _ => by simp
  | 1, _ => by simp
  | d + 2, start => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hsub : (List.range (d + 1)).map ((fun t => g (start + t)) ∘ Nat.succ) =
        (List.range (d + 1)).map (fun t => g ((start + 1) + t)) := by
      apply List.map_congr_left
      intro t _
      simp only [Function.comp]
      congr 1; omega
    rw [hsub]
    have hih := isChain_map_range g hstep (d + 1) (start + 1)
    rw [List.range_succ_eq_map, List.map_cons] at hih ⊢
    exact List.IsChain.cons_cons (by simpa [Nat.add_zero] using hstep start) hih

theorem sun_card_ge_of_root {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N fmask L : Nat} {gt : RT} {r0 : Nat}
    (ctx : Context G fmask)
    (hL5 : 5 ≤ L) (hL24 : L ≤ 24)
    (hshort : ∀ m, 3 ≤ m → m < L → Nat.testBit fmask m = true)
    (hCL : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = L)
    (hr0 : ∃ gb0, gt.get r0 = some gb0 ∧ decodeGoal gb0 = sunGoal L)
    (href : Fintype.card V ≤ N → ∀ gb, gt.get r0 = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False) :
    N + 1 ≤ Fintype.card V := by
  by_contra hlt
  have hN : Fintype.card V ≤ N := by omega
  obtain ⟨w, c, hc, hclen⟩ := hCL
  let v (i : Nat) : V := c.getVert i
  have hv_inj : ∀ ⦃i j⦄, i < L → j < L → v i = v j → i = j := by
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hts_len : c.support.tail.length = L := by
      rw [List.length_tail, Walk.length_support, hclen]; omega
    have hlen_v : c.getVert L = w := by rw [← hclen, Walk.getVert_length]
    let idx (i : Nat) : Nat := if i = 0 then L - 1 else i - 1
    have hidx_lt : ∀ i < L, idx i < c.support.tail.length := fun i hi => by
      dsimp only [idx]; split <;> omega
    have hget : ∀ i (hi : i < L), c.support.tail[idx i]'(hidx_lt i hi) = v i := by
      intro i hi
      rw [List.getElem_tail]
      by_cases h0 : i = 0
      · subst h0
        simp only [idx, ↓reduceIte, show L - 1 + 1 = L by omega]
        rw [← Walk.getVert_eq_support_getElem c (by omega), hlen_v]
        exact (Walk.getVert_zero c).symm
      · simp only [idx, h0, ↓reduceIte, show i - 1 + 1 = i by omega]
        exact (Walk.getVert_eq_support_getElem c (by omega)).symm
    intro i j hi hj eq
    have heq_t : c.support.tail[idx i]'(hidx_lt i hi) =
        c.support.tail[idx j]'(hidx_lt j hj) := by
      rw [hget i hi, hget j hj, eq]
    have hidx := Fin.mk.inj (List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨idx i, hidx_lt i hi⟩) (a₂ := ⟨idx j, hidx_lt j hj⟩) heq_t)
    by_cases h0i : i = 0 <;> by_cases h0j : j = 0 <;> simp only [idx, h0i, h0j, ↓reduceIte] at hidx <;> omega
  have hv_adj_succ : ∀ ⦃i⦄, i + 1 < L → G.Adj (v i) (v (i + 1)) :=
    fun i hi => c.adj_getVert_succ (by omega)
  have hv_adj_wrap : G.Adj (v (L - 1)) (v 0) := by
    have h1 := c.adj_getVert_succ (i := L - 1) (by omega)
    rw [show L - 1 + 1 = c.length by omega, Walk.getVert_length] at h1
    change G.Adj (c.getVert (L - 1)) (c.getVert 0)
    rw [Walk.getVert_zero]
    exact h1
  have hv_adj_mod : ∀ t, G.Adj (v (t % L)) (v ((t + 1) % L)) := by
    intro t
    set r := t % L
    have hr : r < L := Nat.mod_lt t (by omega)
    have hnext : (t + 1) % L = (r + 1) % L := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
    rw [hnext]
    by_cases hlt_r : r + 1 < L
    · rw [Nat.mod_eq_of_lt hlt_r]; exact hv_adj_succ hlt_r
    · have hEq : r = L - 1 := by omega
      rw [hEq, show L - 1 + 1 = L by omega, Nat.mod_self]
      exact hv_adj_wrap
  have hseg_nd : ∀ start m, m ≤ L → ((List.range m).map (fun t => v ((start + t) % L))).Nodup := by
    intro start m hm
    refine List.nodup_range.map_on fun t1 ht1 t2 ht2 eq => ?_
    rw [List.mem_range] at ht1 ht2
    have hmod := hv_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) eq
    exact mod_add_inj (by omega) (by omega) hmod
  have hseg_ch : ∀ start m, ((List.range m).map (fun t => v ((start + t) % L))).IsChain G.Adj :=
    fun start m => isChain_map_range (fun t => v (t % L)) hv_adj_mod m start
  have hex_u : ∀ i, i < L → ∃ x : V, G.Adj (v i) x ∧ x ≠ v ((i + 1) % L) ∧ x ≠ v ((i + L - 1) % L) := by
    intro i hi
    have e_next : G.Adj (v i) (v ((i + 1) % L)) := by
      simpa only [Nat.mod_eq_of_lt hi] using hv_adj_mod i
    have e_prev : G.Adj (v i) (v ((i + L - 1) % L)) := by
      have h1 := (hv_adj_mod (i + L - 1)).symm
      rwa [show i + L - 1 + 1 = i + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at h1
    have hne_np : v ((i + 1) % L) ≠ v ((i + L - 1) % L) := by
      intro eq
      have hmod := hv_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) eq
      have h1 := mod_add_inj (L := L) (a := i) (t1 := 1) (t2 := L - 1) (by omega) (by omega)
        (by simpa [show i + (L - 1) = i + L - 1 by omega] using hmod)
      omega
    exact exists_third_nbr_ge3 (ctx.hmin (v i)) hne_np e_next e_prev
  let u (i : Nat) : V := if h : i < L then Classical.choose (hex_u i h) else w
  have hu_adj : ∀ {i}, i < L → G.Adj (v i) (u i) := fun {i} hi => by
    dsimp only [u]; rw [dif_pos hi]; exact (Classical.choose_spec (hex_u i hi)).1
  have hu_ne_next : ∀ {i}, i < L → u i ≠ v ((i + 1) % L) := fun {i} hi => by
    dsimp only [u]; rw [dif_pos hi]; exact (Classical.choose_spec (hex_u i hi)).2.1
  have hu_ne_prev : ∀ {i}, i < L → u i ≠ v ((i + L - 1) % L) := fun {i} hi => by
    dsimp only [u]; rw [dif_pos hi]; exact (Classical.choose_spec (hex_u i hi)).2.2
  have hu_not_on_cycle : ∀ i < L, ∀ j < L, u i ≠ v j := by
    intro i hi j hj heq
    have hadj : G.Adj (v i) (v j) := heq ▸ hu_adj hi
    set d := (j + L - i) % L
    have hd_lt : d < L := Nat.mod_lt _ (by omega)
    have hda : (i + d) % L = j := mod_dist_add hi hj
    have hd_ne0 : d ≠ 0 := by
      intro h0; rw [h0, Nat.add_zero, Nat.mod_eq_of_lt hi] at hda
      subst hda; exact G.irrefl hadj
    have hd_ne1 : d ≠ 1 := by
      intro h1; rw [h1] at hda; rw [← hda] at heq; exact hu_ne_next hi heq
    have hd_neLm1 : d ≠ L - 1 := by
      intro h1; rw [h1, show i + (L - 1) = i + L - 1 by omega] at hda
      rw [← hda] at heq; exact hu_ne_prev hi heq
    let mid : List V := (List.range d).map (fun t => v ((i + 1 + t) % L))
    have hcons : v i :: mid = (List.range (d + 1)).map (fun t => v ((i + t) % L)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, Nat.mod_eq_of_lt hi]
      congr 1
      apply List.map_congr_left
      intro t _
      simp only [Function.comp]
      congr 2; omega
    have hnd_all : (v i :: mid).Nodup := hcons ▸ hseg_nd i (d + 1) (by omega)
    have hnd : (mid ++ [v i]).Nodup := by
      have h1 := List.nodup_cons.mp hnd_all
      refine List.nodup_append.mpr ⟨h1.2, List.nodup_singleton (v i), fun a ha b hb eq => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb; subst eq; exact h1.1 ha
    have hch : (v i :: mid ++ [v i]).IsChain G.Adj := by
      have hch1 : (v i :: mid).IsChain G.Adj := hcons ▸ hseg_ch i (d + 1)
      have hlast? : (v i :: mid).getLast? = some (v j) := by
        rw [hcons, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat, hda]
      have hcat := List.isChain_append.mpr ⟨hch1, List.IsChain.singleton (v i), fun a ha b hb => by
        rw [hlast?, Option.mem_def, Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← ha, ← hb]; exact hadj.symm⟩
      simpa [List.cons_append] using hcat
    obtain ⟨cy, hcy, hcylen⟩ := exists_cycle_of_ring (v i) mid hnd (by simp [mid]; omega) hch
    have hlen_eq : cy.length = d + 1 := by simpa [mid] using hcylen
    exact ctx.hnoCyc (v i) cy hcy (by rw [hlen_eq]; exact hshort (d + 1) (by omega) (by omega))
  have hshort_u : ∀ a < L, ∀ b < L, a ≠ b → 2 * ((b + L - a) % L) ≤ L → u a ≠ u b := by
    intro a ha b hb hab h2d heq
    set x := u a
    set d := (b + L - a) % L
    have hda : (a + d) % L = b := mod_dist_add ha hb
    have hd_ne0 : d ≠ 0 := by
      intro h0; rw [h0, Nat.add_zero, Nat.mod_eq_of_lt ha] at hda; exact hab hda
    let mid : List V := (List.range (d + 1)).map (fun t => v ((a + t) % L))
    have hnd : (mid ++ [x]).Nodup := by
      refine List.nodup_append.mpr ⟨hseg_nd a (d + 1) (by omega), List.nodup_singleton x,
        fun z hz y hy eq => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy; subst eq
      simp only [mid, List.mem_map, List.mem_range] at hz
      rcases hz with ⟨t, _, hvt⟩
      exact hu_not_on_cycle a ha ((a + t) % L) (Nat.mod_lt _ (by omega)) hvt.symm
    have hch1 : (x :: mid).IsChain G.Adj := by
      refine List.isChain_cons.mpr ⟨fun y hy => ?_, hseg_ch a (d + 1)⟩
      have hhead? : mid.head? = some (v a) := by
        simp only [mid, List.range_succ_eq_map, List.map_cons, List.head?_cons, Nat.add_zero,
          Nat.mod_eq_of_lt ha]
      rw [hhead?, Option.mem_def, Option.some.injEq] at hy
      rw [← hy]; exact (hu_adj ha).symm
    have hch : (x :: mid ++ [x]).IsChain G.Adj := by
      have hlast? : (x :: mid).getLast? = some (v b) := by
        simp only [mid, List.range_succ, List.map_append, List.map_singleton]
        rw [show x :: ((List.range d).map (fun t => v ((a + t) % L)) ++ [v ((a + d) % L)]) =
          (x :: (List.range d).map (fun t => v ((a + t) % L))) ++ [v ((a + d) % L)] by simp,
          List.getLast?_concat, hda]
      have hcat := List.isChain_append.mpr ⟨hch1, List.IsChain.singleton x, fun p hp q hq => by
        rw [hlast?, Option.mem_def, Option.some.injEq] at hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
        rw [← hp, ← hq]; exact heq ▸ hu_adj hb⟩
      simpa [List.cons_append] using hcat
    obtain ⟨cy, hcy, hcylen⟩ := exists_cycle_of_ring x mid hnd (by simp [mid]; omega) hch
    have hlen_eq : cy.length = d + 2 := by simp [mid] at hcylen; omega
    exact ctx.hnoCyc x cy hcy (by rw [hlen_eq]; exact hshort (d + 2) (by omega) (by omega))
  have hu_inj : ∀ ⦃i j⦄, i < L → j < L → u i = u j → i = j := by
    intro i j hi hj heq
    by_contra hne
    have hsum := mod_dist_symm hi hj hne
    by_cases h2 : 2 * ((j + L - i) % L) ≤ L
    · exact hshort_u i hi j hj hne h2 heq
    · exact hshort_u j hj i hi (Ne.symm hne) (by omega) heq.symm
  let f (idx : Nat) : V := if idx < L then v idx else u (idx - L)
  have hinj : ∀ ⦃i j⦄, i < 2 * L → j < 2 * L → f i = f j → i = j := by
    intro i j hi hj eq
    dsimp only [f] at eq
    by_cases ci : i < L <;> by_cases cj : j < L
    · rw [if_pos ci, if_pos cj] at eq; exact hv_inj ci cj eq
    · rw [if_pos ci, if_neg cj] at eq; exact (hu_not_on_cycle (j - L) (by omega) i ci eq.symm).elim
    · rw [if_neg ci, if_pos cj] at eq; exact (hu_not_on_cycle (i - L) (by omega) j cj eq).elim
    · rw [if_neg ci, if_neg cj] at eq
      have := hu_inj (by omega : i - L < L) (by omega : j - L < L) eq; omega
  have hwf : checkGoalWF (sunGoal L) = true := sunGoal_wf hL24
  have rf := goalLabelling_of_map (sunGoal L) hwf f hinj
    (fun p hp => by
      obtain ⟨_, _, _, hpred⟩ := mem_lexPairs hp
      unfold sunAdj at hpred
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpred
      rcases hpred with ⟨⟨ha, hb⟩, h1 | ⟨h0, hlast⟩⟩ | ⟨ha, hpend⟩
      · dsimp only [f]; rw [if_pos ha, if_pos hb, h1]; exact hv_adj_succ (by omega)
      · dsimp only [f]; rw [if_pos ha, if_pos hb, h0, hlast]; exact hv_adj_wrap.symm
      · dsimp only [f]
        rw [if_pos ha, if_neg (by omega : ¬ p.2 < L), hpend, show L + p.1 - L = p.1 by omega]
        exact hu_adj ha)
    (fun _ hp => by simp [sunGoal] at hp)
    (fun _ _ hb => by simp [sunGoal] at hb)
  obtain ⟨gb0, hgt0, hdec0⟩ := hr0
  have href0 := href hN gb0 hgt0
  dsimp only at href0; rw [hdec0] at href0
  exact href0 f rf

theorem sun5_card_ge_of_root {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N : Nat} {gt : RT} {r0 : Nat}
    (ctx : Context G 0x118)
    (hC5 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 5)
    (hr0 : ∃ gb0, gt.get r0 = some gb0 ∧ decodeGoal gb0 = sunGoal 5)
    (href : Fintype.card V ≤ N → ∀ gb, gt.get r0 = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False) :
    N + 1 ≤ Fintype.card V := by
  have hshort : ∀ m < 5, 3 ≤ m → Nat.testBit 0x118 m = true := by decide
  exact sun_card_ge_of_root ctx (by omega) (by omega) (fun m h3 h5 => hshort m h5 h3) hC5 hr0 href

theorem sun6_card_ge_of_root {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N : Nat} {gt : RT} {r0 : Nat}
    (ctx : Context G 0x138)
    (hC6 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 6)
    (hr0 : ∃ gb0, gt.get r0 = some gb0 ∧ decodeGoal gb0 = sunGoal 6)
    (href : Fintype.card V ≤ N → ∀ gb, gt.get r0 = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False) :
    N + 1 ≤ Fintype.card V := by
  have hshort : ∀ m < 6, 3 ≤ m → Nat.testBit 0x138 m = true := by decide
  exact sun_card_ge_of_root ctx (by omega) (by omega) (fun m h3 h6 => hshort m h6 h3) hC6 hr0 href

theorem sun7_card_ge_of_root {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N : Nat} {gt : RT} {r0 : Nat}
    (ctx : Context G 0x178)
    (hC7 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7)
    (hr0 : ∃ gb0, gt.get r0 = some gb0 ∧ decodeGoal gb0 = sunGoal 7)
    (href : Fintype.card V ≤ N → ∀ gb, gt.get r0 = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False) :
    N + 1 ≤ Fintype.card V := by
  have hshort : ∀ m < 7, 3 ≤ m → Nat.testBit 0x178 m = true := by decide
  exact sun_card_ge_of_root ctx (by omega) (by omega) (fun m h3 h7 => hshort m h7 h3) hC7 hr0 href

end RootEmbeddings

section H1Certs

private def c6_gt : RT := open RT in
(n (n (n (n (n (l 0x124544134114153d539339635235731130f3182d32cd2d929228e29a25424f2572162142191d81d51961571180d909a05a000085b) (l 0xa2171ca1ca18a14a1140d40960540560140144924534153d03d639039735134e35831130f3132d22d32942542151d51961561170d70980580030699) e e) (n (l 0x155134124143d03d638f39735235135a31130e3192d32d12d62952922982572532582142151d61971581190d909a05a000081b) (l 0x151955124564114183d03d938f39a35234e3543133113172d52d22d72962932982532542151d61971581190d909a05a00047db) e e) (n (l 0x155164d44114163d23d839139735234e35931130f31a2d22d02d729329825524a2592132141d51961571180d909a05a000081b) (l 0x144934974534554163d738f39834f35a31030d3192d02ce2d52912952522562132161d41d81941971581190d909a05a000081b) e e) (n (l 0x144934524554163d03d739138f39935235035831331a2d42cc2d52932962542582172151d61971581190d909a05a00007db) e e e)) (n (n (l 0x180934954523d439039434f3563103172d02cf2d828d28c29325124e2562112151d21d71931941551160d70980580004799) (l 0x165574d34544124114183d539634f35831230e3192d12ce2da29228d29725424f2532191c81da1941951561170d809905a000085b) e e) (n (l 0x1a5565174534124133d13d639239834f34e3593103172d52cc2da2922912942532582142151d61971581190d909a05a000081b) (l 0x131154d44d44114163d739138f39834f35931030d3152d22d12d62922972522532141d51961571180d8099059000475a) e e) (n (l 0x154d74984514123d339434f34e35631030e31a2d02cf2d729429925824a2542112161d21da1931961551591151170d809905a000089b) (l 0x162930d30970570134924544114153d638f39735034e35831130f3142d32d22932542151d51961561170d70980580014699) e e) (n (l 0x144d64934554163d03d839039735134e35931130f3152d22da29428b2952532582122171d41d61971581190d909a05a000081b) e e e)) (n (n (l 0x191165524534113d03d538f39735434e3563143103172d32d22d829129a25324a2592142122181d51d61971581190d909a05a000485b) (l 0x1a0944d74954554163d839139735035830f3192d02cc2da28f28d29325225125921420e2151d41d61921961531571180d909a05a000489b) e e) (n (l 0x154d34143d23d03d839139039735235135a3143113192d62d22d62932982552592172141d51961571180d909a05a00007db) (l 0x1a0ca0d44934954173d03d939139835135035a30f30e3162d32d12d62952942992522582132171d41d51961571180d909a05a000881b) e e) (n (l 0x181944d54984534123d439635034f35730f30e3162d12ce2d92952902922512572132141d51961571180d8099059000479a) (l 0x144d64924544153d03d738f39835134e3593113103132d22d52932942552161d61971571180d8099059000071a) e e) (n (l 0x134524564173d13d839239039935034f35531431231a2d52d32d62932972542582142151d61971581190d909a05a00007db) e e e)) (n (n (l 0xe34d3102d228c28b28f24e24b25120f20c2111d01cd18e14f1100d10920520000553) (l 0x181534944524534143d03d639534f35730e30d3182d02ce2d129524a2562122131d41951561170d70980580004719) e e) (n (l 0x184d54944933d13d439139535034f3563103172d02ce2d929128c2972522562132141d51961571180d8099059000079a) (l 0x154d74944944564163d33d539935034e35831130e31a2d12d02da29728f2982522592132141d51961571180d909a05a000081b) e e) (n (l 0x174d44554114143d23d539239634e35630f3192d02cc2da29128d2982532522542132181d51d91971961571180d909a05a000085b) (l 0x181d85534524554163d13d939038f39a3523503573143123142d32d72932962542552161d71981581190d909a05a000479b) e e) (n (l 0x1a2d65555184d64934544123d03d739138f39935035a31130d3122d728b2942532552161d71981581190d909a05a000479b) e e e))) (n (n (n (l 0x144d94924114153d13d539335034e35630e3172d12cc2d829428f2962522582172131d41951561170d8099059000079a) (l 0x111d218e3513122cc2cf28d28b29024e24c25020f20d1ce18f1501110d10920520008513) e e) (n (l 0x140d40903cf39035130d3122ce2d328d28b29424e24c25221120f1d01911521130d309405400085d5) (l 0x154d44d64944514163d539038f39734f35830d3192d02cc2d22912972522532141d51961571180d8099059000075a) e e) (n (l 0x182d92944524554124163d23d739338f3983533503593133113142d528b2942552161d61971571180d8099059000871a) (l 0x144d64954544124114173d13d838f39935234e35531331a2d62cc2d72932942552161d71981581190d909a05a000079b) e e) (n (l 0x190d64924534143d03d739138f39935035a31130d3152d32d629529825424b25821720a2131d21da1941991551561170d809905a000489b) e e e)) (n (n (l 0x155174d84964914153d339435035631030f3172d929128b29924e24d25821120e21a1cf1cb1d519319615415a1121170d809905a00008db) (l 0x144d64954974534153d939834f34e35731030e31a2d02cf2d929429129825625125a2122131d41951561170d809905a000081b) e e) (n (l 0x154d43d23d03d63913903983523513573133103192d52d12da2962922942532572142191d81d51961571180d909a05a000081b) (l 0x154d44d44524564124183d939038f39a35134f3573153123172d62d32942552161d71981581190d909a05a000075b) e e) (n (l 0x124564103d239934f34e35731330e3172d42cf2d82932912962552542532102141d21d51911981551561170d8099059000081a) (l 0x144d34124114163d13d739239935135a30f30e3152d42cd2d82952922982532562142171d51d61971581190d909a05a000081b) e e) (n (l 0x144934114153d03d739835134e35930f30e3142d32d629229129625524b2582122171d31d41951561170d809905900007da) e e e)) (n (n (l 0x155134524564173d839239535831330d3192d22cd2d629328f29725125025a20f20e2191d41d01da1941951561170d809905a000089b) (l 0x162134944524544133d03d538f39635730e30d3182d02cd2d52912922532141d51961561170d709805800046d9) e e) (n (l 0x172962971d61d71571124133d03d439138f39535035631130d3172d22d12d329424a2522131d41951551160d60970570018698) (l 0x152d629405400a0124534143d539038f39635134f3573113103122d328b2922532141d41951551160d60970570014658) e e) (n (l 0x175565564543d938f39a35034f35731230e3182d22d02d92932902982532512542112141d31da1921951561170d809905a000085b) (l 0x184d44954524534143d539634f34e35731030e3192d02cf2d72912962522532141d51961571180d8099059000075a) e e) (n (l 0x181531544d34524524143d03d639535035730e30d3182cf2ce2d129524a2562122131d41951561170d70980580008719) e e e)) (n (n (l 0x191955144934933d03d539138f3973503563113192d02cc2d829128d2972522562132141d51961571180d8099059000479a) (l 0xf2cb0cb0944d54934944554114163d738f39835034e35931130f3122d629328b2542151d61971571180d8099059000c71a) e e) (n (l 0x171944d54933d03d539139635034e3593103172d12cc2d829128f2962542522572122191d81d31941551160d709805900047da) (l 0x144d94954564133d03d739139834f34e3553123162d42cc2d92912902972522532141d51961571180d8099059000079a) e e) (n (l 0x1a1944954544163d33d739339039535335235931130f3182d12d02da29229725624a2592182141d51961571180d909a05a000481b) (l 0x1731825425821420e2141d41940d40940560140080144d34954564173d13d03d83923903993523513533142d42952552161d61971571180d8099059003869a) e e) (n (l 0x154924534143d03d639039735134e35831130f3132d428b2932522542151d51961561170d709805800006d9) e e e))) (n (n (n (l 0x165524114143d33d03d53913963523583113172d22d829328b29725424c25921320d21a1d41ce1d91951961571180d909a05a000089b) (l 0x155164d84924534153d03d739138f39935035a31130d3132d22d62942972542552161d71981581190d909a05a000079b) e e) (n (l 0x181944d84954114153d438f39735135631130e3192cf2cd2d32922902972522562132141d51961571180d8099059000479a) (l 0x155164d24574124183d939038f39a35134f3543133113162d52d22d72932942552161d71981581190d909a05a000079b) e e) (n (l 0x1a1d81d91961991161165154d44114153d13d739139835234f35931231031a2d22ce2d72932982532592162141d51961571180d909a05a00187db) (l 0x185984954544133d23d339139039935434f3583173103192d82d12d529924a2522131d41951561160d7097059000079a) e e) (n (l 0x144d74924143d03d638f39535134e3583113103192d32d12d52922962532542151d61971571180d8099059000075a) e e e)) (n (n (l 0xa18a1570570134944153d03d639139735034e35831130f3142d22d12d329525225621320a1d41951561170d70980580010719) (l 0x134524114123d338f39434e35530f3162cc2d728d28b2942502552112121d31941551160d609705700006d8) e e) (n (l 0x181523d13d03d439039534e35731130d3162d32d02d82942912932522562122151d31d41951561170d70980580004759) (l 0x152d42952542160560124534114143d538f39635034e35731130f3122d328b2922532141d41951551160d60970570018658) e e) (n (l 0x124554113d639734f34e35431030e3142d32cf2d82932922912502552122161d31d41951561170d70980580000759) (l 0x1a19919a5154934944153d739038f39635134f3583113103192d32d12d72922962532592182141d51961571180d909a05a00087db) e e) (n (l 0x164d74944934143d13d539139039634f3573113182cc2da29028b29925524d2542132191d21d81951961571180d909a05a000085b) e e e)) (n (n (l 0x1a1534944544124153d33d13d739239a35035931130e3162d52cd2d82962932982572542151d61971581190d909a05a00047db) (l 0x185134524114123d539334f34e35831630e3182d72cf2d42902982512522131d41951551160d60970570000719) e e) (n (l 0x144934933d539038f39635134f3583113103172d42d02d92952912962522572132141d51961571180d8099059000079a) (l 0x1551a4d64984574143d23d03d939139039635335731530d31a2d22d12d329824a2542151d61971581190d909a05a00007db) e e) (n (l 0x174d849a4534123d439039534f35630f30e3192d02cd2d72942912932522552112151d41d81961991561571180d909a05a000085b) (l 0x155184d64934544173d639038f39935134f35a3113103172d52d22d82922932542151d61971581190d909a05a000079b) e e) (n (l 0x144d54984514123d738f39435035630f30d3192d02ce2d629329725524a2522112181d31d41951561170d809905900007da) e e e)) (n (n (l 0x155154103d338f39435134e35631230f3182d22d12d72962932992512502592132122171d41d51961571180d8099059000081a) (l 0x144d64954934574153d839038f39935134f35a3113103172d42d829628b2992522532141d51961571180d909a05a00007db) e e) (n (l 0x185164d54d54114143d13d639238f39735235035a3113192d22cc2d72932942552161d71981581190d909a05a000079b) (l 0x144d64574124143d539634f35730e3182cf2cc2d928e28d2932522512542102151d11d51921981531561170d8099059000081a) e e) (n (l 0x144d54954544114163d23d739038f39835135931331231a2d62cd2d72932942552161d71981581190d909a05a000079b) (l 0xf19014e30d30d2cf28b29024e24a24b2081cc18d14e10f0cf0900500008451) e e) (n (l 0x182955184d94924534153d03d639039735134f35a31130e3132d22d62942972542552161d71981581190d909a05a000479b) e e e))) (n (n (n (l 0x165585174d14133d03d43923903953513573123192d12cc2da29228d29825624f2542132151d61971581190d909a05a000081b) (l 0x1a5da4d44954584113d03d339238f39a35635035a3193113162d22d52942932542151d61971571180d8099059000079b) e e) (n (l 0x192190944d54524554163d03d339238f39735035831230d3192d12d629428b2972582092131d41951561170d8099059000879a) (l 0x155144924114163d738f39835034e35931130f3152d32d12d32922962532542151d61971571180d8099059000075a) e e) (n (l 0x134124114153d738f39835134e35631330f3152d42d12d929429229a2562522582132171d41da1991951561170d809905a000085b) (l 0x172d30530154d44d44924554114163d738f39835034e35931130f3122d628b2932542151d61971571180d8099059000c71a) e e) (n (l 0x164d74944554163d03d739138f39835035931130d31a2d429228b29525324b2552142181d31d91921961571190d809a05a000085b) e e e)) (n (n (l 0x175924534113d03d539439535335235630f30e3172d42d02d829329a25124a2592142122151d818719a1591561170d809905a000089b) (l 0x155164d24534114143d03d739239535135930d31a2ce2cc2d829728f2982562522592132141d51961571180d909a05a000081b) e e) (n (l 0x191d81d44114153d03d639239139735234f3583133113192d42d22d52932962532542151d61971571180d8099059000875a) (l 0x144d54934564163d43d539039734e35831130d3192d12d02d929228f2972522532141d51961571180d8099059000079a) e e) (n (l 0x155133d13d03d639734e35531030d3162d22d02d729229129925124e2582132122141d31d81941951561170d8099059000081a) (l 0x193163182992562572162161561164d34944554124114173d839138f39935234f3543152cc2d32942552161d61971571180d809905900246da) e e) (n (l 0x154944934114143d03d839734f34e35931130e31a2d62d12d629529329725225821321a1d91d41951561170d809905a000081b) e e e)) (n (n (l 0x194d54544114143d23d638f39735035831230d3152d32ce2d92922912942532552161d61971571180d8099059000079a) (l 0x175565534163d839138f39935135035a31030f3142d22d12d82972922932522542132191d41d51961571180d909a05a000081b) e e) (n (l 0x172552572152171d71924133d03d439039535134e35631130f3172d22d12d22932532141d41951551160d60970570018658) (l 0x144d54964534124114173d13d938f39a35234e3553143182d62cc2d82972932542151d61971581190d909a05a000079b) e e) (n (l 0x144163d03d739138f3953523513543133113182d22d02d92952932972522562132141d51961571180d8099059000079a) (l 0x184d34564124153d23d13d939039a35134e3573143123142d32d52942972562552161d71981581190d909a05a000079b) e e) (n (l 0x144d74954544524133d538f39634f35831030d3192d02ce2d32922962512542151d61971571180d8099059000075a) e e e)) (n (n (l 0x164974514133d03d538f3963543503583133123192d42ce2da29229129a2542532572152181d51d61971581190d909a05a000085b) (l 0x170565575184d24534183d539139635931030d3172d12cd2d929228f29425225025a20f20e21a1d31d41951561170d809905a000485b) e e) (n (l 0x130d309305301238f39334e35131030d3142d02cf2d529128f2902522092111d21931531140d40950550010616) (l 0x144d64944554173d03d939139835135035a30f30e3152d32d22d72922982532592162141d51961571180d909a05a00007db) e e) (n (l 0x192155144924114133d03d739634f34e35831130e3192d52d12d329624a2572122181d31d41951561170d8099059000479a) e e e) (n (l 0x1a1171155174d54964524534143d638f39835034e35a30f3192d02cc2d42932972522582112151d61971581190d909a05a00087db) e e e)))) (n (n (n (n (l 0x134544134124153d13d639635235931130d3182d22cf2da29328e29725424e2552142171d51d91981961571180d909a05a000085b) (l 0x151c81d51881940540114123d338f39434f35531030d3162d02ce2d22912912522131d31941541150d50960560018617) e e) (n (l 0x144134124163d23d13d839139935335135531430e3172d52d22da2962932972542552161d71981581190d909a05a00007db) (l 0x151d55144d74964934114163d03d839934f34e35a31130e3172d52d12d32922942552161d71981581190d909a05a000479b) e e) (n (l 0x155164d44114163d23d739138f39835235a31130d3192d22d02d72952932982532542151d61971581190d909a05a00007db) (l 0xc2144934934554163d13d738f39835034e3593113103152d22d62942932542151d61971571180d8099059000471a) e e) (n (l 0x181534954544134113d239434f34e35630e3172cf2d828c28b2952502562112171d21d31941551160d70980580004759) e e e)) (n (n (l 0x175124514153d638f39435034e3553133103162d32d22d829129925224f25a21320a2181d41d71951991561571180d909a05a000089b) (l 0x144d54964524133d739634f34e35831030e3192d02cf2d72942912982552512522131d41951561170d8099059000079a) e e) (n (l 0x1825a5564944524544134173d33d839039935134f35631530e31a2d32d22d429724a2552161d71981581190d909a05a00047db) (l 0x164d54d749449445941539038f39835134f35731630f31a2d12d02d829229a2532542151d61971581190d909a05a00007db) e e) (n (l 0x174d94934163d839038f39435135035531130f3172d42d22d52912582092161d21d519319615414a1170d809905900007da) (l 0x191d71d44934944163d13d539139039734f35831030d3192d32d12d52922962532542151d61971571180d8099059000875a) e e) (n (l 0x124514133d03d438f39535631030d3182ce2cd2d429229725324a2572112161d21d51931941551160d70980580000799) e e e)) (n (n (l 0x1a1534524554163d03d53943923963543533573113182d22cf2d929428c29a2532502582172151d61971581190d909a05a000481b) (l 0x1a2144d64954954574133d03d839138f39935035a31130d3172d42d829628b2992522532141d51961571180d909a05a00047db) e e) (n (l 0x191d71d34124143d03d539239139835134f3593133113172d62d22d62942972552532141d51961571180d8099059000875a) (l 0x1904b05900b0144d54924564173d03d839139934f34e35a3113103162d52d32d42922972532582142151d61971581190d909a05a00107db) e e) (n (l 0x191555144564153d03d639239139835234f3573133123192d32d02da2972912982532542151d61971581190d909a05a00047db) (l 0x155164d44564124114173d23d839239934f35a31130d3152d32ce2d72932942552161d71981581190d909a05a000079b) e e) (n (l 0x182d54d44934524574163d13d03d839039935234e35a3153143132d628b2972542552161d71981581190d909a05a000479b) e e e)) (n (n (l 0x134923d03d439039535134f3563113172d02cc2d829128e2952542532562122131d41951561170d70980580000759) (l 0x144d44954564114173d23d839038f39935235135531331a2d62cc2d72932942552161d71981581190d909a05a000079b) e e) (n (l 0x160560133d03d239139435035531130d3162d02ce2d729128f2942522552132121d31941551160d609705700086d8) (l 0x144d64954944554173d839038f39935134f35a31131031a2d62d32d82922972532542151d61971581190d909a05a00007db) e e) (n (l 0x144944534554153d13d639239635335035830f30e3192d22d02da2972932972542552161d71981581190d909a05a00007db) (l 0x1831630c2982562561561160560164d34944554114173d03d839238f3993523513543152cc2d32942552161d61971571180d809905900246da) e e) (n (l 0x172154924534143d03d639039735134e35831130f3132d428b2932522542151d51961561170d709805800046d9) e e e))) (n (n (n (l 0x70d039134e35230e3132cf2cc2d528f28d29425024f2532112141d21d01911521130d40950550004656) (l 0x1731a2d72d75184d34944554114163d13d939238f39a3523503553162cc2d42932952562171d71981581190d909a05a000c75b) e e) (n (l 0x134954523d439039434f3563103172d02cf2d828d28c29325124e2562112151d21d71931941551160d70980580000799) (l 0x165575124544114153d23d839139934e35a30f30d3162d32d02d72932922982532542151d61971581190d909a05a00007db) e e) (n (l 0x164d24553d23d03d639039735134e35931031a2d12cc2d82942922972542532552142191d31d81951961571180d909a05a000085b) (l 0x144d44954564124114173d839138f39935234f35a3153133162d32d42952562171d71981581190d909a05a000075b) e e) (n (l 0x1a1964d84974554534123d439039534f34e35930f31a2d02cc2d72962942932522582112191d41d51961571180d909a05a000481b) e e e)) (n (n (l 0x155174d24554133d43913963513503573182d22cc2d828f28e29925224f25a21020c2151d31d61941991561571180d909a05a000089b) (l 0x144d54934554173d03d639138f39835035931130d3162d22d729428b2922582092131d41951561170d8099059000079a) e e) (n (l 0x164923d339139039535034f35731130f3182d42d02d92952912942522542132181d31d71961951561170d809905900007da) (l 0x1830c20c1cc18c0cc08c0165155154d34964524574183d03d939138f39a35235035330c2d42952562171d71981581190d909a05a001c71b) e e) (n (l 0x134964514123d939038f39735434f35731531031a2d42d32d82962952942512552122181d31d61971581190d909a05a000081b) (l 0x164d54944934153d13d03d739139834e35931030d31a2d42d12d42932972522562152161d71981581190d909a05a00007db) e e) (n (l 0x144934554153d13d439635134e35730e3192cf2cc2d62922902982532502582122171d31d41951561170d809905900007da) e e e)) (n (n (l 0x155134524564114163d73923953523573133182d32cf2d928d28c29a24f24e2582142102191d41d51961571180d909a05a000085b) (l 0x151890124524133d439038f39535630f30d3172d02cd2d32912942512522131d41951551160d60970570008698) e e) (n (l 0x182981154924133d03d638f39435135035731130e3182d32d12d229424a2562152131d41951561170d70980580008719) (l 0x155134964574143d03d639238f39835035931230d31a2d32d12d729529129325820921a1d91d41951561170d809905a000081b) e e) (n (l 0x175565564524173d03d439335930e30d3182d12cd2d829228e29324f2542102141d11d31921951561170d809905900007da) (l 0x155194d64934544163d13d838f39735034e35a3113103172d22d829528b2992522532141d51961571180d909a05a00007db) e e) (n (l 0x1a2992952955134944524584163d03d739238f39935135035a3153133162d728b2982532542151d61971581190d909a05a000c79b) e e e)) (n (n (l 0x181944d54944933d13d539038f3963503573103192d12cc2d829128d2972522562132141d51961571180d8099059000479a) (l 0x171571124524133d439039534e35630f30d3172d02cf2d32912942512522131d41951551160d60970570008698) e e) (n (l 0x191991544d54934943d03d539039835035631130e3172d12cf2d929128d2962522582172131d41951561170d8099059000879a) (l 0x1a5154d74964554114183d03d939238f39635335731430d31a2d22d12d329824a2542151d61971581190d909a05a00007db) e e) (n (l 0x154d44944554163d13d03d73923903983513593123162d32cc2da29728d2942532552161d71981581190d909a05a00007db) (l 0x152d52930d309405400f00b00a0050040030020124534143d539038f39635134f3573113103122d22932532141d41951551160d60970570034618) e e) (n (l 0xb1cb18b14b1144924534153d03d639039735134e35831130f3132d428b2932522542151d51961561170d709805800106d9) e e e))) (n (n (n (l 0x144d24113d03d338f39535630e30d3142d02cd2d529129625224a2572112181d21c81d71931941551160d709805800007d9) (l 0x192cb04b0175184d34944554114163d23d03d939139a35234e3553162cc2d42932952562171d71981581190d909a05a000c75b) e e) (n (l 0xa1934944153d03d639139735034e35831130f3142d22d12d329525225621320a1d41951561170d70980580004719) (l 0x155144924114163d03d739834f34e35931130e3152d32d12d32922962532542151d61971571180d8099059000075a) e e) (n (l 0x1a29a2192181d71d81971975144524554124163d23d839339139935334f35a3133103152d628b2982572542151d61971581190d909a05a001c79b) (l 0x175164d54d84954114143d13d839635134e35930e31a2cf2cc2d72922902992522532141d51961571180d909a05a00007db) e e) (n (l 0x1704b05700b0164924534143d03d539139734f34e3583113103132d429229525324b2141d51961561170d709805800106d9) e e e)) (n (n (l 0x160560134523d438f39535035630f30d3172d02ce2d22912902942512552132121d31941551160d609705700086d8) (l 0x155164924114133d13d638f39535731030d3182cd2d929128b29725424e2532122181d31d41951561170d809905900007da) e e) (n (l 0x1445245339534f34e35431030f3182d02ce2d629228f2972552502532122171d11d61931941551160d70980580000799) (l 0x161934944524534143d539038f39635730f30d3182d02cd2d52912922532141d51961561170d709805800046d9) e e) (n (l 0x165575133d13d03d839934e35531030d3172d12ce2d829229029925225125a2132122161d41d31da1941951561170d809905a000089b) (l 0x191d81d95144554163d23d03d739239139a3513503583133123152d32d62932982572542151d61971581190d909a05a000879b) e e) (n (l 0x165534944524554114183d739238f39935034f35631331a2d42cc2d329724a2582142151d61971581190d909a05a00007db) e e e)) (n (n (l 0x161980d80934944114143d338f39535134e35630f3172d12cc2d82922902952522532141d51961561170d7098058000c719) (l 0x191534954544534143d639734f34e35931030e3182d02cf2d629229725524a2582112191d21d31941551160d709805900047da) e e) (n (l 0x1a2592544534554114173d23d03d839339239935435235a3163133162d52d42952562171d71981581190d909a05a000875b) (l 0x185d44d94954153d439139635135930f3172d02ce2d829128f29a24d24c2532122102151d41d61921961531571180d909a05a000089b) e e) (n (l 0x175194da4944163d839038f39235134f3553113103172d52d32d129824a2542122161d31d61951971581190d909a05a000081b) (l 0x180d80985154d64934944554163d739038f39935134f35a3113103172d22d32942552161d71981581190d909a05a000875b) e e) (n (l 0x144d54984514123d638f39434f35731030d3192d02ce2d62952932922512572132141d51961571180d8099059000079a) e e e)) (n (n (l 0x175964544113d03d539238f3973533503583133123192d52d42da29329129a2542522552181c81d61971581190d909a05a000085b) (l 0x134954544534143d639038f39835730f30d3192d02cd2d62952922972512582122131d41951561170d8099059000079a) e e) (n (l 0x1715711705505701500a0134114143d23d539139635234e35731130f3182d22d02d42932932542151d51961561170d7098058001c6d9) (l 0x175944d54984534123d638f39835035930e30d31a2d02cf2d429129725524a2542122151d31d91911961571180d909a05a000085b) e e) (n (l 0xa2551d54564133d439734f34e35231030e3122d12cf2d32902942512522131d41951551160d60970570008698) (l 0xe30d30d28b28e24b24920a1cb1861471080cc08d04e00003cf) e e) (n (l 0x155174d84934594163d43d239039534e35631130d31a2d12d02da29728f2932522582142151d61971581190d909a05a000081b) e e e))) (n (n (n (l 0x144524533d538f39635035730f30d3182d02ce2d32922902962512552122141d31d41951561170d70980580000759) (l 0x195594964574113d03d339238f3993543503593183113142d32d22932542151d51961561170d7098058000071a) e e) (n (l 0x192185144d64954524133d03d538f39735135035930e3172d62cc2da29329129a25825225421a1c81d51961571180d909905a000485b) (l 0x172d55144d34524574183d03d939138f39a3523503563153123162d32d42952562171d71981581190d909a05a000475b) e e) (n (l 0x154934534173da39038f39635234f3563143103182d42d12d92952912932522572142191d81d51961571180d909a05a000081b) (l 0x154d44d74964964143d13d03d839039934e35a31130d3172d52d12d82922932542151d61971581190d909a05a000079b) e e) (n (l 0x144d64934554163d03d739039835134f35931130e3152d22da29428b2952532572122181d41d61971581190d909a05a000081b) e e e)) (n (n (l 0x181165524544113d03d538f39735334e3563133103172d42d22d929129825325225a21420a2191d81d51961571180d909a05a000485b) (l 0x144d34554124163d23d13d839039a35134e3563143172d52cc2d92972922992582532141d51961571180d909a05a00007db) e e) (n (l 0x171d71524523d338f39434e35531030f3162d02cd2d72932902942512552112121d31941551160d609705700086d8) (l 0x175154d54964564134143d13d839239934f34e35a31231131a2d72d02d329824a2542151d61971581190d909a05a00007db) e e) (n (l 0x165555124114143d03d739834e35631130d3172d32d12d829329229925224e25a21320f2191d41d51961571180d909a05a000085b) (l 0x155164d44163d13d839039735134e35931030f31a2d22d12d72932922982552522592132141d51961571180d909a05a000081b) e e) (n (l 0x141544d64554524133d03d539039835730e30d3192cf2cd2d62942922972512582122131d41951561170d8099059000479a) e e e)) (n (n (l 0x150d50960560154934143d03d639039735134e35831130f3132d22d12d42922932542151d51961561170d709805800106d9) (l 0x154d44d64944564173d13d03d839935034e35a31130e3172d52d22d82922932542151d61971581190d909a05a000079b) e e) (n (l 0x1315310608f38e3513122cd2cc2d028f28c29325024d24e20f1d01911511120d2093053000c554) (l 0x124524133d439038f39535630f30d3172d02cd2d32912942512522131d41951551160d60970570000698) e e) (n (l 0x1a51a4d54964574183d239139534f35631030d3192d42ce2da29128f29a2522502572132181d31d41951561170d8099059000085b) (l 0x195144554173d23d03d639239139a3513503583133123152d32d62932982572542151d61971581190d909a05a000079b) e e) (n (l 0x144964514133d438f39534f35731030d3182d02ce2d32912932522552122141d51961561170d70980580000719) e e e)) (n (n (l 0x164984514153d33d03d639439039735335235931531431a2d22d12da2942932952572092161d71981581190d909a05a000081b) (l 0x160d75955124544153d13d839239635135035930e31a2cf2cc2d82932902972532522592132141d51961571180d909a05a000481b) e e) (n (l 0x155164d44114163d13d739238f39835235035931131a2d22cc2d729329825524a2592132141d51961571180d909a05a000081b) (l 0x144934944554163d03d739139835034e35931130f3132d528b2962522572132141d51961571180d8099059000075a) e e) (n (l 0x151503d239334f35430e3112cf2cc2d528e28d2902512092121d01d41931911521130d40950550004656) e e e) (n (l 0x191981955164d84924534153d03d739138f39935035a31130d3132d22d62942972542552161d71981581190d909a05a000879b) e e e)))) (n (n (n (n (l 0x155144d64903d239039335134f35530f3172d12ce2d829029925124a25721620c2191d21d81931941551160d7098059000081a) (l 0x151d51940540114123d338f39434f35531030d3162d02ce2d22912912522131d31941541150d50960560010617) e e) (n (l 0x181581154924133d03d439139634f34e3573113103182d32d12d42922932542151d51961561170d709805800086d9) (l 0x151955164d44954514123d03d638f39735830e30d3192d02cd2d32912932522542151d61971571180d8099059000475a) e e) (n (l 0x155164d44d54114163d13d739238f39835135931230d31a2d22d02d72932942552161d71981581190d909a05a000079b) (l 0x144934934554163d13d738f39835034e3593113103152d22d62942932542151d61971571180d8099059000071a) e e) (n (l 0x1a1981944da4924534153d13d03d839735034e35631130e3192d52d42d72922962532592182141d51961571180d909a05a00087db) e e e)) (n (n (l 0x174d24534143d23d638f39635135035831131a2ce2cc2d52942902992552522582132171d51d91941961571180d909a05a000085b) (l 0x134944524153d438f39635034e35730f3182d02cc2d529129625324a2572112121d31941551160d70980580000759) e e) (n (l 0x113d238f39434f35531030d3162d02ce2d32912902932522512121d31941541150d50960560000657) (l 0x172cb1d30530154d44d44924554114163d738f39835034e35931130f3122d628b2932542151d61971571180d8099059001071a) e e) (n (l 0x180964514153d839038f39735235035731330f3162d42d22d32942532112151d21d519418914a1160d70980580004759) (l 0x172162144d64924544153d13d03d739835034e35931130e3132d22d52932942552161d61971571180d8099059000871a) e e) (n (l 0x190d44d24534114153d13d639634f35a30d3182d02cc2d929228e29725524e2572142122191d31da1941981551561170d809905a000489b) e e e)) (n (n (l 0x160560144934133d13d539039435134e35630f3172d02d829128b29525224c2532122141d51961561170d70980580008759) (l 0x192544d54964534124114173d13d938f39a35234e3553143182d62cc2d82972932542151d61971581190d909a05a000479b) e e) (n (l 0x1a1991961944534554134124173d13d839238f39935435235a3163133162d52d42952562171d71981581190d909a05a000c75b) (l 0x1804c05800c0144d34954564114183d03d939238f39a3523513573153143172d62d32942552161d71981581190d909a05a001075b) e e) (n (l 0x172144974524163d839038f39535134f3553133103192d42d32d22912962532542151d61971571180d8099059000475a) (l 0x155144d54564124114173d839138f39935234f35a3133123162d32d42952562171d71981581190d909a05a000075b) e e) (n (l 0xe2161c81920d20944934934514143d03d539634e35731030d3182cf2ce2d52912922532141d51961561170d709805800146d9) e e e)) (n (n (l 0x190d55164d44913d239139039635035830f3172cf2cd2d929028c2952532512582122171d31d41951561170d809905900047da) (l 0x144d54974564143d03d539138f39835035931130d3162d32d22da2972922982532542151d61971581190d909a05a00007db) e e) (n (l 0x1a1d54d44d24163d03d439039735235135931130e31a2d12cf2d82952922982572562592132141d51961571180d909a05a000481b) (l 0x144d94934944554163d739038f39835134f3593113103122d528b2962532542151d61971571180d8099059000075a) e e) (n (l 0x164d24524143d439039535135530f3132d02cc2d728e28d29825124f2562122131d41951561170d70980580000759) (l 0x185154d64934954544163d739038f39935134f35a3113103172d22d32942552161d71981581190d909a05a000075b) e e) (n (l 0x155164d84934554173d63d239039735135930e30d31a2d12d02da29428f2932522582142151d61971581190d909a05a000081b) e e e))) (n (n (n (l 0x1039134e35230e3132cf2cc2d528f28d29425024f2532112141d21d01911521130d40950550000656) (l 0x155164d54974514123d639039834f35930f30e31a2d02cd2d72942932922512592132181d41d51961571180d909a05a000081b) e e) (n (l 0x144d74954584103d239434f35530f30e3162d12cd2d629328e2992512502582122171d31d91941951561170d8099059000081a) (l 0x182d92941954d44d44924554114163d03d739834f34e35931130e3122d628b2932542151d61971571180d8099059000c71a) e e) (n (l 0x164d44d24153d23d13d639039735134e35a3103192d12cc2d82942922952542572132181d51d61971581190d909a05a000081b) (l 0x1724e2534924544153d639038f39735134f3583113103142d32d22932542151d51961561170d70980580008699) e e) (n (l 0x191554d84954544534123d439039734f35630f30e3192d02cd2d129624a2532122171d41d51961571180d8099059000479a) e e e)) (n (n (l 0x155164d44554173d03d639239735235135830f30e3192d22d02da2932912982532542151d61971581190d909a05a00007db) (l 0x144d54944574163d03d539138f39935035a31130d3162d32d22d82972922982532542151d61971581190d909a05a00007db) e e) (n (l 0x164d53d23d13d639239039735135035a3103142d32cc2d92942912982572522552142181d31d91951961571180d909a05a000085b) (l 0x162092130d30880480144d54934944554114163d738f39835034e35931130f3122d32942552161d61971571180d809905900186da) e e) (n (l 0x144554143d23d039235830e30d3162d12cd2d629328e2972552532512102131d21d718f1941551160d70980580000799) (l 0x154d34564124173d23d13d839039935134e35a3143123142d32d62942972552552161d71981581190d909a05a000079b) e e) (n (l 0x191d44934554114143d13d639734f34e35831030e3152d22d929328b2972522562132141d51961571180d8099059000479a) e e e)) (n (n (l 0x155134934574163d13d639239535135035831231a2cf2cc2d929028e2972542532582142151d61971581190d909a05a000081b) (l 0x151924524133d439038f39535630f30d3172d02cd2d32912942512522131d41951551160d60970570004698) e e) (n (l 0x155164d43d03d639239039835135035a3123113172d32cf2d72952912992582522592132141d51961571180d909a05a000081b) (l 0x144d54974554133d13d639038f39835035931130d3162d22d729428b2922582092131d41951561170d8099059000079a) e e) (n (l 0x154d849a4584144133d439234e35630f30d3172ce2d928f28b2962552512552102141d31d71911971561591121180d909a05a000089b) (l 0x192955194d64934544173d639038f39835134f35a3113103172d52d22d82922932542151d61971581190d909a05a000479b) e e) (n (l 0x170d70924514133d439039534f35631030d3172cf2ce2d32912942522522131d41951551160d60970570008698) e e e)) (n (n (l 0x1a1d91d65155154d34124163d13d03d739139835135931230d31a2d22ce2d72932942552161d71981581190d909a05a000879b) (l 0x134954544534143d639734f34e35931030e3182d02cf2d629229725524a2582112191d21d31941551160d709805900007da) e e) (n (l 0x182571d71934114153d13d439139635234e35731230f3182d22d02d329424a2562152131d41951561170d7098058000c719) (l 0x134944524534143d538f39634e35731030d3182d02cf2d52912982522532141d51961561170d70980580000719) e e) (n (l 0x161d24564133d239434e35530f30d3132d02ce2d729128f2952502542112121d31941551160d609705700046d8) (l 0x152d52930d309405400f00b00a0020124534143d539038f39635134f3573113103122d22932532141d41951551160d60970570028618) e e) (n (l 0x165154d849a4524113d538f39635035730f30d3192d02ce2d72942932922512582142191d31d51961571180d909a05a000081b) e e e))) (n (n (n (l 0x1449445345239039334f34e35730f3152cf2d629028b29825024c2572112151d21d61931941551160d70980580000799) (l 0x151d51961561114123d338f39434f35531030d3162d02ce2d22912912522131d31941541150d50960560010617) e e) (n (l 0x134523d438f39535035630f30d3172d02ce2d22912902942512552132121d31941551160d609705700006d8) (l 0x165154d54994514103d638f39835234f35731330e3172d42d02da29229129825325a2142151d61971581190d909a05a000081b) e e) (n (l 0x1a2992961d51d91961951961551561151155144524564134114173d23d839239935334e35a31330f3162d52d42952562171d71981581190d909a05a002c75b) (l 0x171155174d64d44954114163d13d838f39934e35a31030d3172d22d12d82922932542151d61971581190d909a05a000479b) e e) (n (l 0x1504a05500a0114133d238f39435035530e30d3162d02cf2d129225125421320a1d21931541150d50960560010657) e e e)) (n (n (l 0x175985524544133d438f39335035531130d3162d12ce2d729228f29825225025921321a1d41c81d91951961571180d909a05a000089b) (l 0x155164d24574143d639139039835234f35931131a2cf2cc2d72932922982552502592132141d51961571180d909a05a000081b) e e) (n (l 0x123d439038f39535135035731130f3162d32d02d82942912932522562122151d31d41951561170d70980580000759) (l 0x144d34954564114173d03d939238f39a3523513553143182d62cc2d82972932542151d61971581190d909a05a000079b) e e) (n (l 0x154d44d13d03d438f39635730d3152d02cc2d629229029725225125821120d2191d21ce1d91931981541551160d7098059000085a) (l 0x1a31830c2580d60d80960985164d34944554124173d23d13d939039a35134e3533152cc2d72962942552161d71981581190d909a05a001c75b) e e) (n (l 0xa1544934524534143d03d539635035730e30d3182cf2ce2d129625225521320a1d41951561170d70980580004719) e e e)) (n (n (l 0x155144964564103d339234f34e35531130e3172cf2d829328b2992522512592132102171d41d51961571180d8099059000081a) (l 0x191934954544534143d639038f39835730f30d3192d02cd2d62952922972512582122131d41951561170d8099059000479a) e e) (n (l 0x182581944924133d03d538f39635134e3573113103182d32d12d52942922532141d51961561170d709805800086d9) (l 0x144d74954554163d839139735035830f3192d02cc2da28f28d29325225125921420e2151d41d61921961531571180d909a05a000089b) e e) (n (l 0x171564153d13d239335730e30d3142d02cd2d429128e29224f2522102131d11d51931941551160d60970570004718) (l 0x170570174d44934544153d639038f39835134f3593113103152d22d62922932542151d61971571180d8099059000871a) e e) (n (l 0x175184d94964554553d03d239335431030d3162d02ce2da28e28d29825724f2542122151d31d91911961571180d909a05a000085b) e e e)) (n (n (l 0x144564103d439338f39535234f3573123113182d52d32d92912902992532522562142151d61971571180d809905900007da) (l 0x134934544114153d639039834f34e35931130f3172d42d22d52922972562532141d51961571180d8099059000075a) e e) (n (l 0x171571170550570150134114143d23d539139635234e35731130f3182d22d02d42932932542151d51961561170d709805800186d9) (l 0x165534974544524153d03d739834e35931030e31a2cf2cd2d62942932922512592132181d41d51961571180d909a05a000081b) e e) (n (l 0x1318f3503132cd2cc2d128e28c29224e24d25120f2121d01ce18f1501110d20930530004594) (l 0xb14a1051090c40c8083087042046005001000030c) e e) (n (l 0x155164d84934594123d03d539139734f34e35a31131031a2d62d42d32922972542552161d71981581190d909a05a00007db) e e e))) (n (n (n (l 0x134913d438f39535035630f30d3172d02ce2d22912902912532092141d21d51931941551160d60970570000718) (l 0x185184924554163d139038f39835334f3583173103112d328b2922532141d41951551160d609705700006d9) e e) (n (l 0x170570144d54554124163d13d339238f3973503583113192d22cc2d629428d2932542151d61971571180d8099059000875a) (l 0x175164d54d84954114163d13d839435134e35930e31a2cf2cc2d72922902992522532141d51961571180d909a05a00007db) e e) (n (l 0x134964574173d63d239535930e30d3182d12cd2d829428e29425325025320f2121d11d51901951541561170d8099059000081a) (l 0x182d418b04b0154d44d44924554114163d03d739834f34e35931130e3122d628b2932542151d61971571180d8099059001071a) e e) (n (l 0x164d74944554143d838f39634f35731030d3192d12da29028e29525224b2582132112151d41da1921991531561170d809905a000089b) e e e)) (n (n (l 0x114133d23d03d439535135431230d3162d02ce2d829129725224a25521320e2161d31d41951561170d70980580000799) (l 0x172134944554143d239038f39634f35730d3182d02cc2d52932912962512522131d41951561170d70980580004719) e e) (n (l 0x154d34143d23d03d639139039935435135831731231a2d22d12d629529a25325a21721a1d81d41951561180d7099059000081b) (l 0x144d94934554163d03d738f39835134e3553143123192d12d02d62922932542151d61971571180d8099059000075a) e e) (n (l 0x144124114153d638f3953533513563133123172d12ce2d829228f2992542532542171c81d51961571180d809905900007da) (l 0x155164d34544173d03d639238f39835235a31030d3192d22d12d72952912982532542151d61971581190d909a05a00007db) e e) (n (l 0x182141544d24534114153d639139834f34e35931030f3172d42d22d52922972562532141d51961571180d8099059000875a) e e e)) (n (n (l 0x140540113d238f39434f35531030d3162d02ce2d32912902932522512121d31941541150d50960560008657) (l 0x90c90934934544114153d639039834f34e35931130f3172d42d22d52922972562532141d51961571180d8099059000875a) e e) (n (l 0xd30c2cf29024b24a24e20d20a20e1cb1cc18d14e10f0cf0900500000491) (l 0x192da6144954594143d13d03da39339139a35735035a3163123132d528b2972522562132141d51961571180d809905900047db) e e) (n (l 0x1a5164d54974584133d23d539039635134e35931430f31a2d32d02da29229129725a2092141d51961571180d8099059000081b) (l 0x1a3183185164d34944574124153d23d13d939039a35134e3533152cc2d72962942552161d71981581190d909a05a000875b) e e) (n (l 0x165554d84974544533d03d239735034e35930f31a2ce2cc2d62942902932522582112191d41d51961571180d909a05a000081b) e e e)) (n (n (l 0x154974514163d33d03d539439039835335235931631431a2d22d12da2942932952562171d71981581190d909a05a00007db) (l 0x161175565184d44924114163d13d839039535135a30d3192ce2cc2d729328f2932522542151d61971581190d909a05a00047db) e e) (n (l 0x144d54943d13d539039635134e3573103182d02cf2d929128c2962532522572122181d31d41951561170d809905900007da) (l 0x154d54944964534544193d639734f34e35831030e31a2d02cf2d429129825225721321a1d51d61971581190d909a05a000081b) e e) (n (l 0x171134534124113d238f39535630d3142ce2cc2d728f28d2902542092161d11d51921931541150d60970570004718) e e e) (n (l 0x192da2572580580175184d34944554114163d23d03d939139a35234e3553162cc2d42932952562171d71981581190d909a05a001475b) e e e)))) (n (n (n (n (l 0x140165575184d24523d03d538f3983503543103192d12cc2da29128d29625325225921720e21a1d31d41951561170d809905a000485b) (l 0x1429515510a0913d339434f34e35231030e3152d02cf2d029225124a2111d21931531140d409505500105d6) e e) (n (l 0x161561140d40913d238f39335035430f30d3152d02ce2d62912902932522512121d31941541150d50960560010657) (l 0x165575124534143d839238f39535135035931131a2cf2cc2d62932922982572502592132141d51961571180d909a05a000081b) e e) (n (l 0x144d44114153d13d639239039735135831230d3192d22cf2d52932962532542151d61971571180d8099059000075a) (l 0x144d54974544153d03d639138f39835035931130d3162d32d22da2972922982532542151d61971581190d909a05a00007db) e e) (n (l 0x171961964514123d438f39535035331030f3172ce2cd2d229324a2542112151d21d31941551160d609705700086d8) e e e)) (n (n (l 0x181991544d84954114153d438f39735135631130e3192cf2cd2d32922902972522562132141d51961571180d8099059000879a) (l 0x124534123d439334f34e35530e3162cf2d728c28b2942512502552102161d11d21931541150d60970570000718) e e) (n (l 0x144d33d13d03d53923903973503593123113162d42cd2d829529129a2562522572132181d41da1991951561170d809905a000085b) (l 0x154d44d74964944114163d13d839934f34e35a31030e3172d52d12d82922932542151d61971581190d909a05a000079b) e e) (n (l 0x124514143d939038f39635335731330f3172d52d02da29428d2982552522532112151d41d619219815615a1191170d809905a000089b) (l 0x174d44934544153d639139039835034f35931130f3152d22d62922932542151d61971571180d8099059000071a) e e) (n (l 0x164d24544114173d739039635135830d31a2ce2cc2d929228f29525424f25521321221a1d31d81941991551561170d809905a000089b) e e e)) (n (n (l 0x154d34124114143d13d538f3963523563113172cc2d829228b29924e24d2542132171d41d51961571180d809905900007da) (l 0x172544d54924564133d13d03d739835034e35931130e3162d52d42d22932542151d61971571180d8099059000471a) e e) (n (l 0x172962971d61d714a15710a1124133d03d439138f39535035631130d3172d22d12d329424a2522131d41951551160d60970570020698) (l 0xd2d60520560120144d54934944554163d739038f39835134f3593113103122d32942552161d61971571180d809905900146da) e e) (n (l 0x160d14133d539634f34e35431030f3142d22ce2d12922552102131d11d319218914a1140d50960560004697) (l 0x174d44954544133d639534f34e35831030e3192d02cf2d62922912972512582122131d41951561170d8099059000079a) e e) (n (l 0x141d14133d239039434f35531030d3162cf2ce2d129224a2532112121d31941541150d50960560004657) e e e)) (n (n (l 0x190d90955144d54933d03d239138f3963503573113182d02cc2d929128d2962522572132141d51961571180d8099059000879a) (l 0x144d44964554114173d23d03d839139935234e35531331a2d62cc2d72932942552161d71981581190d909a05a000079b) e e) (n (l 0x182591144d34114153d13d639239039735135831230d3192d22cf2d62952942932572092141d51961571180d8099059000879a) (l 0x144d54964564173d338f39535035830e30d3172d42d12d929028f2992522512582122131d41951561170d809905900007da) e e) (n (l 0x124534123d338f3943503543113152ce2cc2d628f28d2972512502522131d41951551160d609705700006d8) (l 0x170d70955174d34944564183d13d03d939239039a3523513563153132d42952562171d71981581190d909a05a000871b) e e) (n (l 0x155184da4944574133d03d639139934f34e35631531231a2d12d02d72922942532552161d71981581190d909a05a00007db) e e e))) (n (n (n (l 0x195513d239435134e35331230f3142d32d02d629028f29725024e25821121a1d21c81d61951931991571541581151180d60da09709905a000095b) (l 0x155174d54964524534143d638f39835034e35a30f3192d02cc2d42932972522582112151d61971581190d909a05a00007db) e e) (n (l 0x155194d44974564113d238f39335630e30d3182d02cf2d829728d29a25225025a2152112141d31d91951961571180d909a05a000089b) (l 0x155134914163d03d739139834e35930f30d3152d32d02d42922912962522572132141d51961571180d8099059000079a) e e) (n (l 0x1919819a15715a1171175154d64934943d03d539039635035831130d3192d12ce2da29128f29825225921321a1d71d41951561170d809905a001881b) (l 0x162971d718a14a1124534143d539038f39635134f3573113103122d328b2922532141d41951551160d60970570014658) e e) (n (l 0x175544544124163d13d539039635334e35a31230f3182d32d12d92932922972542552161d71981581190d909a05a00007db) e e e)) (n (n (l 0x90490174934944163d03d539139835034e35931130f3142d32d12d52922962532542151d61971571180d8099059000875a) (l 0x134944524153d439038f39634f35730d3182d02cc2d52932912962512522131d41951561170d70980580000719) e e) (n (l 0x144d53d23d03d63913903973523513583133103192d42d12da2962922952532572142181d51d61971581190d909a05a000081b) (l 0x152d62952180d30d80930934924544114153d638f39735034e35831130f3142d32d22932542151d51961561170d7098058001c699) e e) (n (l 0x181554964514123da39038f39735334f3573143103182d52d32d92962942932512542122191d81d51961571180d909a05a000481b) (l 0x185534524554114163d939038f39a35234f3573143123142d32d72932962542552161d71981581190d909a05a000079b) e e) (n (l 0x165174d84954914133d03d43903953513563172cd2d829128c29a24e24b25920f20c2151d31da1921991541561170d809905a000089b) e e e)) (n (n (l 0x1a1d54d44d24564114163d439139735234f35930f30e31a2d02d829728b2982552522592132141d51961571180d909a05a000481b) (l 0x194934944554163d439038f39535335135931730f3192d82d02d92912922532141d51961561170d7098058000075a) e e) (n (l 0x155164d73d13d03d83923903993523513543133103162d52d12da2972922982532542151d61971581190d909a05a00007db) (l 0x124534114123d339434e35530f30e3162cd2d728f28b2942502552112121d31941551160d609705700006d8) e e) (n (l 0x191581134974584133d539934f34e35631130e3162d42cf2d42922902932512552102151d41d71921961571180d809905900087da) (l 0x165585134974544153d739238f39935034f35631331131a2d22d02da29829129325a2092141d51961571180d909905a000081b) e e) (n (l 0x160d60914133d239039434f35531030d3162cf2ce2d129224a2532112121d31941541150d50960560008657) e e e)) (n (n (l 0x161170d70934513d238f39435035531030f3162ce2cd2d72922902942512552132121d31941551160d6097057000c6d8) (l 0x155174d64d24544163d839138f39a35034f3593113103152d22d829728b29225920921a1d31d41951561170d809905a000081b) e e) (n (l 0x1a6144954544524163d03d539338f39735335931030d31a2d32d22da29629129725a2092141d51961571180d8099059000081b) (l 0x134964524554134143d539634f35830d3172ce2cc2d928f28e2942502542122181d11d71931951561170d809905900007da) e e) (n (l 0x194d44944564153d03d539139734e35831230f3162d32cd2d92912902992522532141d51961571170d8098059000079a) (l 0x152d52930d309405400f0124534143d539038f39635134f3573113103122d22932532141d41951551160d6097057001c618) e e) (n (l 0x192175194d54964524544133d538f39635034e35830f31a2d02cc2d42932972512582122151d61971581190d909a05a00047db) e e e))) (n (n (n (l 0x155164933d13d639139435034f3583103172d02ce2d929128c2952532522572122181d31d41951561170d809905900007da) (l 0x1321205201039235330e30d3112cf2cd2d428f28e29125024f2101d11921521130d3094054000c595) e e) (n (l 0x174d54944914163d03d639435134e35830e3172d02cc2da28f29825324a2592152112131d21d61951991541571180d909a05a000089b) (l 0x155164d24574183d03d939238f39a3513503543133113162d52d22d72932942552161d71981581190d909a05a000079b) e e) (n (l 0x182d82972992572592172181d81944524554124163d23d739338f3983533503593133113142d42952552161d61971571180d809905900246da) (l 0x172d92931940540154d44d44924554114163d13d739834f34e35931030e3122d628b2932542151d61971571180d8099059001471a) e e) (n (l 0x150d50903d139234e35330f3142ce2cc2d528f28d2912502532122101d11921531140d40950550008616) e e e)) (n (n (l 0x175924133d03d239435135431330e3152d12ce2d629028d29725124f2582122191d31c81d51941981551561170d8099059000085a) (l 0x155124114143d03d639139834e35930f30d3152d22d729329129725624b2532122181d31d41951561170d809905900007da) e e) (n (l 0x164d34153d13d03d839239039735235135931431131a2d52d22d42932972542582162151d61971581190d909a05a00007db) (l 0x134944524534143d538f39634e35731030d3182d02cf2d52912922532141d51961561170d709805800006d9) e e) (n (l 0x165155134114173d539039834f35631130d3172d22d12d829329229925224e25a21320f2191d41d51961571180d909a05a000085b) (l 0x1931631828c2992562561561164d34944554124114173d839138f39935234f3543152cc2d32942552161d61971571180d809905900206da) e e) (n (l 0x124534124113d338f39435530f3162cd2cc2d728e28d2952502542112121d31941551160d609705700006d8) e e e)) (n (n (l 0x154954514133d439038f39635234f3583103172d32cc2d92932912992542522562142151d61971571180d809905900007da) (l 0x154d64944554163d739038f39835134f35a3113103172d22d929328b2942522542132191d81d51961571180d909a05a000081b) e e) (n (l 0x192d82d91561591161164d34544114153d23d13d739039835234e3593143123132d528b2942552161d61971571180d8099059001871a) (l 0x144d64954954574133d03d839138f39935035a31130d3172d42d829628b2992522532141d51961571180d909a05a00007db) e e) (n (l 0x155164d34544173d538f39635234e3573123103182d22d12da29128f2992582502592132141d51961571180d909a05a000081b) (l 0x144d74114153d23d639239139935034f35831331131a2d42d22d62932952542582172151d61971581190d909a05a00007db) e e) (n (l 0x165575194d34524143d03d538f39835135035a31130e3172d62d22d229824a2542132151d61971581190d909a05a00007db) e e e)) (n (n (l 0x165155174584103d238f39534e35731330f3162d22d12d929328d29a25125025a2132122191d41d81951961571180d909a05a000089b) (l 0x134944524534143d03d539634e35731030d3182cf2ce2d52912922532141d51961561170d709805800006d9) e e) (n (l 0x140d40940540113d238f39335035430f30d3152d02ce2d62912902932522512121d31941541150d50960560010657) (l 0x134954524544153d738f39635035830e30d3192d02cf2d42912972522542132161d31d51961571180d8099059000079a) e e) (n (l 0x155144d64924114133d13d539139935830f30d3172d02cd2da29628e29825225721321a1d91d41951561170d809905a000081b) e e e) (n (l 0x1a0950955164d54974514123d639039834f35930f30e31a2d02cd2d72942932922512592132181d41d51961571180d909a05a000881b) e e e))) (n (n (n (l 0x185524564143d23d539139039635334f3573133113192d22da29328b2972542502542191d51d81961881571180d909a05a000085b) (l 0x134944554123d439635530e30d3172cf2cd2d828f28e2962512502572132102181d11d21931541150d60970580000799) e e) (n (l 0x180d80934944114143d338f39535134e35630f3172d12cc2d82922902952522532141d51961561170d70980580008719) (l 0x155174d64d44964114153d13d838f39934e35a31030d3172d22d12d82922932542151d61971581190d909a05a000079b) e e) (n (l 0x185975974984534133d539a34f34e35931230e3192d42cf2d429129029025a2092131d21d51911951541561170d809905a000085b) (l 0x152d628b1130d309704b05700b0134924544114153d638f39735034e35831130f3142d32d22932542151d51961561170d70980580024699) e e) (n (l 0x164d74944554163d03d739139835034e35931130f31a2d429228b29525324b2552142181d31d91921961571190d809a05a000085b) e e e)) (n (n (l 0x1a1565514123d439038f39634f3583133103172d22d12d729429329925124d25a2132122181d51d41d91951961571180d909a05a000489b) (l 0x144d64954974554133d13d839038f39935035a31130d3172d42d829628b2992522532141d51961571180d909a05a00007db) e e) (n (l 0x1a1d81d71d65134124114143d539238f39935134f35a3153113182d72d22d72932982532592162141d51961571180d909a05a000c7db) (l 0x144d54934944554163d739038f39835134f3593113103192d22d32942552161d61971571180d8099059000071a) e e) (n (l 0x144153d03d63923913943533513553133123172d12cf2d82922902992562532542151d61971571180d8099059000079a) (l 0x155144564114173d23d03d839139935234e35a3133123162d52d32d72932942552161d71981581190d909a05a000079b) e e) (n (l 0x154934944114153d13d938f39835035a30e30d3162d32d12d72962942972522582132191d41d51961571180d909a05a000081b) e e e)) (n (n (l 0x1135330e30d3102cf2cd2d228f28e29425024e25221120f1d01911521130d309405400005d5) (l 0x191534934544114153d639039834f34e35931130f3172d42d22d52922972562532141d51961571180d8099059000475a) e e) (n (l 0x1655a5134114143d13d539239039735234f3583113192d22cc2d72962932932582092191d41d51961571180d909a05a000081b) (l 0x171d95934994524574183d339038f39935434f3593153103112d428b2952522532141d51961561170d7098058000475a) e e) (n (l 0x1a5154d64974584133d23d539039635134e35931430f31a2d22d02da2932912942552161d71971581180d909905a00007db) (l 0x191995564934944114153d639039834f34e35a31130f3172d32d12d42932982522572142151d61971581190d909a05a00047db) e e) (n (l 0x165554d94924133d13d738f39835135035a31030e3162d42d12d32922972542582142151d61971581190d909a05a00007db) e e e)) (n (n (l 0x155133d23d13d639139735235035931030e31a2d32d02d82942912972552532582162122191d41d51961571180d909a05a000085b) (l 0x151555144964534523d03d638f39735035830d3192ce2cc2d52932902922512572132141d51961571180d8099059000479a) e e) (n (l 0x154d44934943d03d539039635134e35731130f3182d02d929128b2962532572122141d51971561180d8099059000079a) (l 0x144934984534574144153d639734e35830e3192cf2cc2da28f28d2952502552122161d31d61941991511571180d909a05a000085b) e e) (n (l 0x164954944534114153d03d739834f34e35a31130e3162d32d929428b2992522572132181d41d51961571180d909a05a000081b) e e e) (n (l 0x1919518e18c1860460155164d34944574114183d13d939238f39a3523503543133152d52962562171d71981581190d909a05a001871b) e e e)))))

private def c6_s0 : List Nat := [0x1130b2c2b108ca31088cc3128c22224898562119462111986251844448010,0x248b0308c23132c2424448849218944915911438320,0x54c2c90c242090aca292894c3288852185a9859218484a619444287080c23292cc228088caa61218592184841215944a61944429530b24309092230c2850e10811452194461110154c2c30c242090aca292888a2a28ca22149215521a9962511d0c00018,0xcb2c2c2a308a23088cc220888f2261688612104864912485611a4440831c,0x9494851a59452585449844a88c32a8c0223c81841915246911844456184846111a087072404c2310ca42a90c4a3530a2c332886a0610646111a58456118469111a4c8a3490c0261894516194843490c,0x28916646491960488152056930aa903248ad26b0198426148861215844a2188442430954501d24cf2c938c34a5080445861406585c013042033084c2910c242b089443108848612a8a03a499e592718694a10008b0c282cb0b802609861215844a2188442400822c2c30ac42c908a43308c4221a4885421988419128461111a24433108322508c2223400c08816646491960548159124b242b0c3090912aa22b0620c41679c6246a049498e0b4c2ec8a1000078240aa88ac18831059e71891a812526380d30bb22840801e0101421488419184446554545840d318f38c40b48934a1c12176190850000b046154545840d318f38c40b48934a1c02176190850400b00606581102cc8c9232c0a902b22245851480659146452416643028c0b102a40b082420d2432c0c902bc2b208916145201964519149059530aa903248aca6b01984621448525194844440c22c2c30ac42c908a43308c4221a199452184965211d,0x1551349140f38d30b289207185103081000172cc2a10c423310d3220c8c222345986211988699106461111a0060a40b082928cb028c09102b25086211498662106461111a1065565114cc3ce2cd1c940a4832050426006995c0070460a10c422930cc420c8c2223220caaca2299879c59a39281490640a004c02d32b800e8845261988419184446401815611108a42890b122248a4a329088966150841918846621a6461111a5865444544cf38c2c724d48a4032010855c0699600030460b30a8420c8c423310d3230888cac32a222a2679c6163926a45201900042ae0b4cb00019661064621198869918444640181102a40b08242090232c0a302b2408088152058414946581460564290a242c488922928ca4222148661188443431c,0x8b0cc2210882222492559216144851044438210,0x5309243090b4c2d10ac22288c222146984a515846511848438d10ac222c2c22214598448512148b128ca232908d0220291625194465211a00405081030308,0x9944611918468561655718b49138f41320c2893475010840c0699008c1181585955c62d244e3d04c830a24d1d400210305a640230060490cca2b088c22a88cac3030c4a22a5604181250622144864816506441661243328c4a308889096184444450e6195c34c554b49130f24a40d39620750408605a0001f043186570d31552d244c3c929034e5881d4102180681007c00c0c404642b020c09283110a243240b283220b28428248665158446115446561818625115,0x31232a0d082420c322a48c282220b32525248521184446585d65544503ce3531c648b28c2481440c2040009c718,0x830b0a2908ca222888222cb08c230888d1865949612118452911e54c24908a22530b442b08c2421c2985a215846445848439222a0a30b0c42a24206041830e3230194625185854612154c34909242448d222d10c242b088725618584861584521190445614944411164ac30b090c2928890a2088b00282062a61a48492122469116886121584434220,0x1328a22b0b0c4a22289125616884a2150846518585111884449920,0xa494921884489761454958720f40a49334e2cc45911a1460400c200cd920248b422908ad30924324ac2420c0901245a11484569849219256121020081432ca4a488c8a24ac2abaca0e91281e51a99c61688643230810a0800178648c2abaca0e91281e51a99c61688443230818a0800178448508525184462111d5d65585121d13d04ca34b38c2412060051030802b0471759561448744f41328d2ce3090081811440c200ac01c,0xbacaa842292681e71a61650c392c0a2061020006e59150914944851891645121,0x695585521524566658496915223322a48b4a3228cc43110c2420c88b26151246221165850220,0x10309442910a24292890a2a28c2c25288b122594445118585461196165454915cd40e4cb24f50c2860881d96840c10003f1442928a8a32cac2c22a28c121114461114986121584651109,0x12612484a518044565884459130ac42310b242448a443308c4230888502288985621188592122452219846211844428014,0x12c2d08a4224088823330c4a30288b24212656251814458814,0x3442288c222930c242b08ca222c2605441988622184845819205a92408902a20c443090b528d08114981a2054418485a8b681050d108a23088a4c3090ac232888aa5111446161518489915761521448c44a38f40d2d35890c718211a040012c3206455d854851231128e3d034b4d62421c60c46810004b0880a28cb2b0b08d322aec283247988a042652a71ab164863842340800238630c8abb0a0c91e622810994a9c6ac59210e188d020008e10c0c4068845118445261848561194445444889230c0a3020a0a422888cb030a0b51445a44451188961251d1050714,0x508c2ab4888b2861248465185446119185211944438014,0xa58602140842118444611166986575955131524503ce34c2ca2481c6044083000530451a6195d65544c549140f38d30b2892071801020c1014c014,0x14b2c8c2288c2c2a3093252114844918445a218485611124a422908923088c242b088900209186511144644564861511a6995d418961548e4d031644d3cb287103205081000570c61a65750625855239340c59134f2ca1c4088143040015c2181840724,0x50cb2929223228952ecb0a2ab1252299e81c59a6241b430e40408028802d8650bb2c28aac4948a67a0716698904d0c39018200a200b611414218446595884488b2a90834a2c323220b534404142925248621125,0x30b94aaca249a281e71a6164123082b2386102000beb94b30a2a4a689681e7186a440228c008c8e1840278248b94b30a2a4a689681e7186a440028c088c8e184027804869959252196465591624529,0x5d65544934503ce34c2ca1892181c51030810006324c343088c2c908243230a443090811261a1864611185221848448106488a930d0c3090830a082001261a184461648412191852218484044c89122920d0830c8c922520c882cc62152619186111a6162111d1c0123088c2c90a282910c242c208311054986461a6162111e1c11222a4c3242c24202918446112052218485841060a0a882a4c3230c4223c3822461118448148861216104144001400a2292c310892acbaa3244a89a071479a5988902823b02001840218248b2ea8c912a2681c51e69662240a00ec08086100860120a30698592121864615946251195d65544d14903ce34c2ca1c62481440c204000ec718,0x9218544611084596191869518844384908c23488b2c34a8c4221c8146911885421112103020c,0xcb032cbaa9a46a262079c59252840e286234102000d68944211899624519,0x52cb12ab02a4c8b12310a8f2521494659589841811c,0x2961994625108458115046211126586965574d449140f34b38c20a244047185003080730441961a5955d35124503cd2ce3082891001c61410c201cc010]
private theorem c6_ok0 : verifyRange 27 312 c6_gt 0 c6_s0 = true := by decide +kernel
private def c6_s1 : List Nat := [0x4b0a242528c4a2b0882230888d30b8caac3a27189207a6416692a141b220ad0408003b863025851212946251584411184446585c65561d138c4903d320b34950a09910568304001dc4b0a242528ac230888c843089846511214445848459760658715244e20c40f3554cb50a2416446800c201ac1145d81961c54913883103cd5532d428901911a0430806b00504b094a2242c88b0888cb0bac38caa291c7a06106a8996494286c88102000de18c30bac38caa291c7a06106a8996494284c88182000de10c0a301a4629115962211d61755458745240f4ce20b30d24a0c4185081000270c7185d55161d14903d33882cc349282106143040009c21c,0x230b243128b2a32888b244511859218945951944458214,0x2944611a5861111e65a5976073944934113ca30b3492150441460030807f047196965d81ce5124d044f28c2cd2485401051810c201fc01c,0x2cc20b0ca43130d243128a4a22c59841619486261a486251494458214,0x490d4a23088223128c2223cb2e3b042a81e6a24a472652859808cc80d0610a2010e08e0921a944611044625184447565c76085503cd44948e4ca50b30019905a0c2144021c4908c23128c2223a00e0921184448589461111e5d66081872503d138d51255328b30169900510308083047175982061c940f44e3544954ca2cc01a6411440c2020c01c1222288c30a222c2423222464812504141610521114461818505a83088223112c4a23a18c089192049410505841484451186061416a0c22088c44b1288e843030e05118156161216175945484113d324d38c28b4851871030810007b148185d651521044f4c934e30a2d21061c50c204001ec420,0x24441811504141110404186061418105a82a088830c0b516d081850510444011891615121,0x10a8d223288b4c323082a23088b114585469119445a619184151184458114,0x20618a4491154446111e6955d66191d349120f38a30d2d02540420c5106000930471a5575986474d24483ce28c34b409500083144181024c01c,0x291184651104462912265a5565d821149325038c3cd2ca50110518700308097048196955976084524c940e30f34b2940041461c10c2025c020,0x8946911648615105465111e44a30a882a32888f251514862155115961a8866110a087051c,0x625849466105859219486161266995955185c94d241138f30d2ca0c51081c60810009f0c91a65655461725349044e3cc34b282144207183040027c224,0xd108243088c4c3090ac2234c2c32e4a6a1a89e81c594624a86390c84d0a2020014618c1a210486111898612158446585865c94d43513d038b28c4950872190da144040028cd10ac23088c4c30908c84306884121844626184856111a5985c950818d44e48f4132cc2950da1d90810051009b0c6166172542063513923d04cb30a542687643040144026c21808c3488890b222c22242c2eb28490aa271a9a481e61650c2b23881840800478a40c2eb28490aa271a9a481e61650c23238a184080047884040c0111858446184449575984d550944f40e34a30b4871880401440c2022c724,0x24856510844911858606198462111a0b020c0b083110a24324090830a0b50830248565108449118586061984621119,0x227104c4661098562164861310244e233084c2c90c26204200227104c4661648584151061310644e2330b242c20c2620c2020e005e463911496621216576155884d449140f38d30b24a0c61c214404002ac3206576155884d449140f38d30b24a0861c314404002ac220,0x24c6a6118841218986121021262310c4c309081040024c412161044418986121061262220c4c3090830408400151185565a12565761654948b4503d438d30a4c72060c214404002bc72465761654948b4503d438d30a4c62070c214404002bc624,0x10c8c922520d083220b31261a1846216484921048646198861210224c2310b242490c8c3310c242041001921248412111064618485841910418c909242c208883230c24322083040840012c8864649129068419105952188c42090b263230c2420490c5261188646184840820048620908883230c242c208324316104441918612106081080010830c8c923420b2b0bacaa89b289e81691c69461240e30a206102001664b230c82494291a496211295575984d42912d03cc38d481209005103087180a704a155d661350a44b40f30e3520082411440c21c6029c028,0x2caa83248a681e71a61651240ec2e28818408005b866109851211846221884465651548645340f38c34b2890c85c7085101000670c6033084c28908c23110c42232b28aa43229a079c61a59448442e38628808003386611846221884464218,0x9a832489e7166a049851038a22ca820061017685856215486211195124d118f38b40d309283207545084040006c31842c2b10aa431088ca892688c79c5a06984941103aa286202000365885521884464218,0x19245038f30b28920d1c41430810144c0bf40a23089223330c8c2321844911998646119,0x5108a420908ca2b08a423090c4a22c21859214a45891158616119462511e2050430b2429488ac30b08ca31288e852104846515845211848625115,0x1130b442090d243090ac234888722616884121a48612158469110e54a2c888a23112c88a2410608186596911044616151866111d,0xa106191524654185044416a0c8a220c3230a0b524d014941119496111216566175152123d140e30d2ca4c90c61c4085040032c3206566175152123d140e30d2ca4c90861c40c5040032c220,0x484651114441115584a11844468828a4232888222508c2223410c30ca8b12baa42281e99c69859490c23428e080184019903049965252446151256566175154c94113cd38c28b4832061c408504000bc3246566175154c94113cd38c28b4822061c40c504000bc224,0x921484411159865118444680b09242448b222488cac30b090c28c88f08302485211044566194461111910c2910b24249092232b0c2c28c8a9223c46149214546511844464818,0x4844511044556194461111e20a29088223288c2223c20e21951116511844478a1c,0x2c3aea2a99089c81e61a524592d0c20a080cb018406d92259184921258616111848475975154d120e40f30d2922c1246105003099600d7048075975154d120e40f30d2922c0246105043099600d70080930c8c2a10c4230888eacb8ea2a4229a071e62469650c4b220ac02006101a6489646111848418586441211870930c8c2a10c4230888eaeb283909a2aa071e62469650848cc322861020019ea216461a6162111d244b23088c2490c88b0b0908838baca2a3a68a071e91869651048cc082861020018e498646188447481c,0xc90a8a2d08942248888c3288c2c234288522124861911246221984501116144291092430c88923108c30a2c10a083064854516844a112444461944616119,0x4aca912924b4c8c122445485121854421124465615186611884458620,0x10b08a42d10c443108a0223ccb0b90b2a9a292071e6a861651238a334206102001ce28e32c2e42caa68a481c79aa1859448e20cd0a1840800738838a5855659496211216576155884d24503ce50d30b2890c61c2144040038c3206576155884d24503ce50d30b2890861c3144040038c220,0x911489645185847844ac422249485a1144461450e0c4041c,0x4984961a4862511e6995d66151d44d24503ce34c2ca243204185081000ef0c71a65759854751349140f38d30b28908810614304003bc21c,0x216548944250246191266995d858951349140f54e34c2ca1481c4183081000f31491a6576162544d24503d538d30b2842071460c204003cc424,0x10b0a442210c443108a02244858522110862214044886206995d855651349140f38d30b288149107183081000f71481a6576155944d24503ce34c2ca2042451c60c204003dc420,0x6845911918479422d242508c2420888b0a386986121994521186544841c,0x854441129866512265a55759821348f45038d30b509281106147003080ff048196955d66084d23d140e34c2d424a0041851c10c203fc020]
private theorem c6_ok1 : verifyRange 27 312 c6_gt 30 c6_s1 = true := by decide +kernel
private def c6_s2 : List Nat := [0x121a44626518961112661969655725349141430f38d2ca046207003085101030491865a5955c94d245050c3ce34b2801881c10c2144040c024,0x330a2c23108a42890d2c3290c2422c9256521848458a14324a888ac4a428c22254bb0a889a88a052c69e72458a6104b4c8e302006101f62942e281985161188452144869619486121110a4289089034b0ca43090b1022cc2ea8898aa226a071e91852c590d12c8e3061020020e50a05214484481a5865218485881152223c20c32324888832c8b5192544454458444a5761511351140a58d38f48b14c209647181003080eb14a17142040330a2c23108a42890d2c3290c2422218851211106961948612165045985d515311444d40e3d230a58b21925a1c60c2040041c8140c4289088834b0ca43090b2822a9256521848444a1011230a0f0830c8c922220cb22d4649585138451114896111295d85454d445029634f3922c430825a647181003080fb2242cc0c4834b0c2422abb0a8a9a88a052c69c7a45886104b238c080184075902821411611485121a586121890455710,0xb2aa0e9a292071e698594490330b8a206102002164184921448465184862511d5945531d149038f34b30a243217182144040037c31c20c2490a242328c2431288eaca2a98e8a481c79a598512110b8c18a202001be2484651921612189447421c,0xc9a88a479a71661252040e20a080184b2a087965151444118586061194c645448f34e2c930a4080471001550c2006c1182ca2a2888230b0c0c23298c8a891e69c59261481000e2022aa18400d96515146161818464018,0x10309442910a242928a8a30b094a22c1604181410626122064818505a881440c2510a442890a4a2a28c2c25288a922594445118585461196165454915cd40e4cb24f50c2860881da6440c10003f0922b08a422288a4c3090ca221228852515146595858454518,0x91861516845211104566189445851092432289423288a4a290892222418a24618545a11484441159862511521024a0ca822a0d083020a083128b514218545a11894454814,0x52ab20ab2232308f0a21854566189445851c,0x6585d65544d24503ce34c2ca2481c61440c2040013cd10c222930ca222c5115461a4465111e44ab0c2a30a0a2b08b2228706388956185461414561164450a087071444c2830d2230888932c2842a22e91ab1e62252072658a48633438408008f8620cb0a10a88ba46ac79889481c99629210cd0e1820023e1080828991546194448595d851558848f35128c40e4cb2431461c21010011b0c8195d851558848f35128c40e4cb2421461c31010011b0881914,0x185ca5565124d140f38d30b2091841591c30810005f5ca59851525344b40f38c3522011460046470c2048c1245ca59851525344b40f38c3522001460446470c2048c02434cac9290cb232ac8b12294a84186464912906441664c82320a882880c442c90c482900c202d488866415105201840510164862416a09a076450830c8c922520c882ca6514511a106191290644166288a930c8c2a10a4a3122c4223233212619185251844666161462111a244b42090830c8c922ca22c5831a1841219185221848408930c8c34cac4223233230c8451492188449576162942554d13cb40e30d4881411871000c2045c1245d858a50955344f2d038c3522050061c4043081170090528,0xbacaa89268a079c69859431243038a2061020024e698592121864615946251195d65544d14903ce34c2ca1c62481440c204000ec718,0x210a4a23089222a88b4c3128c2a2249494611854449410,0x14b0d242290c4c2130ca42c88852145421626109865210a14214b0d242290c4c2130ca42c88852461414461189447822ac42b490c30a2420e0e1094945256586225521492194843992164d509750331245034f38b29818524711a04004bc60c142030852cb13284cb2c8c922a4890b2ba8b2a3b041c92281879a59499213428830608004fa461414461189447595c45546083d239329131058d2c7242185683040025d12ad2430c28888383902961a484521644626109865210a52c3490a90b13084c32908518854144611894478930b0c3490c30a2420e0e101841965948452188849919645491254c42290c422c88c4c3290a42214c84b26a90ba849892281a79c594c0c286388d020025e1842621148621164462619485211091890520,0x52aa50a9ccb02ac9a2c4891052598861914146121054478620,0xa9869614585921148626109865210248c28288c23128c2224ca48412188561851a18914b09c43130ca42d40b1020cc2e02ca2ac969a272481e6946120863903342881026e18230b80b28ab25a689c92079a51848210e40cd0a20609b8408c121200a9869614585921148626109865210142a32c2acc30288f20456986561058621541145851c408ad30cac20b0c42a822890838951504589842619484047005d96165544d24113ce30b34a0c02481c608114404cc3005d96165544d24113ce30b34a0802481c60c114404cc200,0xbacc26a12aa27a071a5185a433239008028818409d8111858446184449575984d550944f40e34a30b4871880401440c2022c724,0xcb292c2288a8c3108ca230b0910861694691114462218944251944468720,0x15189965254146151266986565d52544d24113cd38c2ca0c8187085101001430c91a61959754951349044f34e30b2822061c3144040050c224,0x1323448c9230c0c902cc1886221248624118062016a2482300c442490c402d4134060181162212485a8b6821904c8d123248c303240b2a461844666166462112248c3088ccc2cc8c42244b902ca0caa4ca281c7946266925901b4384c2e2880800a38640b2832a9328a071e51899a496404d0e1b0b8a2020028e1100891a246181920595655419245940e3ca4cd3092c81d85c5103081000b3219166404ca490c44b490928caa8b2291281479c59a62608e400288184c2e09f824832aa2c8a44a051e71669898039008a206130b827e012066109851211846221884465651548645340f38c34b2890c85c70851010012b0c6033084c28908c23110c42232b28aa43229a079c61a59448442e38628808009586611846221884464218,0x892b242a888a23330a8c3008912a61158462165866219845211444438120,0x50c2a88c8c2308932661865644518442822465869755625445240f38c35328b2011c51840030814f0491961a5d55895114903ce30d4ca2c80071461010c2053c024,0x195976152535113d038d30b48a20719a1420c4040054c302b2a2888c2224a894525151444519604481820490186064816a4242090b322c32a842928c2a23ccb4049594561151894848b0b4430908c230b082429089222a888508658484121624542149461511d04808b0b4430908c230b082429089222a888508658484121624542149461511d0080324,0x2961864649112460611e328b0908243210cc23108a22234961461121161110e0c6021c,0xa1864614484511226586965d54c849044f34e2d430a2411c51801030815b0481961a5975532124113cd38b50c2890071460440c2056c020,0x32ca8928c230928f302acba890e9a26a079c616a9448640c108d320800af8638c0ab2ea243a689a81e7185aa512110306234c82002be10e0661658512188441118586121156165c551349545034f38c2ca1c9203199084040055c3140cc2cb0a24310882230b0c2422ac2cb8aa2692a8a069e7185943924043321880800ab866188441119216161848454214,0x12619184221148661188461110e510b248ab03220b33218498646108845219846211844434240b2824a08883248ab03220b315812506491663d90930c8c2a908a43308c4221a559612592859212210ca422a2429088d0240219484544852111a0081442c922ac0c882cac860a18194491195860611d,0x340b082420cb230c8a323048a902cc858661108845218844511a184490b0aa433088a43108d0c224a2164a159061016a68405106190340b082420cb230c8a323048a902ca548661114862111d5d85945524c74503ce34c2ca24120518400308167047176165154931d140f38d30b2890081461010c2059c01c]
private theorem c6_ok2 : verifyRange 27 312 c6_gt 65 c6_s2 = true := by decide +kernel
private def c6_s3 : List Nat := [0x64555451118444a9a6565d561429245038f35330b1092071460c2040057c428,0x6615586921448521185861211e6585d61d44d54913d034e30b2891486861030810016f1470330aac3490a242908c2c30908eb2c2eb0ea26aa489e81a71859448843430a1840800b78661a485211921616184847441c,0xb8eb2aa268a079c6985a451240c288184cb00800b98961444592194461111d5d61d54d15103cd38c2d22891481846030810016b14704b0a222c90ca230888eaeb0ea268aa81e61c69691440848c2b01840800b194452585111648651184447441c,0x1a7554465112629ab42ab02b26aa88a2494961e1408488c4a92c2810c3c23c090189525850218784780203040424,0x854515164451116586911844479369761959551244f38d30b4081c928614210304005ed31c,0x24a2a8ca22888c22254d32baaa2cc148a481c79a99660649028e308102002a6194216594c426104961312232424c8ac221108523288c2222c0901921264561108842919446111160081728,0x66115861614485251a4861211e6576155874d44913d034e30b283248685182101001830c703308ac30b0a242928d2430908eb2bb0aac3a6a2489e81a71859411243428c1880800c186618585251921692184847421c,0xcc22b0a2c2c90a2430b0d2430908d1161921548585869218484684180ac28b0b24289084830b0c2423208f11616484241921616184846411e1071518,0xebaca94a247a281c6985a6490330288184080d320c58521448652184859111d5d628751548f45034e30b4c52481066580c2040061c51c0a42890ca43090b2223abac50ea2a91e8a069c61698849028ccb01840800c39121644652184847441c0cc2cb092c28b09242890d243090892eb1438892aa1e89c6a061698c486290d32c040800bf8620198596125851612485121a486121115d62871125543d138d40c2d318908521a6580c10017f32c24b0c90aa42d243090888420658496145849214486121165171ca5854953d135030b4ce0c424621a0996010017b0c50cb092c28b09242890c2422aa2e394b0a92a7a26a061699c10848c4341b2c02002f6658496124864858484542145040290a243290c242c888eaeb14aa43a889e7206989963122902301840800b18a38bac52a90ea2279c81a62658c48840ac06102002c620e0c389646191924449129,0x1759551349140f38d30b2892071851030810018f5d65154932913d034e30b1491c81060c204005dc5285d65154932913d034e30b1091c81460c204005dc428,0x30b94aa8b2682279c6985a441238830ac861020030e259449196461919244a585d551329645038f34c48b1082471850c204005ac428,0x8c8b4232b0d0c2445616161925468620,0x2825a18551191845112665a5d661550949140c38f3532ca0481c41850030819b0491969759855425245030e3cd4cb2802071061410c2066c024,0x32c2caa8b9092281e71a6265944b420e30a1840800cf926514951a15545111944611121,0x3308ac2890a4a30b0ca4309093066149464858586521848498624,0x2585d65154d044f38d30b48a2061c510308101a641a712c2328a0a2888d223088929161448461194861211a61759325428645038f34c5522c56876481030810019f146185d64c950a19140e3cd31548b11a1d92050c2040067c41822ca892888a230ca4b09294b0b92b26a2a52281c79a62458a30e408c861020034629430b92b26a2a52281c79a62458830e40ac86102003462140c4825846514145111a446111256165545d349140f38c34b243288087185101001970c9185955174d24503ce30d2c908a2031c6144040065c224,0xb32c2e5aaa2292079c698994490d0a20610200e30316964619192444912d6566155d42d245038f3533052891080c21c604005cc52c6566155d42d245038f3533042891480c21c604005cc42c,0x330a0c2490a243490c2424c42eb2a4a891e8a071a61698e50cd0a206102032c034e39206614184921448692184849485d65495123d140e34c2d318a1da1440c2040658069c830a243490c2424a3122eaa842c92689e81871a592194132c0e30a2020035e1922eaa842c92689e81871a5921141b2c0e30a2020035e112066141849214486921848485759550849344f40e34c2c724a6061440c204006ac7200cc28309242890d24309090aeb2aa1092689e81c69858c494c0e2881840800d5906144869218484846205d55164d24503cc38d2c80ca2421c6144040064c3205d55164d24503cc38d2c808a2431c6144040064c220,0x3a232691c51a592818790184080aa8288bac0d99191144616111847464521d338a3492cc40f0480160c2144554052c11c2322288c2c22308e8c8a43a671469259881e0100ac184288aa80a5919185844611d007111931d238a34b25030f0c809604055414402ec288c30b0b088c23a18e223263a47146964a061e1101ac080aa828805d8511861616111847421c2cc3290c222329a290c79c6948166121903a810a2020022618c1661948611119,0xc81e69c3965124188882861020269036e31e80a70e59069251802222808612690226144616115005102892232308ca031e69c3965124181a220a12408006186308144911918465018f34e1cb28920c0911050d2040030d028c8c23210c21a11d,0x21251a55891a596591265122528d2cb310cb224414858911246211698696194455110e0880624,0x10d094a29289222288d4a32888f30b32a92ba6a2089c796694624382408d0c00a1840df8238c2ccaa4ae9a882271e59a51890e0102343022861037e00e19659584461a186951854545125,0x29918644891124658186064816a0c2a248c3230c0b52ad065849218494961a4849571164d449525140c38d3cb283207146099601001c30c9171164d449525140c38d3cb2822071460d9601001c308908308c424908242308c24310888acba690a22aa2089869c794592430c8e3020061019e4184621248461184862111514408308c424908242308c24310888acba6a2422a82261c69e516490c0e28c08018406389211846121884444910,0x44a2088b242ca8d2230888f225145469118444784908a43308c42b222d44214888492111446214944611884438408087051c,0x32cb492cb232a8b0a2228c24a44cb0a2ca92b9082489e69c616994188d0c28e1020039619032c28b2a4ae42092279a7185a650423430a3860800e5844041565911246515845494488d102ca09282c20aca28a8cb030c0b505210486245894454524,0x1532b2cb492d4c2cb08a42d10ca423ca616885418652118469210a54c3490b122d488923108812a61a486611884408530ac2309890a234d000600984043896558952985051a4465111a1870932d24a328c2c2422186521148465128861215844390c290c32908a42328ac22510c2421c3062185a984121884404020,0x61441116486511844458828ca230888b292104862155115a2112510b222824312887191186144611e1c303101050214230b0a2a4a2c288223288c2222c30a216151845911186191256176555935094503cc38d28b4812061c41400c2074c1246176555935094503cc38d28b4802061c41410c2074c024,0x4985161188452124465218484689308c422909223290c24234188492114862158844484181c614c2a2c2488ca430908d10306595065a49589152465259644a5755661350929244e40f2cd301219187004143081d704a1755661350929244e40f2cd300219187044143081d700a09328a4aa48ca4b092cb224ac2e9aaa08b1292269c7a0598510c8c28e18408006b89211486245884444424,0xcab4c8c24a441486191891478720,0x230c2c3430caa30a888a25419c52516844111844499465869755644e4d235030b3ca0491c81801440c2077c12451961a5d559139348d40c2cf280247206045103081df0091428]
private theorem c6_ok3 : verifyRange 27 312 c6_gt 91 c6_s3 = true := by decide +kernel
private def c6_s4 : List Nat := [0x149452121965259484a965405d351829148f2d030d3830482426991c6144078c3285950174d460a4523cb40c34e0812090da647185101e308a12caa90b290c2420c0941261458562114841219486121015d559460901345240b3cd38c299681205107183080db1242b28a90b290c4a24abacaa8c0099292281671e61a394c8240c2881840698e48bacaa8c0099292281671e61a314c8240e2881840698c484801261458562114841219486121015574d461645234f2d030e140284048243087181db140155d351859148d3cb40c38400a1412090c21c6076c400,0x61759551349140f38d30b289207185103081001e72c42290ca43090b0820c24856515216521894498b28910312893032c0a902520b30e485944881894498196054812905986242410b108a43290c242c2082aeaac9a80308a459e81a7185022b241220e3061039e2822eaac9a80308a459e81a71850223241228e3061039e20225955216521848404a00,0x2aa2c42692079c6a251859238cc2e0802881840f59661918542188461112159455221340f44d38b30a2431971c2144040071c3202cc3230a843108c22242b28aa442681e89a71661448432e3862880800e396619186211844484220,0x2aa2691289e62071a59440eb0c2881840800f78525885619125,0x12309243528ca22288b4c2308c2222c45164612486a5194445116984611844458414,0x32ba8b2a3b092281671a7985129901342883060800fb86918a4616151847553094c32909122248c222d10c242b088511612485851a444911698561184445431c,0x2c8c3230b088c244c32aa8b92b1082269879c516926088d0a38c006103ee09030caaa2e4ac42089a61e7145a498023428e3021840fb804016461918584461256176555944894113cd38a30b4c12071060050c207ec1246176555944894113cd38a30b4c02071060450c207ec024,0x15328d23148c2c3230911861a48465149451115886121684438720,0x499692519461612665a5d661550949140d38f30b4ca0481c4185003082030491969759855425245034e3cc2d32802071061410c2080c024,0x461164616151861912a61a6565d454a49140e3cc34b4c3209187081005102070ca1869959751529245038f30d2d30882461c3040144081c228,0x32c2eb28a949a489e81c698592d0e40c2881840801059265149564194961612961759955429349140f2ce34c0492071801440c207fc12861759955429349140f2ce34c0092071811440c207fc028,0x8b2924b248d24b292c3225cc2eb32a2a5169a482261e71a0b441200e30a2061041609630bacca8a945a692089879c680d1048238c28818410580584994925924692584961912965759851529349044d3ce30b0c82421c6144040083c32865759851529349044d3ce30b0882431c6144040083c228,0xd23148c44209091092169459112445a61a585611844458220,0x85191451118584461226996165d550849044f34e2cc2932431c5184081002170c81a6585975542124113cd38b30a4c9087146103040085c220,0x2951a1449111445961a4465111a0cc352894a34888222c90c2222c20c0661a944a5125465110445921844448518,0xa995165149564194969612a6586965d55132924503ce2cd3012481c61050030821f04a1961a5975544ca49140f38b34c0092071841410c2087c028,0x2a654594925924692584969912a6986555d650a4d244f40d38c2c32481851c2101002230ca1a6195575942934913d034e30b0892061470c4040088c228,0x54c2930a0c24908a43490ca4234a986485121692194846801865a5955d851349138f40c34518b2841c920100308227146196965576144d244e3d030d1062ca1472480400c2089c41822a2288c30b288c22254498452185165211a61955a5d62864534903cc38d50804b1c02430851021b0461865569758a1914d240f30e3542002c70490c2144086c01820a0a18,0x12614184921048692184848995d65182154d240d44f38c0c96822ca1c614404008ac32024c28309242090d24309090b2baca3042a9a481a89e718112d0659438c288080115a48512169218484842205d86545564d23d044c34e1c81892ca0400c2144084c7205d86545564d23d044c34e1881c92ca0400c2144084c6206195d65154d24113ce30d20b24a1c61440400c2084cb206585d65544d24503ce34c2882c91c61440c2040084ca20,0x1150a5432088c423c89852218846485020071422b2c3090a323222912045124461184461210a008021c,0x59951155186461266586975565094504cd3ce48c2ca0481c5184003082330491961a5d559425141334f39230b2802071461010c208cc024,0x10b2c5228288d05955056585a914261a1864210604602caa82b2c2d48a130d0c3210810030945425181466a115484a44aa92b4d0a52a4d09121658a44891414464114484a44aa92b4d0a52a4d09121658a44891414464014,0x1492c22a5108422808cd422ca1944654246a5189452514546091a54488214,0x20cb28ac22b120c8c22c86544554586521684428214,0x22ca948c4a23288f24951256415524541192444841c482aa30b0432888504388494615945699162461a525512a24acc8a34ad322c488930c8ebaa2284a6b1e82269871690a3105021b40041218220c323aea88a129ac7a089a61c5a428c414006d021048600806254a4625119447548ab2c294890222c258416114848515146411218465149443811412c20b08a42428a8a320890c2328a4a21c00a24155186511090870424,0xd10c2430288423288aac21414952a18884a211a4b2a2cac8aa930b0c24108302309654595915526161848210200604083443090c0a2108ca22ab08492c2caa6922a2e81e71a61650408c40e2060322848e08412c2caa6922a2e81e71a61650400c40e2060b22848e0041a254896245909664549161452502c3490924229092a3208a4221cc2e49422a9229a8b2079c61a58609030ed322840047e08630b92508aa48a6a2c81e71869618040c3b4c8a10211f8018a255a916a5591592444585c929549645350440f38c34b0c81876450810023b0c40952a20aa28ca0a5249445819205141a10505196050416a5242490a42324a86a8956a45a956456491110ca0424,0x62594466152220c2b10c443030c842b08c4230888524458185621908611126162110a0c20720,0x58692194845214546451804501148444846585d54d051148e3cd24b3162872061410c201a093c11002c3490ca42290a2a3228c022808a42222232c2eaa68288a471e692598b1439030a006102d049e058652114851519146011861444010,0x42c20b0d242290a323008a023290a42234858416114851918046185948468218,0x56175954d13d240e34c2ca5092071840c2040699095cb308cc2a108843228a8a2c88caa30a88ab02acaae9a291e81c698594a1240e304206c82004a610a1661198542110864515145911954615115,0x2c3490ca42a90c322808a4230088b016194855218646185804458014,0x8c88b028c0a1034a0a9232c0a282ccbb2c2ca2a9a282479c69859441238228c200d061046e0b21191160518142069415246581450595765859455345048f38d30b28824700518405a0c208dc8c88b028c0a1034a0a9232c0a282ca03221619084421494646521,0x1111a196161844469088c32a1495154518445111161420218,0x32b2ea8ac2672482279869059250ea0c0b420418013396511546911944454308cb2b222d44204a2161110e4a8aa28c22288889081818009114896161514464c90c242248b422908c223108aa220c2256011092423288ab02240c483420b529458485a114444141080860014,0x15451a16486251a4465111a12230b0a8a29128f15216246a212485511444428a90c88b5108521212944611244656148861111610202180c71a18,0x32c2eb2a3a88a481e726698594412334288184080137a061848512150841111d6195d65475124503d338d30b28920604510300209ac11c6195d65475124503d338d30b28920600510304209ac01c,0x5944551a4465111e6985d95561cf4d245038d3092ca214045182103002670471a6176555873d349140e34c24b2885001460840c1099c01c]
private theorem c6_ok4 : verifyRange 27 312 c6_gt 121 c6_s4 = true := by decide +kernel
private def c6_s5 : List Nat := [0xa92c04a81289232c89132c2caae3909a48a0a1e7166985121b420c28408013b8640cb0b2ab8e42692282879c59a614484d0830a182004ee11006650645491a14645111461911d6195955c751349140f38b34c2892011061400c209cc11c6195955c751349140f38b34c2892001061410c209cc01c,0x2061548602140842110444680c2d08b2228cc2310a2430908b30caaa2e30a92689c82c7966984940b42103801841378228c32aa8b8c2a49a2720b1e59a612500d0840e086104de00a0a30818552180850210844111196585d55164d244e40f34c2ca2461081c50c204009ec4186576145564d148e3d030d28b2460c720214404009ec3186576145564d148e3d030d28b24608720314404009ec218,0x985a211086511444456190846118444494aacd22c88c2aa4a218606101864216846561044468430c0c2030c8432b082223410c20551586511844444424,0x2161848512168462215444590b0c242890c442a888b04288485121a616445888458414,0x222a2c8ca2a54caec28aac49482669e61c922586d0c39010a2020050e19432bb0a2ab1252099a79872489613430e406288080143845009466a12565761551625245340f30e34b2831881c21440400a0c32465761551625245340f30e34b2821881c31440400a0c2246585d45564d028f35224c44e2c61c81440c204009fca24,0x29625550741348f38d2cc4462170c26450406040a2d352a54a292cc8a922a28a4a52ca92a203a691e71a59888cb9018a102030204c6b9211216a44a91644622192445111658a1541c24125533ce34b3094462186570da1010025f6050890b522548b223110c9222888a94b0aa049203a6a9c79a61689240cbb21b4080c0812b8a91644622192445562940854904c754e3cd30b4492065d864310100253605171458a1541c24125533ce34b3094462046570da6010025f2242548b223110c9222ab14a042a48263aa71e6985a249032e2321b0080129ae2820a1961858611192542562941c941549308f38d2cc4462181570c4040096d80858a5072505524c23ce34b3111881055c36010025b10202242cca332b24a492c08a822cc8b12294aca0ea9492099e71a61689220c404c0ab86080125a22166461919245911988512104444422840cb102c8c23a6a44a915245941610484192445115e308aa488a22ca0b083248af04b866151856a44a91144594121064915e0d70328cc22920cca3028c483220b0acc14aa84a09a439e71a59888a31022e184d3208011b9925411651114464119916245293522548a922ca0b08322088832488a22bc9115491650584192457825c4443248b223310a242908888450230065198452419946051890644161432b40a902ac88c9222a4a95145494521199449451c,0x50ca950b443348c5423c2a169512446455a2144841c508b0c8a8222228d0661518652144848518845911854451106146001c,0x1215445478b22cca2c88c88a1c18e32c10b2eaa690e79c696622a148123022862341001498238cb042cbaa9a439e71a5988a852048c00a188d040852600e206591848596175934885113d538d30b2901472461030810023b14813088d028a0cca2828c283220b524151055911914444420,0x125141462918144688b0d243288851061a0858111944790a2c08a490c10a0c08e2145811492182140801c0c20218,0x2cc2330a8c2b08d222088c8c2c90c22224684444585445986445544914c54173cc58b38d2862481c16800c20a6c1146191155124531505cf3162ce34a18920701a0430829b00505102cc2330a8c2b08d222088c8c2c90c22222918662118865218446151514459230cc42310ca43088c2a2a288b0028a9154615846911918444810,0x1494291994625122482b0b0a2c2290c8221c19024154586921984428220,0x1896525845699162461952a65869729655449340d30f44e2c81c6049140103082a304a1961a5ca5955124d034c3d138b2071802450440c20a8c028,0x28c2910ca42308c2225288b1461488652118461112944582145845c94d149541438d30b28f1412061da019603082a70451611725345255050e34c2ca3c50081876816580c20a9c01440cb22892ae22ca268a44a0a9c69859479030e18a132c020053e1922e22ca268a44a0a9c69859479030e10a1b2c020053e1122961648621191866114845111115d41160d24d140f54e34c2ca1892076426050400a5d2c2acc3242b08b230868620a5859218846461984521144444575045824934503d538d30b2862481d80d91410029748c2c90c423308a2222296156619215845918424210,0x1030b242490c2a20a880a2d08aac30888b2185558606164841510145a11844458614,0x5086221644499865551758825149340f38c34b2816851071800c20abc1246195545d62094524d03ce30d2ca01a1441c6043082af00908c8b122540d103240c322940b282d446458912a0688192061914a059416a01a07242542d10aca315090a1114444881610644196464919a05a9088a222440b083220cb23248cd02d413428458885421911494420,0x1230aa43210884210882223491855219945e25911478218,0x29559246155226996175955084934503ce34c2ca2431c6144081002b70c81a65761559421349044f34e30a2c22471460c40400adc220,0x9546111854409a6576155944d24113cd38c28b1002472031850810aec4006996175955124d140f38d30b2850092071840c2042bb1401a6576155944d24113cd38c28b0c02472041850810aec300,0x932c8c2230aa430b29242344986921548452122446118585491984428518,0x1510d242090cc223088422a88c423088822234a88412198442115446211844468418,0xec2eb2aa245a281e71a6144a640c288184080d321638a510545a11284511151861518444754b088c31108423230c422288822224c2e388a2a92c5a26a061e7144a640a18cd3210200586188296111862210846461884451104444585c711455258b44d40c3ce2894c814219a6430400b0d4b088c2108ca231088222221080a3829441516844a11444546185461111d4c2290882234a0d083108c2222a08882cc8114a510544a11444615184447461c,0x1985161588462164851218586121060165414d44893d134c3902ca5c8187685103099602c72010330a2c2b108c42c90a2430b0c2420a02ab0292899272061a7a2516b8e310d0610a232c058e921466158846218586121051c10908ca22888b302c40c4230888b02240b524859114661458462144861618484146045005954d205140b2893ce5cd31a2071440c2658182bf40ab28ac2c309082a80819851615884621648512185861210159501351748f44d30e4092ca201187605103082cb2000330a2c2b108c42c90a2430b0c24202aac024a2e99c81869e892516382310c0610a20596921466158846218586121011c00b10b2430b0c24242088820c921562121044418586121061c11308a423288a222cc0b103108c2222c08902c24846511444598162062118444581120585242c88a330a2c2310a2430b0c24202300280acaa69008a059449e72e698c1038a206134c8c15f8661588462164866418906541850414b108c42c90cc83120ca830a082a0559456161848405400,0xcc2ca8c2a2b08a023210c4a234198595185456118045011894468018,0x32882a2c888a430a8cc2308891248519446118546611844488620,0x6984461188611191861211844588c8b123420c3224489483220b12451684511183164451e518071434c22308c43088c8c30908c222a484698186051811204441844588192064416a490ad308c42308c223230c2422a20a2161918561164448585d655251320f2cd38c40a4491851c40c20406990b5c8c8b1232489483420c322920c882c262464912906841864524191058462048ca948b422c88c5224a444458146058419106491844589661754549334b44f50c38829024118764401a0c20b4c16022222c0a302c20c883248c222c2b30baa2a499a5a27a861c41481200c3b2202d06105a6444458146058419106491844584060492ad30c2230908aa4458585611918484524,0x698462158461118586121020b0b028bc23208c38b2228f0e0091d6061184616125]
private theorem c6_ok5 : verifyRange 27 312 c6_gt 158 c6_s5 = true := by decide +kernel
private def c6_s6 : List Nat := [0x818662585846116444a9a6585945d529244e40f34c4cb2062471440c20400b5c828,0x8928d22308cd233089330aacba692849661c79a822502310380184288d321718248c2ab2e9a4a1259871e6a089400c40e08610a234c85c6012219112458419245641910584320a482c80cc43290a243320c202cc620490191864215205a88928d22308d08b348930cd06b206414905901988652144866418405948604322248b083248ac83220b0a431198446118849319186421024b0a498c8623308c43230c8420430011251a44611e446691255d559349460938f2cc41128d0591881c30851000b7c1245d559349460938f2cc41128d0191881c30851010b7c0244322c20c922b20b0b9919644491690584192452419105988928d22308cd22a489290c0bb0112518465912959551749329130f34e2d02411c80061440c20b6c12859551749329130f34e2d02401c80461440c20b6c028,0x4c20cf40e45230d2c92872061055d55940400b9d308338f40c34720929148b105197556501002cf20708b08a424b0cc231088694856184965222cc2c30ac42ca8c2a243090428a890a20409016616185621650614121848214504841060080220a4423aa8499e21c88e612696814906090332280b28c2e1598238a8499e21c88e612696814906010332282b28c2e1598038aa610871e89839a4a041491618a332b28080c2e13f9038458625192144554cf08e44441230d2c92831d6206505040617098d6105533c239111048c34b24a0c75081961410185c2635041290cb022c0b082420a442290c902aa984a9c7a08a419869649420e40a32eb280801558aa89486581160584121052211486481551030530a4c2090cc2310884a681c7a212469859252818e290aac308080147a52114869812605841210522192054450812c28b08a43308c4221a4984121984621109,0x49946618596951814499030c442c9092430c8b4230b09222241916845144611185866110a0840824,0xc2880a2c889222430caa30a8c0a23465958118496521848488e180acb122d4cb0b28c8b2c89499654485211849488c30b223088aac289094228888b0e4056562459544051854464628,0x4184521618486199462510e030b242a322488c4830c89122bcb86106114858612186651894434551254825340b3cd38a3110c11c65d6004099602f30430551254825340b3cd38a3110c01c65d6044099602f300308b08c42888c242c888a899122464914846441124664109056965524c91425102cf31128e3481c60596170c401a0bbc1581322448c922908c882248cc82120acacaa4992284a2059e62251c69038c032c2e1880b41778991224649148442419905640580a432428c4310884842845846214446121644454c908a431108923308c422141114521984622164862110a1020928b302220c4222c0c902c22647191644444186448915906841510578d488923128b0c3548cca21a5301251660444188445819205848b0a2230908a8c284186661898586199462510e20c3330c4c2c30cca312887001822462116444911864564189054415d4ca2108b303420c4a32c08902c488146418886441240598c909242290c443308c422a0888221423232c0994421166068418946581120585248ac22308cc82248cc22120d082b49916651660584a600d70448c422c8892230c8ac83120a882ba18859118216121151c50a32cc8a248c48b2c892926518941254244911864609121,0x24c2310d222288d4c30908924859115461148461194461110a08409308c434888a23530c242229944111894658112064416a5242b488923088b0c3348ca221c5342045a98612111184092882a2308a223220cb03240b52055a58444a1040aa82ab22b248c2aa2c892926505952919544551914612521,0x918446125462651546051260ac2a10a2231088722558846085121030324,0x26659194925449526105861212265a59561751321244e40f34c2c12891441c6003082ff048196965585d44c84913903cd30b00a2451071810c20bfc020,0x49452110044661804459422c08a0b09242488c28b0308c222420a125148440111986011152a234a09283420c4a23088283020b5118549450518044547143242490a922248b2224b0c0c20c88d29856484921524491125860611a0860008c12b0088a902885848618646491819416125,0x89952255586665a48488932b28b3288c234289520959456961948589185143832824c2c10c04201093229088c22344986021008618518446801824a0420,0x26465912246441a6445919905241665995d45532924503cc2ce3492070581841406830830b05904c8cb22448c8834c88b23320a482cab32ba8aa65248a079859c69240e030308282d061061626465912245241a646641650191248ac831208b22c80a202d4924564164065916a01a0932a08a8708ca2c089120950454385811612106048104a822a1c2c08b0908100402b425912246641910616516459566424ca8b2a44aa4892230c8c9224abaaa2c9949224a079871a58640ec0c10a2020060e1922eaa8b2652489281e61c6961103b0306288080183844841966451246245a64649129,0x2c2a88aa2c33288f126148862911a44a1144443861c,0x30c2428c0cb0a882a244818442118445996975581544d23d038d2cc5882912470431840020c4c11465a5d560551348f40e34b31620a4491c00c6101083130050520,0x912824a148caa22a8c8a30929332bb052ab289a44a079c61a5a240638a33410808018b8648caec14aaca2691281e71869689010e28cd062020062e112245551559159646155a64449129,0x14a22a8b4225088a22a30caa3288c222448494a511544a111446551944489920,0x34c2310a2234b0ca43090ac22348115a611885111a58652184856111a206124ab4c2888ca430908d14308185a11a586161844494c48c9234a0c283c20c322220cb22d49195a516145e1144466258444a5824,0x4c8c122ca0b3230c8c283020b50991824599185060416a24ca3309242f12dc43490932ed0c3412651945811295982d75542934503cd38c4890c71826480401440c8c3285982d75542934503cd38c4890871836480401440c8c2284ca20889103128d3032c0b102240b5012166560958484141284ca20889103128d3032c0b102240b5012166560958484040280cc24b0cc423109242090b2c3490c24214b30584a2eaa089271469e92660c18ed3240200a2063e3040661258662118849210485961a486121092d858255751140a3c934e4d23070c66851010192031f410a3308c42090b2c3490c24212384259122464916605881a64589196064816a24ca9128cc24b08c42490b2c349084b0101986621188412184869419505841910438c0824a08328a4b492cc8b1229691219245491644491118861218644883108c82920cc43110c243120c882d41884641910622184862416a11a06202243248a922c889222310c2430c890aeb2ac0e9a89167a281c61a402512c8030a206106360902eb2ac0e9a89167a281c61a400512c8230a206106360100421944619584447430884222c0c422888cb030c0c902cc82154451114921861616115147030884222c0c422888cb030c0c902cc82154451114921861616111107072c,0x1654a5124d140f38d30b1492181845c70c20400c9c8308a42c90cca31288aaa52892c9a281e71a59828249000c22e3861061e08a2a52892c9a281e71a59828049008c22e3861061e00a146510966458914a5228c902a40b0824208ca30c0af0eb2eaa49a2a2069e71858851048628c134080cb018186b891464815205841210465186057475975524d151034f38c2c42882421460da0406580c0d240a902c20890b0c0ae84b818446014806611884651188061016a0c22300a403308c423288c403080b530d01946481610484186161815d1571090c122848b2224888c430c88e84851084911884469042a10a422c88a31082430908706308215085211644518841218484282180c423208483310c443090c483220b08641090662188861218906441611871090c122848b2224888c430c88eaa9a4b088a851a81c79660e0904ae00c286105f608e2a9a4b088a851a81c79660e0104ae08c286105f600e05219846195884444428]
private theorem c6_ok6 : verifyRange 27 312 c6_gt 184 c6_s6 = true := by decide +kernel
private def c6_s7 : List Nat := [0xa2a82292661c69e5162104ac28c38200610656418452198462111155141251330d3ce2ca1032090851c60400bdc31055141251330d3ce2ca1022090c51c60400bdc210,0x4b0d0c2348ca4a3c8614a61458592191154450604710c294c28b0b243222a88a0400e2185911466184443831c,0x125858552128451111e69765661354749044d3cc38a2d4243204185081003330c71a5d95984d51d241134f30e28b5090881061430400ccc21c,0x25846118446125444468888a24b0888b246141461950e422ac2894224088f2095284611112107000c0c50118,0x961424651114461251e65a5976145474894503cd38b30a4c81810841400c33b047196965d85151d225140f34e2cc2932060021050430cec01c,0x525458606144455211e6986565d354749044d3cc38a2d42432051840810033f0c71a6195974d51d241134f30e28b5090881461030400cfc21c,0x21232c0b482520c8824c8c1220c0b324454244a419104991824598464348252088830429323048b322458854a210444282641591132a24a530a4a2490c02242499406181862911d,0x252149466111884611844438412b4c2408c8224308f0485058522124461110a087000c,0x2c42910b243328a4a20a88c23208872085911461190443860c,0x24332884a25089223128a2222421851218846111044489911755851320a45024f34e3162d20471821436800d3c1206445d56144c82914093cd38c58b4801c60850da0434f0080610024332884a25089223128a2222225862118444111226445d455321829135024f30e58b4820471460da0034b048191175154c860a44d4093cc3962d20801c51836810d2c02002421289223090c4a2221204641a10609142456411105a910a9242b309222c8a8d32d0448621184441112110a32288c22888c302440b2824a0d0828a0c882d48854915598492124446412010a32288c22888c302440b2824a0d0828a0c882d4885491559849212444640201840210,0x2661498461128860211944492c2ccc29308c222089443010890a20925608599846116046021121c413328c23208c0c214890a66121446112886021194449130b122908c8c23109223088852261624611116149110a00206104cc24288c22510c04232888a2616244611188522194861110a44c2c48ac232909222140042585998485118444112886021111440320,0x530a4a2490cca30088f11452985251054665180447861c492b04294c3328c0223c40e00618186291256195945574c944b40d3ce3122812041871400c20d5c1246195945574c944b40d3ce3122802041871410c20d5c024,0x24cb4b08ca3128d2a2308c8222c96150459585511811408014,0x898619128469651a65a5d661419349139054f2cd3092881c10c51000835f046196975985064d244e4153cb34c24a2070031440420d7c018,0xca34aa22b2c88b23332c122549994091188612182449996985d650a5494904d130e3cd2c70481851000c20d8c12465a61759429525241344c38f34b1c0206144043083630090728,0x1984921494505129464111a2975582564d43d034e2cc4911812046801430991c3670460a5d560959350f40d38b31244600811a0450c26470d9c018230a490c28a528c8223440c09618184591849494a6175545932503cd38c2d24432041850810191c35b0c90a6175545932503cd38c2d24422041850c10191c35b0890832924a0cac0cb0ca922a52198492149448514144a51904468330924292890a282894a32088d003024848518514a519044688184b2b24aa4c2308922309088b0baa4a852621a81e7185a2b2419038cc8a102006a618830baa4a852621a81e7185a2b2411038cc8a182006a61080961818459184949582975544c958d40f38c2d24440c81850870400d1c32460a5d55132563503ce30b4911022061431c1003470890428,0xbacaa89a282479c69859439243030a206102006d64184921064606186449111d0c23288c2222cc2eaac9a22a881a79c616524390486304202034c868618a30baab2688aa2069e71859490e41210c188080d321a18428c2cbaa9a22a881a79c6145a4390482308006134c866e08a30b2eaa688aa2069e71851690e41200c202184d3219b802818465818604181190661188451119205852c0c3020c08c83308c422888c902c28614921244606186447451c,0xa595961494612522410b4d0c2a3328c022348495471098546184c4799181881092a8c3290cacaca0a8823c6516a6161849510146051260c70120,0x6984a614944051218665190447876585d45954913d038d30b4ca2480451060c201a0dcc11c34c2530a4a202890c3328c8223a3b2c2ea2caa489e81c6985a6512400288306102d06e66984a614944051218665190447401c24a2c089242b2892a30088b2551014526581860512612c30308c2304a8d0c48c8a1a612985411861665190447481c,0xcc2928b0a282890c3328c822441985251614505121866519044880200cc2c2888230c2cca3208911440989462590952610586121256556175944d225140e3cd30b0ca2071440860400ddc3246556175944d225140e3cd30b08a2071440c60400ddc224,0x1132c44a488c0c222893096185862110a4cca4929442508c2224408426652494a212846111220020224,0x4858658486251226565da5584d421244e40f34c2c124a1070051830837f048195976956135084913903cd30b0092841c11460c20dfc020,0x4955055964665516460912e6985995d52d445240d3ce4cc2432881821c5101003830cb1a61665754b51149034f39330908a2060c71440400e0c22c,0x24a28288ac2528c8223c494505129464111e087085d65584915103ce2cd3131c12890061440c26990e1c11c21759561245440f38b34c4c700a24118510309a643870070208c32b0a294a32088f1438414591124445a185460512161621755251140f38c34b4ca0c72460991440400dec32020a2c8892222d0c2a302890b0b10baa9288a079c61a5a6504392306c8a202006f641459112446151814484220,0x165544d228945038f34c2c86171c61440c20400e2c308cc821209203308c423088c483220b319112444641861609189057465c13232488b02320c882a48cb030c0c482c4841574f5c24ca292a322c88c32304892aca2a9a45224a071e61a58642e38c10a202006de1922ca2a9a45224a071e61a58442e38c18a202006de11204255246645891619129,0x24c34888a23530c2422c49869111446a618484582145223022d4c30908b1028a586055162c5093282cb2a88aa3228c24a4ac2cb94aa6a244a079a7185a219030e2b21080801bb8648c2cb94aa6a244a079a7185a211030e2b21880801bb844841559159246155815459129,0x1265a594165999619192454912a28cb290b322248cc43090c9225c258606118461951e1cb0828,0x12614584121298596184842885d359525445038f34c2d21422866040c70406990e5c5082174d654951140e3cd30b48408a1981431c101a64397102104ac08ad3094c30908514108114a61658428b0820c2c9092430308ca31289086219604181250662188851218606481661c80830b242490c0c2328c4a242baa9aca128a481c79869640653030438a202007261902eaa6b284a292071e61a590114c0c18e2880801c984402646491160648114054918606501840589082909e40499452545859218586061255d559351244940e3cc34b0ca2061c21440400dbc3245d559351244940e3cc34b08a2061c31440400dbc224,0xb2aa249948a079c6985904ae30e2881840801cd84255246645891619129,0x40c2830b042210a522888c5225088b216581844218a445981440ca0b09422c88c2c23a29869219144a11288612159444922294c3490c8a25089222510c24224188218541844218a445451c,0x6465816904a41650699186451816a530b2c0b48252092834c8c322d42b420650644a4165061916a448a83088431488d0cd0c3404619186291216585945572124503ce30d2d32890c41871420400e8c3206585945572124503ce30d2d32890841871430400e8c220,0x14b0a8435089422088c0c2348c222241a44111818448610]
private theorem c6_ok7 : verifyRange 27 312 c6_gt 203 c6_s7 = true := by decide +kernel
private def c6_s8 : List Nat := [0x20ca14a8cab24889234c8c3225458944919886121924499a6565d829455325049138f34c2c81c31051820400eac32469959760a5154c941244e3cd30b2070841460c1003ab0890728,0x6612484251414691194447985d950959349540e3cd2cc44704a19a2001440c20ebc11c6176542564d255038f34b3111c0286688045103083af00710a292430aaca223c50e096191845918496091256576155162534903ce34c2d12831881c21440400e9c3246576155162534903ce34c2d12821881c31440400e9c224,0x30bacaa84a68a481e71a616510c8e30a2061020076610954618456241254ca312884a23088b028a8cb030c0c902cc115490585860958614545244ca312884a23088b028a8cb030c0c902cc11549058586095861444424,0x4acb032b4a2488c2c30309111611044861814468620,0x48686584862512269765859551348844f40d38c2ca0c91c6102141003bb0c81a5d96165544d22113d034e30b2822471840c50400eec220,0x955055924699186444912e6985d95952d44cf45034e3122432881c2185101003bf0cb1a61765654b5133d140d38c48908a2070c61440400efc22c,0x1061044692194849112220c2088d243290910840bacab05169a4a2281e61c690092d3200e30a206107860902eb2ac145a69288a079871a4004b4c8238c2881841e1804024461958516521222480212a923282c20b0c89682512444581894505196061819205a8a0a882a490c12b122c2c23a39602512444581894505196061819205a8a0a882a490c12b122c2c2323160265149519150469258646091296175565132924503ce34c24b148107183081003b714a185d55944ca49140f38d3092c42051c60c20400edc428,0x103282c2308b2230b09110611086185864468620,0x4a192862912a6996165572944d140c3ce34b489146207103081003cb14a1a6585955ca51345030f38d2d22441881c50c20400f2c428,0x26464915244641410624109060416a1323248a082a48c483020b500d02646491190618589060416a0da04c8c922320c30b120c082d41340991924464184960416a59855750b4d26903513cc28e0c9648087181005103cf0da166155d42d349a40d44f30a3822592031c60401440f3c26859a01328a4a8c8a823492c32304894b0baab285a69148a079c69848ac9020e3061020076629430baab285a69148a079c698488c9028e306102007662140425524650584161912d4ca212892222c0c4a2828cb030c0c902cc5054415248609589161611d1cb132884a24888b03128a0a32c0c303240b314151054921825624585846462c,0x6446410906591864649199062414105a8c92924aa0888230b2c0cb0c8c12252519442596461912d,0x11659186291a5866911e20c2128b0a32888a22d308c234888b21554186511144461116245031c,0xa49496196469612265a5d559844851340f30d38b48a2411061c5003083db048196975566112144d03cc34e2d22890041871410c20f6c020,0x419646111869619946251266985995d54935094503cd38c2c32881821c5101003df0c91a6166575524d425140f34e30b08a2060c71440400f7c224,0x2b09c22c88c2cb2b091218545854218e4458520,0x14619186391266996165572534914143cd38c2ca146207103081003e71491a6585955c94d245050f34e30b2841881c50c20400f9c424,0xa986921a4465111445a2184856110a54c3490d2232888a22d10c242b0885244514466258896125160c20508,0x1165068459186461a1266986555972514d43d038b34c48a2031461c2101003ef0c91a6195565c945350f40e2cd3122880851870c40400fbc224,0x459664181961610584a9969761559348a51140f38d30b1491c81060400c20fcc52865a5d85564d22944503ce34c2c4247205181003083f310a196985d65544d240c44f38d28b2481c61440400c20fad928,0x4995065a64619192444912e65a5d56162d351148f40d38a14c204247181003083f714b1969755858b4d44523d034e2843081491c60400c20fdc42c6576156962d351148f35038a04c200245107183083e304b195d855a58b4d44523cd40e2803080491441c60c20f8c02c,0x130a0c2290d2432908d02614184521a4865211a2860130a0c34c2d2432908d0a300985061a616921948468418,0x5565d829449341130d38f2c921a641003085107183ff59729455849341130f34e0072c118921a643085103fb1c01759429855349140f30e34600b1c16992481440c20fec600024304ac08b0908116008656045248408e0028c2210ca2308894821116041819846211444658186064816a288a222b242490c30b042c2c30309292505184421944611129,0x135155884523d02cc34e2896170400c21441c6100d35155884523d02cc34e2572980400c21441c60f5d72451358855148f40c2ce3490ca0985c1007185103d30c9144d62154523d030b38d2422836170401c61440f4c2244d454859148f40b30d38904a0185c3085107183c7049135152164523d02cc34e2402816170c21441c60f1c02428c2210cc2310890aa9aca224247a069671850ab9220200e306107362901461108661188448554d645448f40d2ce30810a1490401c60c20e7c420,0x59551349140f38d30b289207185103081004075945514d23d038c34b2072862430851010038f1c81651545348f40e30d2c818a1c90c21440400e3c620,0xa2a52692279872059a48e30a22c4020061081694961152955349150a40d3cc38b0c92021c61440400cbc328,0xe92281e71461649a310a8a2061020289881e8446461191d140f48638b28930d0085411440c25130cbd088c8c23200c211191847524073d138c28b3490c8182153101002eb0c71088c8c23a92039e89c61459a48440c18a988080175a11191847421c,0x991a496125a6464912e6985d95562d44d244f40e34a303209087185101003e30cb1a61765558b5134913d038d28c0882431c61440400f8c22c,0x21a5a0551614184980c2824302ac08b09083024806141218156045848408024,0x1165068459186461a1266986555972514d43d038b34c48a2031461c21010041b0c91a6195565c945350f40e2cd3122880851870c4040106c224,0x459664181961610584a9969761559348a51140f38d30b1491c81060400c2107c52865a5d85564d22944503ce34c2c42472051810030841f10a196985d65544d240c44f38d28b2481c61440400c20fad928,0x4995065a64619192444912e65a5d56162d351148f40d38a14c2042471810030842314b1969755858b4d44523d034e2843081491c60400c2108c42c,0x155935092124503cd38b30a6176991441c60400c20ffd358825455148f40c34b38310a0856996170401c6109c3104d62095154523d030d2ce08428315a6585c100718427084155892135124503cd38b3041ca1466176990400c2105c71059524851349140f38d30b1842871585da643081004171840090c12b042c2422450805958114921122c40a308843328c4a24a08446010806611884651198062018405a8ca2928ac2090830c2c10b0c0c102c2c121461108665189449544d65484523d030b38d2572980c20401c61440f5d72451358855148f40c2ce3490ca0985c1007185103d30c9144d62154523d030b38d2422836170401c61440f4c2244d454859148f40b30d38904a0185c3085107183d3049135152164523d02cc34e2402816170c21441c60f4c02428c2210cc2310890aca2a9a24247a071869650eb9230610a202007363901461108661188448554d645448f40d2ce30814a1090401c60c20e7c5205945514d23d038c34b2062872430851010039f188154d645448f40d2ce30810a1490401c60c20e7c420,0x244289a089671851e69230e184080b2a288215a52184448525104484cc3cb38a3432425461c10051032f0c81290c2224292882242661e59c51a1121aa30e080288197a521844484220,0xd30d242b28f4c2430c8c3128a4a24491148615947a619186921494488620]
private theorem c6_ok8 : verifyRange 27 312 c6_gt 235 c6_s8 = true := by decide +kernel
private def c6_s9 : List Nat := [0x6610984a514886121e946251266585d55162524d140f38d30b14a68420718308100433149033084c2528a443090f4a312892b2c2eaa8b129268a079c69858853429038c18408021986618484a514887a51894494424,0xc2eb2aa265a481e722698512c9038c28818408021b881586960a5e0552912d,0x206141862915844611a4465111444592c2b443090c222b0881259148461119605a41290584141054818105984000051030a0c3148ac22308d2232888a222a14461118605a412905841884651191054416a428b148ac22308c0c22888a862851866918a464611d44a2b08d223088cb02c209483220b325854186291a4445451c,0x8ca32a8aaa0aac9230aaab234489121951554a51854458520,0x2984651584641158861210e4a42ca0c082310c2422c0c902820b51625948648112061216a61a070c14c2328ac23208ac4309086a461194585151464112984851a0448836565544d848e40c44f28d2d72480421c614401a110c1200d95955136123903113ca34b5c9200087185101684430080328ac23208ac4309086949112469816205841510521184461816a4a4b242ac42328c24a123860418a6065816506041584411192044814105a8088cb032c2ac23240a082d403425858114a611945611904562184843440c,0x30b28aa642e91481871e696892384c8c20a1820088ea4965259185a11216165155d348829030e3cd2d12411c60841430043f048185945574d220a40c38f34b4490071821050c110fc020,0xbaa92898eb2059c69e6144a2404c0a20c1820089641866918a460611d,0x298546185464515144890c2ac4321085265582159455984181080880410c84292894c2b10ca221496148214944a6158865110a0420320,0xcb2d24b292cb22d2894a3428c8a244caeaac4b0a2641689a7a071852408e304d08286008a609032baab12c289905a269e81c61490038c13420a1822298040419469596445919246065252ca232892232c0b482520c2a30c0c882d40656291891464624,0x9946918a46411818499330ac423109122b088c23130ca430888902489985621188489158446118986521844448024,0x4d23148852230882c30308f2ec0e928aac4946a071e5988a6c8828c43408018422db2389a462910a4461105860611d5d851548959335038f2cc2911c11192051800c2115c11c5d851548959335038f2cc2911c01192051810c2115c01c14c2490ac228b094a30088d0a61248516129460111a4c4a52880a3112c28a4420c103096150452984921584516129460111a1460c92a0c3348c5230308eb038909465185849585955034d25d13103ce34b2890881d9185101004474b0b0c2aac3490c12a1a19230b2aa049a4ba262079c6965121903b230a2020088e96161855586921825424224,0x2cba89a442a81871e6945a2488c0e30a08018422fa4252446061215d651349521030e3cd2ca4490c41c6142040113c3205d651349521030e3cd2ca4490841c6143040113c220,0x9118604541010499146061418105a88c0c48ad45b422650046645891561121,0x490cca2328c4a2530c0a2828c8222c24866518944a618145051904458830852310a8d258591461850444484181850214,0x64449118606881910569122460816a408a488c302aa2ad23040b50cd088966451a4624521,0xa43308c422108a4a308882221ca4945214946611884439a0c,0x8985a2198452610886121884429130c2429308443108852a104986611951428d08,0x8308ca25309423008912e4309a8a92b1c6a0796622524088c8a30e03418423b824041846512984a1180448572184d454958e3503cb31129200464518705a0c211dd24294230089080408114a6124860111a6174d521624638f51140d30b2920d911a147081004730c6185d354858918e3d445034c2ca4826446851c304011cc218028244883030a0c082020b5089106061418105a8268146083094c2508c02242bb09aa4ac42871e6a05988a450c088c8a3801842378240bb09aa4ac42871e6a05988a450c008c8a3821842378040310218541846512984a1180448976144c525620e40a3553cb3124411196871800c211ac1205d851314958839028d54f2cc49100465a1c60430846b00810c2c8420c2c28a0a28ab0ba89ac48a92072a51a7985a2406c8838c102008ce18a30ba89ac48a92072a51a7985a2404c8838c182008ce10a0a400186691818629125,0x29861518145051264a8a0a2c5223c39221854614a11848439242b28ab08822312a91101819219619846a619485491544428cb0cc23530ca42a48aa221400419619846045a98652152455110a1820424,0x6486451844612158451110a3243242c242b08a22214144612592156110e1020308,0x648629128445618584691163242348c522d08c2c22c0a45a1188559111e6935d56581c548a38d2d140f316503242184201004830c7071408514c28d23148b422508c2c22c911446188959111220a253088c2b08d2230889119455844a619186111220c803100850414,0x9995925a58456190854212a65a59561751328f49044d38c2c12481441c60030848704a196965585d44ca3d241134e30b0092051071810c2121c0286995956175132923d044e34c2c32481441c60810047f0ca1a6565585d44ca48f41138d30b08920510718304011fc228,0x1348852230882c3030c5223cc2e3b292ca2682279871a5aa09240c500d0a2061091608e26910a4461105860618a447585c76525944d044f30e34b54024818a05a1440c2122c830cd221488c23030c5223a00e1611298516129460112614a3008c10a4c1120a614584a5180449931280a3112c28a54192262501462258514a822428912c28b0b022808b0108d2585414662529462252614612c2a0a331294a311293083031210619a460618a447591c,0x2ec2ca14926a9c81e6966223104b238a2020061091e05945918096061296165d45524ca40e3cc34b4432091870851010047b0ca1859751549329038f30d2d10882461c314404011ec228,0x2eb2a9a4a128a071e698594c0c40e288184080249802509441618186251255564d74944493902cf30d04a1880070c2144118c124,0x1759551349140f38d30b289207185103081004975564d74944493902cf30d00a1880470c2144118c024,0x1428f022c08b242a90aca23c8616851e045811648552159447861c4b0b428f022c08b242a90aca23c20e211529,0x30bacaa4994a2279c6a061648cc8e40a2061020093e2446191644551129,0x3222488acc3090b4221c92165218446445188461144440928acc22a88d4420c9215051a4466151614101000030c889222b30c242d0886a911244592119448519444590c29222c908ca2428ca222c10a1a11644491159861210d0302228a2230c0c902a408882d484565218446445188461144440400c18312c2c88b2108842928a222b1094221482164456444911598612168443420c,0x868492119458118044690d09242328b0230088d2a611586611889462190855110e112a888cb030c0b52691904421589145856868302180c61042a08b0d0b0224908ca30088d0830a5945258a452512165759355460844d3d038b3122890421851c40c0129c12065759355460844d3d038b3122890021851c40c1129c020,0x9184921a5456116984651844459042c8c2490d2a2b08b4c2328c2222c20a24859184921a545a61844458714,0x12b0c442090c4228888f02919046161121070148a922248b422208c2c2908c822240a4616112444031c,0xcb092434a8b4c2b28c022346584921a545a6159460111a0860cb092434a8a022b28c02234d32baaa2633092072279a62c59420649038a1020096618c34caeaa898cc2481c89e698b1650811240e286080259843020c10456584921a5460856985651804468518,0x6195544d758948e4503cc34b29a144207181003084b74cca312c84a0b0c2424a9984261908489188444981195135952523ce45030d2d728604520701a0c212bc1104cc2130c842448c42222c08ca89aca9291e722818696b94300290382d061095e99864216246211110040624]
private theorem c6_ok9 : verifyRange 27 312 c6_gt 269 c6_s9 = true := by decide +kernel
private def c6_s10 : List Nat := [0x1961759551349140f38d30b289207185103081004bb6556145d64d22513903cd30b0ca20510708604012ac3246556145d64d22513903cd30b08a2051070c604012ac224,0x30b94aaca2692079c6985a241238c20ac861020097e41959159246065865459129,0x5259a461618a44a82c2c88b3309442c90c30b13083025016164459984a216486185898408028,0x14c28309242328c0c2508c2224491149219216061284611122108122294c283092430309423088912625911411188966511e1080720,0x4951619a449118184a933084c2d10892b0c2c4c20c09426610985a2112561858984080286986565155ca31148f40d3932c3188247085101004cb0ca1a61959455728c4523d034e4cb0862091c3144040132c228,0x5258644a8b5d865551628f41130d3934811881c00c2144689133c1282d761955458a3d044c34e4d200620704308511a244cf00a0b6585d551628f45038d3134851881c40c2040689131c5282d961755458a3d140e34c4d210620714308101a244c710a0832b22a48ac0ca2cac32a5a188419159446519886221848619191449862c,0x5d559351244940e3cc34b60a6481870c2144040134c848b2824a0c1222c0c302c2bac9aaa2489281c79a616c0a510308386102009862b02eb26aa89224a071e6985b021440c28e18408026188c07aeb2a9a89128a069c61653040c38a206102009467b004254186161994625125,0x2421108525144456212844290c2c88a222c342c908ca32888b0a10908442149451115884a1109410b222b222488acc3090b4221c96164211085251444562128442430832822208c228c0c103220b51081650444182064416a4a2a882a922508a2222423406d086164212845111588424808,0x645491596456651646491264ccb2908c430c8a1232289128958585a110e0c81330944324a850161688489112459118a454918844184080880624,0x3222488acc3290942224cb4c2caa89a4ba089e71a61650809240e30a180109be0882185911591124456619484a11120c4196985955134974113ce34c2ca1002481c6143042137c010,0xcaeb26aa843089a81e7185a451213430a388182009c6a5945258a452512165759355460844d3d038b3122890421851c40c0136c12065759355460844d3d038b3122890021851c40c1136c020,0x1961759551349140f38d30b289207185103081004bb6556145d64d22513903cd30b0ca205107086040139c3246556145d64d22513903cd30b08a2051070c6040139c224,0x185d655351148f40e34c2c92991c8185103081004d36162575535113d038c34b48a0c720609914404013ac32420c2c8892230308b230c892b0b12baa9a889e81c61a5a4504390306c8a202009d6418591124460618644942240c220c0ac82320cc23108c2230c0c882cc164591124461858186191251890e6165d54d44913cc40d2ca2472060c2144040128ce24,0x930c8c3410a8430289423008c4a20ca216045a0460852484a51854428204,0xa4955219846211226986565155c84914cc3d028d3892c11061c5083004f30481a61959455721245330f40a34e24b0041871420c113cc020,0x211504545a10146011266996145955c941128d38f2cc4d20c51c6204081004f70c91a65851655725044a34e3cb31348214718810304013dc224,0xc32b10aaea2292079471a616992388334282006109f6a844111868611121,0x4885291988498230cc43348a5231089022930c04234192046198866914a462112045261808468224,0x1155118646155460512a69865759550a4503cd38c4cb4832481c6085101005030ca1a6195d655429140f34e3132d2089207183144040140c228,0xcb0b94b2aa249a079c6985a249038cd0a20610200a0e04140518196411296176565542924d03ce2cd3112412071801440c213fc1286176565542924d03ce2cd3112402071811440c213fc028,0x4ca2928a4224b090c3028a0a32088d29259494a2198461114a4489a18,0x1462452a4b2b0cac08b53083025096561958116a610200a10ca922a2b0c02234c32b129a8b8c72051a7a2598aa4088390d0a00610a1e08c30cac4a6a2e31c81469e89662a90020e43428218428780303141425a5840618186511844494308ca820a0c4a2888c283220b501851686095814474724,0x24251a86611844499442b08b222b2c32b0d24304a870648a21584591159619586921825428224,0x5590560912e4c8a0b0c0ab122d4c20c096264505860558916a610200b0122a0a31228ac30088f30bb2994b283a08a479871a5aa09033448028818428b8238c2eca652ca0e82291e61c696a8040cd1208a20610a2e00e0e5805969518096051296576165544ca4913d034e30b0c9207182144040144c3286576165544ca4913d034e30b089207183144040144c2286585d651329549140f38d30b1c92061440c2040142c728,0x30caca10baa92281671e61a99448c23438a08018428ba425248621184448595970d455849141334e2cf30a2090861da105040143d4c2908b222b2c30b0c12a1a19032b2e128ab092282669c59e61441218c3b420a080287a98521164456586161825424220,0x199586148460258444a92c2908acb0a2c304ac88a1c194258521159614586095911428228,0x32c2eb14a2a9a089e71a616912390d0c288184080291824545462454686011295d85995544ca41130f34e2d20492070060c2144147c1285d85995544ca41130f34e2d20092070460c2144147c028,0x1a43128c8a2308b222888b4c2230d4a2341184d2189464514445a61a94468018,0x908b0c2948cc23088a222444845291984611144448822030c2948a423092c22244d10192548452919844a9865a5945d529039244c3532cf0481891c00c214414ac12861969651754a40e49130d4cb3c02062470430851052b00a1820,0x32c2eb14a2a9a089e71a616912390d0c28818408029791511046225991624529,0x454622546864112e65761a59550b49134f40e4cc04a2480051071830852304b195d86965542d244d3d03933002892011441c60c2148c02c65a5d859550b4913d034e4cc14a2481071810030852f14b196976165542d244f40d3933042892051c60400c214bc42c,0x524a830c223030ca224c96141851686851854468624,0x96590965a1a8462112a6996145975532912d038f34c4832471462040810053b0ca1a6585165d54ca44b40e3cd3120891c518810304014ec228,0x196165545c94d245038f34c2ca21a1071850c204014fc128d0cb110824312892b2c2c3ae9aa92089c79a616a1250c408d0a184080281815190460951d6165d54d90524501cc3943cd24b29a008184143084f744aa2b0c2c3022828238c2cbaa9b20248a039872879a496534090308286109ee89545618586045010070724,0x12b082c3508cc22288a4a22c9585251984459514,0x10611544961818615105450512612c3030a0c30a8a0a24c112055141461252586061266490732ca4a292d2a2948c2a254bb0c96a2ab2651e6a281891c09230e43400610a20a8e0942ec325a8aac99479a8a062470048c390d021842882a38050b92041590561912d6176565154cb4503cc38d48a0491c81801440c2150c12c6176565154cb4503cc38d48a0091c81811440c2150c02c,0x291155852918846111044478948d2231088f28458684921804468c909243228d422488cac3108a8c22c20c0c38c8e056594955614a46911844479a1c,0x212504964618084b9a6585d65544cb49140f38d3052892071840c2040153c52c6996175955132d24503ce34c10a2481c61430810054f10b024a82a3042c8224c158516188560450604902b0a2c310ac08a040121258a8866914a466110886291884469a2c,0x41546a59054c995d831a55651244d3d039304a20900b1441c60c2154c130,0x6195975124d541138f30d21a28b2451071810030855720a2330c82242caeb10c24a2682269e718a84512586d0e30a20200aa641446619044842206195975124d541138f30d20528b2441c60400c2152c5206195975124d541138f30d20428b2451c60400c2152c420]
private theorem c6_ok10 : verifyRange 27 312 c6_gt 303 c6_s10 = true := by decide +kernel
private def c6_s11 : List Nat := [0x1761559250b4d044e3cc3496482851071810030855b6165575132d245034f38c2836492021c6144040146c3286175952932d44503ce34c4886496871851030810053720a30c292c320894b0bacaa6594a2281e71a62440ec9230a20610200a6639430bacaa6594a2281e71a62440cc9238a20610200a6631430b2aba6594a2281a79c624406c9210e30a20200a4e1941050c2caaea265a48a069e718504c9240638c28808028d8450109616105860612d5d55985124cb41130e3cd0492880051071830849304b175566144932d044c38f34024a2011441c60c2124c02c5d85565124cb45038f30d149288107181003084ef14b176155944932d140e3cc34424a2051c60400c213bc42c,0xb2ea2a9149a089c79869643048a20e30200610abe10961910646091295945d255329039130f3452c81090401c60c2135c5285945d255329039130f3442c81490401c60c2135c4285945525d329031138f3412c80091441c60c2126c1285945525d329031138f3402c80491441c60c2126c028,0xc2eb28914aa681e71a61689033248e288184080247906506445618186191296165d45524ca40f38c34b4432091870851010045f0ca185975154932903ce30d2d10882461c3144040117c228,0x1332944ac92a2c3490c24254d32b2ac2ea2652489e81c69858649028838c102009c619434cacab0ba89949227a071a61611240a20e30608027184506185651184666194849111e490ac30aca2308ccc329092223c08e24856185651184666194849111e0070928,0x848ac82320c1222c0c302ccc2ecacaa892681e71a61689429048e308d0610200ad62b210915904641824458186059585d95955124d03ce34c2d12842091c615a0c204015ac848ac82320c1230c0b288c814442415804601984651184462416405a82c0ac82320c28b048c302ca43220c2eb28aa499479a722616c9048c38a2061020093e83204255186161964619129,0xd10aca2f08a222530ca422c5946145298652116430ab28a8a328ac22a3430a10289316485688565178451112986521160451262c90ad10aca2f08a222530ca422c00a292541867918e4606125,0x8328d2a0c8c9230b2c322541656391891458528,0x9a44691284616141862912265760a55359445030f34e2d22031891da085101005770c8195d82954d651140c3cd38b48808624768314404015dc220324a830cd230b0c52244c10242559465a1296585d55944ca45030f38d2d21492061c40c204015cc5286585d55944ca45030f38d2d21092061c50c204015cc428,0x2c89a230b0a0c32c8c322544184591344616196461912a08a0830c2c32c8c32254c141175164616151865912d65859755350b45038f35230524a2041c60c204015ec52c65859755350b45038f35230424a2051c60c204015ec42c,0x4c42310b422508a423230c24308887104591866211884a11484612184443860c,0x41189150612a6586975564ca51140f38c3522c80491871401030858304a1110cd22348a922908c2c2830c5223c04966911a454914846161418479a1c18a1961a5d55932944503ce30d48b2002461c50440c2160c028,0xb108c22330c4c3108842234198461189862111a08603308c23130ac431088d34c32b2aa0cba692281c79a6145864903842880802c38630d30cacaa832e9a48a071e69851611240e18a20200b0e10c14301986045884468d18,0x2c8c2c2a30cb230c89732c2c5aeaa6a2281c79a62429251023438c1840802c58a58164616151865918644b596162d755351140e3cd31210928815a1c60c2040162ca308b230b0cb230c89688584245641190609116061816a2122b208c83048c302d43340581590464185160918605a8968420ad48b4146185865918644b572c6585d65544d24503ce34c2ca2481c61440c204015fd92c,0x1759551348b29140f38d3186492071851030810058f20a2480cc83120b5105124066418905a866820a2480c30b320c482d44b42415890584d60084b212c3225abaaa2c92651682269e7181b041210e30a20200ade1962eaa8b249945a089a79c604c1048638c2880802b78458aaca2e92651682261e69c0b041200e30610a20ace0962ab28ba49945a089879a700c1048238c1842882b3805814965258644a5751649354528e41134f30b6042090c21c604013bca3088430cacc8b1228a8a50ba8b249aa21472089a7985b029048610e302009de5184421865664589144442855651749329044c3cd38b0482401c60c2144126c128,0xccab12ca4b4c88ca3028c32282891286590946158985221964498720,0x1230d0a2228c8225308ca22c86150459486511461604569845110a085096195d65135502d13ce30d48a1412071840c009a165c1142586575944d540b44f38c3522850081c6103042685970050832c52a50ac9230328b224a28850512844a61848465112428a510a0a250894c30908ca224288244528846514144a11298612112028b290ac2310a94c30888f0e20188259506544618a4464624,0x1091860564119064418244581624c8a122c88312289230c0b332c042461815904641910609116058575924d421524f34c38b2904580c46451870810059b0d812888222120ac02300b203308c223120a202d46516045160618159046418245847605d64935085493cd30e2ca4116021191461c3040166c260024a8b0cb22488c0c242b2e9a4a92a1069e61c5168a008ac0838c006108960902cba692a4a841a7987145a28002b020e30218422580401186591858619125,0x94b34a942b0c8c94aa489526954a541618a4478728,0x8c2508d2c3230aca32888a22245944a11a586461944448010,0x69961759551349140f38d30b289207185103081004831243148a44a90a8f1a519186155121071a08,0x19218a44a1115861611a4458c908d23148b4230b08b02916846215644479a4d755960715228e34b4503cc5940c908610804016ac31c1c50214530a348c522d0894230b08b24451186225644449a55351960415240a3973512cf3160c9087206040169c3100850414,0x9995925a58456190854212a6995956175132923d044e34c2c32481441c60810047f0ca196965585d44ca3d241134e30b0492051071800c216bc1286995956175132923d044e34c2c22481441c60c10047f08a196965585d44ca3d241134e30b0092051071810c216bc028,0x12c08302c808b23048c302c4baac2c9a44a881e71869689418cc90384d0a20200b661b025810605901164609186058575585934895103ce30d2d12821992070da14404016cc048cb020c0b203048c302c213010919905601180640182442416a5975524c95183cd40e2ca44c6851991c8101003085a315a0ca2c08b3208482b008c03048b510d0b2eaa4992a3079a81c594898d0833239028200610b4623400919606091860585660004a12882c3030c4a24ab2aba4a149927a07166988823b031000a206108be0922caae92852649e81c59a62200ec0c40228818422f804805946418096061295d55164d244a40f30e34b0c9207086144040167c3285d55164d244a40f30e34b0892070c6144040167c228,0x8d2c48b4c891230c8f122c48970491a445125e8862219244a842c,0xa50a143490ca23290f2224888f32baca96c26a247a071a622382494400d0c2881842dd8238caeb2a5b09a891e81c69888e0125100b430a20610b7600e04254a4549196561952d,0x213104c52614485631688409242c262098a4c2890ac62d10810a008616131688512158c408900,0xa5941258e45251266996165175494904533cd38c2ca0c7148184081005c30c91a6585945d52524114cf34e30b2821c5206103040170c224,0xa4b348aca3228ca4a549a4529191448819905a9348c8a2c40cc82d41340c50cb0bac5aaa2652281e71a62429240ed0c20610200b8e29432c2eb16aa89948a079c6989084903b430a1840802e38850129591586464a596554912d,0x2061418561118478118a464111044690a2ac22308c0c314888223420c14619e46391918484b08f223088cb02c209483020b5258541878118a4464620]
private theorem c6_ok11 : verifyRange 27 312 c6_gt 343 c6_s11 = true := by decide +kernel
private def c6_s12 : List Nat := [0x69c647124c46615886121021263242ac430908126159214e211946215161400400410a8a2b4e32389262330ac43090810c00a4965259285a11256585955d44c931140f38d2ca483207106142040173c3246585955d44c931140f38d2ca482207106143040173c224,0x20cad0ac923032c52a2c895259506544a19a4488828,0x2122b208c83a20c1222c0c302ccc2eb26a2a49481e71a622916c8ad0c39020610200bae2b22145a1145815904641824618166219185d64d45492903ce34c4522d911a1872050c2040175c464026a830cb22488c2c24ac2cba8994a9281e7186a489618cc903842880802e98648c2cba8994a9281e7186a489610cc903862880802e984485186161964619129,0x90294cb0b09325859914261448509519161210604912c2cc8a130a24284a8c8b09081004886552614144411861448424524b03092230b0a0c23a69846216244491a486121584428a489222230c3223448151912444521884498f181020d308c42c488923490c242b0884984524461911a112a208c32a2420c2485698462112451118485611090c2051c,0x482a92892230b09112618554a511210810308c230b0a0c22aa585a21288449158465110445a618484294b08922b08c2421480424154944911858484414,0x12308d23048c2c2a308d20518585061194448418,0x2415414491185849882a8b0b0b0c0c2d288c230aa8b0a4845850614144411855468624,0x490a22b1209130caea8eb244288a069e71662650248ad0c2001842f58240c32baa3ac910a2281a79c5989940122b430808610bd601014912446191260a43308c32a2c1955485458462124858458484383140caaa42a2c23109242c22c2421410a0a48cb0b8eb108aaa127a069c61692650c18ad0810200bce19232c2e3ac422aa849e81a7185a49943042b42060802f38448310066189461511d6585d65544931d140f34c38b2880c9185102040177c31c0842b08c32a241956445a58592104850858484383100a2312ac30a3430806559116961648412142161210a0840a2292230c892a6511945111520624189461816105a88b2cca2328a222a40c302c20b530d0148661186545595580d45c74d134939640f14c2d210a21a086040169d32a8caaa42a2c2310b08b090868628caac04a2e3a689a49cb2078a616908510d0630200b4e995465552151611885845848424214149196165545c94d11ce40f34c2d210a203185081005e30c9196165545c94d11ce40f34c2d210a2021850c1005e3089041c6585d65544931d140f34c38b288089185103040177c21c,0x92cd22348ac230b0a0c24c69849214116251160c42948a9230888223090ac221c5846085848438208c42b2c2cc223c3860818961445148856111a2cc2a30ac23288c30a2420c341830a0a486984a61248599126466514586491894458824,0x25252446161266156572d45894cf44e40c3522012851da100183085f3049185595cb5162533d139030d48800a1476840460c217cc02428c2210a2230cac30a3431205a5191509189161912d6585d55162d348f44e40d3092052871840c204017bc52c,0x241546459119584a88b88262910a24302a83025045c41314885121815408028,0x1215458591124461911a412a322b243088872445648651112150b450c323448a40a3c0880a85a286191a2452051e004040c0c61a6195d559349018e3c534b30a5111c920408304016ac518,0x1961994465184951511a65a6175954d44864503ce34c2ca247201144003085ff046196985d655351219140f38d30b2891c80051010c217fc018,0xc908ca22b0c2c312884a24448855811605941988622144849416a22422c0b283310c4424a0b530cae9acab4a109207a271a61639430a4880801843018ad03340581650662188851216a6195d359569421240f44e34c2c72861091410030860319a04680a4312aac223cc2ecac990aa83a481c89e61a58253448c00a20610bf608e30bb2b2642aa0e920722798696014d123022881842fd8038104618590449830aad0b530a24330aa08b0908302481855685a985121985504584840802420c2210c42b0a2a822343121238c340e406484651158616189442512165759561351244d40f38c2032ca2421c614404017dc32065759561351244d40f38c2022ca2431c614404017dc220,0x1961759551349140f38d30b28920718510308100607484ac90c2c3220950585941610505860958484585280b0b282c20a0b0c12b0908908501586055894484c20,0x64950619a462918184992c2830ac22ccc3490c4c20c092258506158459986921898408024,0x242524461612a6196965155ca30f49044d3932c11882470030851045b04a1865a59455728c3d241134e4cb0062091c10c2144116c0286996165155ca3123d140e3532c51882471030810060f14a1a65859455728c48f45038d4cb1062091c50c2040183c428,0x25094416181862512e6985d955458b45240d3ce4cc0c8289087185101006130cb1a6176555162d149034f39330220a2431c6144040184c22c,0x292ca4b0b09712b2eab09285a089879a72609050038c184288d3230b82584acbaac24a1682261e69c98041408e30610a234c8c2e0161461108619596161851614b0a3088430cacb0b0c2890858418452199c62712984290a2a0c2290cce313894c2145042485418452199c62712984286085cb0328c2c2830cca312892b0b2aba84a49a281a79c616194c9010e30a20200c161920651858506199462512561655750949345034f38c2c22992031c6144040182c8308ca30b0cca3128928448c2cbaa9285a682279a7184b241438c1842880802bf852559065258584b585d55944932d140e3cd30524a2041c60c2040176c52c6175565124cb45038f34c109288147183081005db10b1824,0x175565122934113cd38c2c86091c60c2144040186c848b202480c122320c482cc09059012406621888512189064016a2590848b202480c122320c482caaaeb24a2653081e89a61cc8e5903121840802882e58ec8aaeb24a2653081e89a61cc8c5903921840802882e58cc88415982d0cb430d0c3225a8b20425524619199062416155808289203320c482cc111644585864618644b93488c230a2c523308932a584b210512406641890594d55759251329830e40f4591cb206243081005105bf1d90d55759251329830e40f45918b207243081005105bf199120ac482c26b0052594961912955651749329044c3cd38b0482401c60c214416dc12855651749329044c3cd38b0082411c60c214416dc028,0x6885451598585198478111e430ad10b0a2a28cc22b30f0223c28e2665924549149d749125,0xa4b4b0ca23030c2224c92541855686951854468624,0x25969118844a9a65851755329644f2ce40c3521891c52040c204013ec6286996145975532912d038f34c483247146204081006270ca1a6585165d54ca44b40e3cd3120891c5188103040189c228,0x20ab2c88b230489730bb2a2ab1499689e81871a9024b430e4002881843158258c2eca8aac5265a27a061c6a4012d0c39008a20610c5601632bb0a2ab149968a079a7189064b430e40428808029f8658caec28aac5265a281e69c624112d0c39018a20200a7e1162a6585460510144a5961759350a4954113ce34c1cb2091851030810050b1ca196172d65154ca4503ce34c4852472066840c2040153c82acb22048cc43110968a50cb0b96b28aa652281e71a62421239033428610200a9e415659102466218884b4428,0x1961759551349140f38d30b2892071851030810054b6585d65132d54503ce34c4872892061440c204014cc72c,0x484b4a880a3430c8c30289501455586095844478728,0x165a5460258144a996172d651354a4503ce34c48724819a1440c2040141c72865760b5945532913d034e3120c91c819a085101006370ca195d82d65154ca44f40d38c48224720668314404018dc22852a2b40cc8212082a3140c482d4c94005590560912d6585d65132d54503ce34c4872892061440c2040149c72c]
private theorem c6_ok12 : verifyRange 27 312 c6_gt 372 c6_s12 = true := by decide +kernel
private def c6_s13 : List Nat := [0xc2eb2aa265a48a079c698534c9240e30a20610200aaec2eb2a5265a88a079c698910c92d0e30a20610200a6e1a8462165066a18a861414105a952020a082892c320894b0b2aba899692281a79c6141b249010e30a20200c7619430b2aba899692281a79c61413249018e30a20200c7611430bacaa899692281e71a6143b249030a20610200c663942eaacc2899692281871e6940b249000a20e30610c5e09430bacaa899692281e71a61433249038a20610200c663142eaacc2899692281871e69403249008a20e30610c5e014042585841618184b576155944932d140e3cc34524a2041c60400c213bc52c,0x61759551349140f38d30b2892071851030810063f5d85565124cb45038f30d109288147181003084ef10b175566144932d044c38f34124a2001441c60c2124c12c5d55985124cb41130e3cd0092880451071830849300b08308c22530cd231489110611844a619a462912208808308c230a294c3348c52244510069119450619a462918944951b08a43138d062349604a4186161816664611b08a43138d06232a9cbacc289126209a259a78233251000a20610e3118230a9cbacc289126209a259a78033251008a20610e3118030712069119450619a4629189449552c,0x1a214444461808461194447924288c3010ca223c10e10911a052819204481910619182448416a21223408903220ab0b0c8c122d423410389684111868621125,0x4b220c892230c88283020b52591064491141061918105a80684b22820c323020b532d0091405181964112d5985d95542d345030f38d48a0492001440c21c6191c12c5985d95542d345030f38d48a0092011440c21c6191c02c,0x1916504941a64619156061816a408a0c8b2824a0c3230c0b512d08194191650494186461816a5da08c0d24b2c0c303320971ed0419406195866518944a596155941535d245038f34c28b1096881870c204012dc0ca928b030c32b0c282c22a29432c2ab28226ba48a071e698516292d1030e18408025b819525160618656185058444428,0x112a4c2a309242088c4cb088932a21624489148462618484611544448624,0x55190461152a61a5995ca4954113ce30b3544c82431821c1005106530ca1869665729255044f38c2cd5132090860c7040144194c228,0x284a090c443288c2225422142518256061a48488828,0x458524188966458914b8c8ac30a482c0c32c2c10aab08b0a5864561852416061961608555844842c,0x22c3288b2434a8c2223492151619445921a5461111a14612b0a8c3428c2432289515858616611a6562110a08a0718,0x5659495641a4961212e6585da5955132d245034f38c04a2481c60051030866304b196176965544cb49140d3ce3002892071811440c2198c02c,0x15864681506460913269859755950c4913903cd4c32ca2422061c5101006670cc1a6165d565431244e40f35308b2890c8187144040199c230,0x2c34b0c042c88931911a58602126109195d654c61351148e40f3490cb2826881c614404019ac3246575953184d44523903cd2422ca0da2071851010066b08900b0c10b4b0c042c889330cac62e992aa282479a72841629423438c08018432f8a48c32b18ba64aa8a091e69ca1058850ad0e30200610cbe212104801460859044a9661755930a51244d40f3932412da0081440c21c6196c1285985d564c2944913503ce4c900b6812051030871865b00a010a804310ac042488912cc2ec98a94a1092281a79c992096d0028818438c32b8240b30bb262a5284248a069e7264805b408a20610e30cae01010505121025a6461918244091316585955d44cc4913d038d14b2891081c60c2040193c5306585955d44cc4913d038d10b2891481c60c2040193c430,0x1961759551349140f38d30b2892071851030810066f6585d655431349140f38d28b2481c61440c2040192ca30,0x28c2348c5230b0c8c24416150618a46911a11468620,0x2925949646168461612665a5d661550945240d3ce30b4ca0481c4185003086770491969759855425149034f38c2d32802071061410c219dc024,0x125488669119461212a61a6565d550a4934503cd38c2c32481870810051067b0ca186995975542924d140f34e30b0892061c304014419ec228,0x208c48a5c965452186561450e0cb12ca8a430cac28a141162cc2eca852a5a27a061c6a498243448028818438c33f8258b30bb2a14a9689e81871a926010d1208a20610e30cfe016042551861619446111292c223088b03128a2232c0c303240b50585511444582561858584747282c223088b03128a2232c0c303240b5058551144458256185858464628,0x24251a461618184a82c2c30a4b0d24304ac2c21c19405858614961a486095858428228,0x2506861a108461112e61769959454b49140d30f3930c9288081007185106870cb185da6565152d245034c3ce4c224a2030401c61441a1c22c,0xa5846519044a61848561112490b4b08ca320894c3090ac22241082185a58465158464112986121124a43088c22a8228c423088222141080c2091951618a44651059616125,0x3232c0ac82320c8834c8c3228c0b52045064658119051458645a886840ca0c8cb02320a2cb0c8b530d011865919186191296566155d44d228f40e30d2d10c92071060850401a3c3286566155d44d228f40e30d2d10892071060c50401a3c228,0x830cd22348c522508c2c24c1616291865468624,0x4a4a328c2c254d32bacc2aa2652281a79c62458649038830a10200d2e19434caeb30aa89948a069e71891611240e20c28608034b845096161855146811865498928,0x34ac82b2e8b322d12c9a24c99d65218245091848488624,0x819465185862912a14c2328ac23208bc430908b258529846515846411788612116185196985955135cf49140e30b34a1432481c61010021a7c31465a6165544d73d245038c2cd2850892071840400c69f0851928,0x1465464456191861912e6996165d35542d140f38d31214920a187103081006a314b1a6585974d550b4503ce34c4842482861c50c20401a8c42c6986565d35542d140f38d3120c920a1870851010069b0cb1a6195974d550b4503ce34c4822482861c31440401a6c22c,0x30caeb28aa65a489e81c61a53448e40c2880801843539165190692584964612d6576165544d22d140f38d3032892071821440401a4c32c6576165544d22d140f38d3022892071831440401a4c22c,0x932a842210cccb112844b23091199522542218216221984468620,0x991495190462252e6195d655a2d445240d3ce313281240207183085106af04b1865759568b51149034f38c4ca0090481c60c21441abc02c,0x409412199461218944a90ca8d0a4a2c0c304ad10b2b0870650865468525160618256885958428228,0x415659116468918244c9a6165d565431244e40f3530cb2890881871440401adc33069859755950c4913903cd4c22ca2432061c5101006b708c1a65859754c5124503ce35324b2881871440c20401acc930,0x22c2230b2430a8d2230888d246111868514446121914498718,0x56558469258496121266986575954d42524503ce34c2c32881c6085101006bf0c91a6195d655350949140f38d30b08a2071831440401afc224,0x830d24329092224c418692194849842420c3490ca424889332c2c62e992aa282479c6a841629423438c1840803618a48cb0b18ba64aa8a091e71aa1058850ad0e30610200d862121048c2eb2a6329a88a481a79c48259403440e30a20610d76092091185165212628c2488ca2b08ac30a4451544551855121861608585847872028aa22a8c2a890c30b042c2c2343101048c2eb18ab24a68a481a79ca14096010d0e30a20610d660921448c2eb2a6329a88a481a79c4805940b440e30a20610d760120525a4961914646091316585955d44cc4913d038d14b2891081c60c20401aac5306585955d44cc4913d038d10b2891481c60c20401aac430,0x519446195865918644b88ca8c8b230c32b0c282c22c29611951916461865618505844842c]
private theorem c6_ok13 : verifyRange 27 312 c6_gt 399 c6_s13 = true := by decide +kernel
private def c6_s14 : List Nat := [0x45969258496461326985d95944d531149038f34324b288087185101006cb0cc1a61765651354c45240e3cd0892ca2031c61440401b2c2306995d85944d53124503ce34524b288107183081006a714c1a65761651354c49140f38d1092ca2051c60c20401a9c430252292882c3348cca31289316914a466518944986244522a08d243348c822448a45411a4866919044884203891a30,0x1061148692194848996175162154d24503ce3473096862ca1440c20401b3c72020c2290d24329090b2c2ea2c42a9a48a079c68c612d0e5942881840803679061a48652121188196165175534913d038d20530910b287183081006c7148196165175534913d038d20430914b287183081006c7108185d65195534913503ce20130900b287185103086730480208c30b208991061148661588561450e0cc08308a4330ac42b0a2850460a30baccaa4189226a079c982d1200e30a20611650d1609828c2eb32a9062489a81e72603448238c2881845943458060148614594848596165175484d244f40e34c14910b28718308100683148196165175484d244f40e34c10914b28718308100683108185d65195484d244d40f38c04900b2871851030864b0480c20,0x249a8aac02e61a71e8220b2c0610a20e31241650da69a8a8092cb986a271e804502196cb028838c49033994104184521948614121064410e0a43290c282420c8821c2061061921652185064410e043120ac28a43084a0104584121848405255459301731034f3912416080c21c61442ca190c90022c2090c2420292aa2c980b9881a79c8900b048610e30a21650c864584121848404800,0x1759551349140f38d30b289207185103081006d74d44965d538c3513d01401010c22ca1c6248187c5004d44965d538c3513d01001410c22ca1c6248187c4004944d55d634c3903d10c00811442481c62ca164c300,0x1759551349140f38d30b289207185103081006db5935545d244c3ce40d2c02811c61442480c2158cb004944d55d634c3903d10800c11442481c62ca164c2005935545d244c3ce40d2802c11c61442480c2158ca00,0x81030a21e51c698592184bac9a4aa888e08036f869145449811205883489302240b12cc045444852604481620d808a8890a4c08902c41301661a48492129065410534810f14604028e25030b5586544d20c25d644710dd5042cc34909242520ca820a69021e28c02051c498582a30aa690612eb2238876a021a31e20a40081c5125980a2c0e9a4bac184aa821da20868c7882900207144966023b08a692eb0612aa087638221a5115404d004ac248888a030a79021c5946984a2b0e1849a4aa8080205a22095849111140614f20438b28d3091d64430934955010040b4ac2488888e201186151194081463ce28d2cc2431025134911c10042f0c60230c2a23281028c79c51a598484206a269223820085e11861511908610d08a907a029c61459a48230890018488e209822886845483d014e30a2cd2401844810c2447104d0d08a80289a948503c834c38a24b1061470c204006ec420,0x38c69c6125944061000a029e20dc6190014451c830b24a18234e4033c44d26585d655408bd2c0aa8252892a28a28038242259811269470c8301aeb1e22aa26903d682225815504a51254514504800744b30228e24d18f6045544035d64d207ac2a2aa8252892a28a7a20a00e09089660449a51c306c20bac788aa89a40f589459604a512545143441412001d12cc08a3893461183d55100d7593481eb2a822a294a24a8a288881685521254414720014108b30d3892864d15925544033c4052d3040b42a9092a20a39000a08459869c4943248ac9aaa2019e20296548495105481051c020234b24e30a1814110d550f113481f3401051c020234b24e30a1810d141550f113481f30c102b0808e40a01a11671260c526882a2480678805fa600158404720500d08b3893062924415134033c402fc029000a40e00469671261431e0a2a088069a405f8561051404f001481c008d2ce24c2861014543d00d3480bf0ac20a2808800aa45a5118845211534a23108a422a258455109242a2d29084301a9474818734c38b24a0020443c540306ec2d2ca4a4288946401c,0x18a20200440c39a61c51648dce8544843a19]
private theorem c6_ok14 : verifyRange 27 312 c6_gt 435 c6_s14 = true := by decide +kernel

private theorem c6_all {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 312) (hN : Fintype.card V ≤ 27) :
    ∀ eid < 443, ∀ gb, c6_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False := by
  have h0 : ∀ eid < 0, ∀ gb, c6_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False :=
    fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := verifyRange_sound ctx hN 0 c6_s0 h0 c6_ok0
  have h2 := verifyRange_sound ctx hN 30 c6_s1 h1 c6_ok1
  have h3 := verifyRange_sound ctx hN 65 c6_s2 h2 c6_ok2
  have h4 := verifyRange_sound ctx hN 91 c6_s3 h3 c6_ok3
  have h5 := verifyRange_sound ctx hN 121 c6_s4 h4 c6_ok4
  have h6 := verifyRange_sound ctx hN 158 c6_s5 h5 c6_ok5
  have h7 := verifyRange_sound ctx hN 184 c6_s6 h6 c6_ok6
  have h8 := verifyRange_sound ctx hN 203 c6_s7 h7 c6_ok7
  have h9 := verifyRange_sound ctx hN 235 c6_s8 h8 c6_ok8
  have h10 := verifyRange_sound ctx hN 269 c6_s9 h9 c6_ok9
  have h11 := verifyRange_sound ctx hN 303 c6_s10 h10 c6_ok10
  have h12 := verifyRange_sound ctx hN 343 c6_s11 h11 c6_ok11
  have h13 := verifyRange_sound ctx hN 372 c6_s12 h12 c6_ok12
  have h14 := verifyRange_sound ctx hN 399 c6_s13 h13 c6_ok13
  have h15 := verifyRange_sound ctx hN 435 c6_s14 h14 c6_ok14
  exact h15

private theorem c6_hr0 : ∃ gb, c6_gt.get 442 = some gb ∧ decodeGoal gb = sunGoal 6 := by
  refine ⟨(c6_gt.get 442).getD 0, ?_, ?_⟩ <;> decide

private def c7_gt : RT := open RT in
(n (n (n (l 0x1a65955655c51751d4d84d44de4974964a245845646141b41541f3da3d73e039b39839f35d36031c3212de2d929a25b21c1dd19e15f1200e10a20620000a23) (l 0x165174da49349b45445245c41541341d3d53d43d93983953983563593173162d729825921a1da19b15b11c0dc09d05d000081e) (l 0x1835a31a1da1985da5965575194db49349c45545245d41441341e3d53d43d93983963573182d929a25a21b1db19c15c11d0dd09e05e001081f) e) (n (l 0x185d951a4d44de49549449d45645345f41641541b3d73d53dc39839639b35935c31a3172d829925a21c1db19d15d11e0de09f05f00008e0) (l 0x213e12da2da65b59c55755d51651551e4d84d64df4984974a045945746141a41841b3dc38f39935a31b2dc29d25d21e1de19f15f1200e00a1061000c922) e e) (n (l 0x1c55755b51851551f4d64e04974964a145845645a41941341d3da3d73de39939839d35b35e31c3192da29b25c21d1de19f15f1200e00a106100009a2) (l 0x155164d749845245941341141a3d43d23db39439339535630d3152d62972572181d819915911a0da09b05b000075c) e e) (n (l 0x1a65b61c51751f4d54d44e04964954a145745645d41841541b3d93d63de39a39739c35835e31d3192da29b25c21d1de19f15f1200e00a106100009a2) (l 0x1959a55655d51751651e4d84d54df4984974a045b45746141c41841b3d93dc39a39935a31b2dc29d25d21e1de19f15f1200e00a10610000922) e e)) (n (n (l 0x1a65b61c51651d4d74d44e04964954a145745545941841541e3da3d63df39b39739e35d35f31c3182d929a25b21c1dd19e15f1200e00a106100009a2) (l 0x175555164d849945245a41341141b3d43d23dc39439339535630d3182d72d62972582191d919a15a11b0db09c05c00007dd) (l 0xe2ce28e2165575184d949349a45445245b41541341c3d53d43d638e3563172d72982582191d919a15a11b0db09c05c000c75d) e) (n (l 0x1b65a55655c51b4d74d64df4944a045645245e4174144213d83d53e239839739d35c35835d31a31931e2d92df29a2a126025b21c1dd19e15f1200e10a20620000aa3) (l 0x212da65b59d55655e51751551f4d84d64e049849749c45945746141a41841b3dc38f39935a31b2dc29d25d21e1de19f15f1200e00a10610004922) e e) (n (l 0x1c59959e55755f5185165204d84d74e149949749b45a45545d41a4184223db3d93dd39c39a35b31c2dd29e25e21f1df1a01601210e10a206200009a3) (l 0x1959c55655a51751551e4d84d64df4984974a145d45746041b4184193da38f39b35935d31c31a2db29c25d21e1de19f15f1200e00a10610000962) e e) (n (l 0x1961b5da5da51c4d64de49449349f45545445d41641541b3d83d53e039939639c3573583192da29b25c21d1dd19e15e11f0df0a00600000921) (l 0x1f31b3185d755951a4d44dc49549349d45645445e41641541f3db3d63da39839b3593573182d929a25b21c1dc19d15d11e0de09f05f00088a0) e e)) (n (n (l 0x1a65a55655d51751c4d84d44de4974964a14584564624194174203db3d53df39b39839c35935f31d3202de2da29b25c21d1de19f1601210e10a20620000a23) (l 0x1961a55b51551c4d74d44dd49649549e45745645f4184164203d93d73da39839935a31b2db29c25c21d1dd19e15e11f0df0a006000008e1) (l 0xd18c14614b10510a0c40c9083088042047006001000038e) e) (n (l 0x1b65a65a55655c51e4d44e049649349f45845545d4174164223d73d43e139839739c35b35835d31931e2da2e029f29b25c21d1de19f1601210e10a20620000a63) (l 0x1a25a21961a5d759855b51c4d44dd49549349e45645445f4164154173d838f39935931a2da29b25b21c1dc19d15d11e0de09f05f0008860) e e) (n (l 0x185d951a4d44dc49549449d45645345e41641541f3d73d53db39839639935735b31a3182d929a25b21c1dc19d15d11e0de09f05f00008e0) (l 0x1a65c55655b5185155204d74d64e149849749d45945646241a41741f3de3d83db39939e35c35f31d31a2db29c25d21e1df1a01601210e10a206200009e3) e e) (n (l 0x213a11dc1dc69b61961955d51551e4d64d54e049749449f45745645b41a4164213dc3d73dd39e34e3583192da29b25c21d1de19f15f1200e00a1061000c962) (l 0x2232131a5dc59759d55955655e51851751f4d94d84e049b4984a246145945b41a41a3db39c35c31d2dd29e25e21f1df1a01601210e10a20620008923) e e)) (n (n (l 0x2065959b55755c51651d4d74d64e24984944a145845745f41a41541e3da3d83db39939e35c35f31d31a2db29c25d21e1df1a01601210e10a206200009e3) (l 0x1a5d755951b4d44dc49549349d45645445e41641541f3d83d63d839739935835931a2da29b25b21c1dc19d15d11e0de09f05f00008a0) e e) (n (l 0x1b65a65c55b51651e4d54e049649349f45845445d4174164223d73d53e139839739c35a35835d31931e2da2e029f29b25c21d1de19f1601210e10a20620000a63) (l 0x182582185965575194da49349b45445245c41541341d3d53d43d639734e3573182d829925921a1da19b15b11c0dc09d05d00087de) e e) (n (l 0x1b69a55655c51851d4d84d64e14974944a245745645f41941541e3d93d73e039b39839c35935f31d3202de2da29b25c21d1de19f1601210e10a20620000a23) (l 0x1a65959c55655f5175155204d84d64e149849749e45d45746241b41841b3d93dd39a39e35c35a31b2dc29d25e21f1df1a01601210e10a206200009a3) e e) (n (l 0x1b1db19b5d755951c4d44dd49549349e45645445f41641541a3d83d63d839739a3593583192da29b25b21c1dc19d15d11e0de09f05f00088a0) (l 0x2039a39b21b61859955c51551d4d64d44de49749549f45745646041a41741a3d93d839935a31b2db29c25c21d1dd19e15e11f0df0a0060000c8a1) e e)))

private def c7_s0 : List Nat := [0x661a184451184551caa3228ca2330c51c2344654198686111446115472a8c8a3288cc384688ca8028,0x330d0c2308a239186691984651198748e1197425bef40eb8db4caeb2a8289a48b079c69819449038c10a24408000186581986861184511c8c3348cc23288cc3a4708cb612df7a075c6da6575954144d24583ce34c08a2481c60c5122040000c330d0c2308a239186691984651198748cb422c,0x28619544451184461aa3944661a4314708d119528619544451184461aa3944661a4384688ca8228,0x594445119712e11149728c51c233a8217de75c89a6ce6165d55124d16503c134c28b0092071830851000b04e2085f79d72269b39859755449345940f00d30a2c12481c60c2144002c038,0xcc3108b23447430c8c20c8a423088cc384654f3e414dbacb8bb4aac99ca22920c1e61a29639220d1430020061001e2940661884591a23a1864610645211844661c232979f20a6dd65c5da5564ce51149060f30d10b1c91468a18010030800f0cc3108c22288e8619184191484485cc32910a0b3088c2928a43947290a243328cc318710c85f75b21e65731c6154d651245039a3c334a1e12c90a0185101000072cc2230903948665a4b98710cc43202cc2230a4a290e51ca42890cca330c61c43217dd6c87995cc71855359449140e68f08d28780b243846144040001cb3088c2928a30b290a242c2e61c43212cc2230883948665a4b98710cc4220,0x129199712d21c23948465c432a40c31488ca312d458c39470b0c4a232cb8528,0xa185658cb49628e461954661a233285f81e89b71d68c6175955104d23d138d6412ca1c82401841430801704c217e07a26dc75a3185d655441348f44e35900b2872090461050c2005c030,0x8545451584461a434468b0a2a3288c222a8e1193215111456118445618c348688e51154708c98024,0x1108a22290d91a23948612168710e11972161588665a4b187132ca42b0e219b3f03ce170b4dba6aeb30828c9caa29a478239849404440c18428800f8268fc0f385c2d36e9abacc20a3272a8a691e00e61250311030610a2003e01a0e588845111486c8d11ca43090b4388708cb4420c88332d258c3899652158710cd9f81e70b85a75b35759851064e5514d23c124c1ca0222060c2144006c1347e079c2e169d6cd5d661441939545348f0093072818881830851001b00d1108a222a2d21a23948612121710cb492c44220888c3486c8d11ca43090ac388708ca91088222a2c61a43447290c24242e21951050884411118690d91a239486121886546142211444521b23447290c24310cb4d2c,0x2161444521a239486121884561c4384664444545a43447290c24310890b88664598111121690d11ca43090c42310cc8e30,0x29c79d7db68d6145954cf45049739930b8092010051030871a28402708c3308a22290d11ca43090cc318710e1194bce3ed94d3a6b0b28aa689e920bb270a6170084c240200e306100462940461984511148688e5218486618c388708ca5e71f6ca69d35859455344f4905d938430b8052612010071830802308c3308a22290d11ca43090cc388708ca44284cb19688e861918625cc335,0x4a42d0d91a23848625c43364ac208892b916b0d11c2c3108d0b2624d0342a4224ac45cc39116221a1690c48434,0x4ca31088a2230e11d0c3230cc348728d119340fbc4bb0b8d32c2eaac7a88a693681c68261651000f10c28818401782489946211144461c23a18646198690e51a232581f78976171a6585d558f5114d26d038d00c2ca2011e21851030802f4ca31088a2230e11d0c3230cc348728c94024,0x484451158708e561858665118690e51a23262422288ac38472b0c2c33288c348728c986244b42228b434868d0b243288a22328e1194bafbd014e36cb0bacaa89a48a0d1e71a09859244200a20610e3006609425a11145a1a434685921944511194708ca5d7de80a71b6585d65544d245068f38d00c2c92210451030871803328a2888a43447288b0b94708ca4028,0x518446118688ea619486121448661c434863c861621121708d11d0c3230cc3a465450e1465864525c24a892cb228c8d12332e25b2339,0x51844615986921248612198630e21a431a28c330c81acc349092430908c388690c788c2a8c330c81acc34909243090c434863c18e11855186619035986921248612188690c7821c8460a3088c2b30d242490c24330c61c43486325186858c3487490c24330e218d05915204919038456891924618145642e1a118444242e21a4386165118445a1c23313061b75f79c39a6193555944d14903d718384b30a8070810051092003b0c61b75f79c39a6193555944d14903d718284b30a8070c10051092003b0861230a4b859652159730c61c43356de71f75a64e60d5565124d140f5c53202ca1010071830892003714d1b79c7dd6993983555944934503d710c80b2850401c60c224800dc43448a2d2e25d22328c51c23396df79d6997183965535124505cf1cd3062ca1440c204024800ac7386df79d6997183965535124505cf18d3072ca1440c204024800ac638,0x38eb4d94c2ccaeaa6a2291e81c61a4164bef0a20e3020061007e9185651494521ca3948512198630e2194b8eb4530dac6329aaa227a481cb9a290f9623c48e30200610026918565903948525cc3886622942461594525148728e5214486618c388652e3ad14c36b18ca6aa889e92072e68843c58af9238c080184009a461494651ca42890b0b98710ca5230acb107290a4b98710cc4428,0xe36d32b9ac2ca2692281e72a616510e9238c288184080021841559720ac3232ae15b2335,0x8c2888a43447290c243308cc318710e119940f3adbe638c9cbaab26828922c3479309a44418459438c2880800139260118511148688e521848661198630e21c233181e75b7cc7193975564d051245868f22134988308b2871851010002708c2888a43447290c243308cc388708cc48300cb447430c8c332e25cc339,0xd3ef3ae36c9cc2ab289a48a07ae6c061240e30a2061020165009689628e645a44651c2339,0x1461118591118688e521848512198710d21971461448585a23948612198710d21970658518512161688e521848661c434865c1161465119525c24a892cb230c8a32332e25b233d,0x14619486121448591198630e21a434465c51865218485121644661c4348688cb862c28ca892b32232e125a24649199712d25b233d,0x123088c2090d242490c24330c61c434864461642d518a3861615195061419070501024611184121a4849218486618c388690c85a7de75c65b3ce5955134914185c836084930718510308100b280573481a7de75c65b3ce5955134914185c832084934718510308100b280573081a65f79c75b3ce5955124d14185c816084910718308100d30b280531481a65f79c75b3ce5955124d14185c812084914718308100d30b28053108020a8ab90561519570ad519eb2d3ef3ae3671eaaca2692282ec1301038c2881840805946980259278cb4fbceb8d9c7aab289a48a0bb044048e30a20610201651a6009641e051515728ac2a32ae15aa33965f75e6da70e5d559351149060f1c62ca2480c214404034c013c73865f75e6da70e5d559351149060f1872ca2480c214404034c013c638,0xeb6e32d18c2cba8aa49a089e69c594fbc38c49018428808002d8521544521a2391869219486618c388662eb6e32c18d1ab28aa49a089eb9c3be33c59449018428808001f9885217292c2a332e25aa3351cc0290aa2290d11c8c3490ca4330c61c433175b71960c68d5945524d044f5ce19e1df2ca2480c214404000fca88a239186921948585cc388662611445ca4b0a8ccb896a8cd4630,0xdb2d2ec14aac9a88a47a0718696eb838c49018428808002f8521644521a23918652198630e2194b6cb4bb052ab26a2291e81c61a396e0c4901842880800238e50148591148688e4619486618c388652cb6bb4a98c2c9a2a1e91c81431a3b858611240200a2008e611445ca4b0c8ccb896c8cc4628,0x2235984461948525cc38866c8616221216b0e21a43a256495a560c09a2185888485ac388690e8959256958100684915191916232c24b2c8c32332e25b233d]
private theorem c7_ok0 : verifyRange 35 376 c7_gt 0 c7_s0 = true := by decide +kernel
private def c7_s1 : List Nat := [0x589565a23a18646119712e619d0161624511118690d11ca43090cc22b0e21c232a02c2c48a22230d21a239486121984621c232a08a0638,0xb2888a292e51158728c51c233e8a181d79a71f6cf5d85955134994111cd38b18a3082451030810006b1cf2286075e69c7db3d76165544d265044634e2c728c2091440c204001ac63c,0x494521ca35984461948612198630e219b40fbaf390b4d9acaec2caa6a2482278274459801438c4902881840378268494521ca35984461948612198630e219ac0fbaf390b4d9acaec2caa6a2482278074459809438c490288184037925161630d21ca3948612198710cd40348607dd71a6de6576165535124113473ce18b30a2481440c2040019c7348607dd71a6de6576165535124113463ce1cb30a2481440c2040019c634,0x7cc79d71b6196965535124505cf38d24a2c81c61440c286004001cd22888a2488ac3147488c222888ca384688cc42289222b0c51d223088a22328e11a2331,0x1461598446194861214486618c388690cc8a30b0b187290c242890cc388690cc843028c30c2acc2230ca43090a24330e21a433224c0a30c30ab3088c3290c242890cc388690cc8830,0x73703ef3ae34cacbaaa2692283079a61240e30a206102016545080f691444512446911844511194628e11a233981b7de75a39971759455349161024f20d84c1c61440c22ca04001cc93848a22289223488c222888ca314708d119cc0dbef3ad1ccb8baca2a9a48b08107926c260e30a206116502000e69144451617488c222888ca384688ce4838,0x31e75c6da61959455349140f5ce34a2c92071851030810207c07f08a2288ac3147228d223288ca384688cc5e75c6da6193165154d24503d734e7ca2c92071851030810003f34c02288a22b0c51c8a3488ca2328e11a2331,0x11845219185921248652198630e21a432e30e29c69b60b6555124d044f5d61c688920308510101f79d3618007b1cb02308a43230b242490ca4330c61c434865a61c538d36c16caaa249a089ebac30f11240610a20203ef3a6c3000f6118585c8c2c909243290cc388690cb462c08c2210c8c2410c84330c61c4308662738db4c94630baaa2692281eb1259103ef0e30a20610203a680fe49804611086461208642198630e218433139c6da64a3185d551349140f5882c981f78718510308101d3407f08c2c2e461208642198710c21989060e34db0c9472cba8aa49a089e598e9afbc38c49018428808002d9660118452191859219486618c388690ca5c69b60e64a5d65544934113c730b78674d2480c2144040020c72808c2290c8c2c90ca4330c61c4348652e34db073252eb2aa249a089e3185bc3ba69240610a20200106118585c8c2c90ca4330e21a432918a1c6da65839759551349140f30a2dd3492071851030810005f30a0232884b232c84b32c65c4b09672638db4c94730baaa2692281eb125906c0f8e30a20610203ce80fe91844611485921248652198630e21a432931c6da39960a5d551349140f58724b7c818d1440c204079d01dc72848c22308a42c909243290cc318710d219498e36d1ccb052eaa89a48a07ac3125be40e68a20610203ce80ee9184461616c909243290cc388690ca462808c2c488c3247230c84330e218433171b69938c6175544d24503d62c928874d1c61440c2040010cb3008c2c488c3247230c84330e218433171b69960e5d65544d24503cc2892cd2071851030810004728c0938,0x20d28b3091c008510318139c3d349961759551b691400870282a80c283280c8350700d019c9a5904943982801840883307327aaa2692282eb36d00c6c1c1051a61639210020a3060a67247aeb32c36d2aa22800c699c1051a61639210020a3060a47267aeb32c36d2aa22800c691c011a03804650184700cd480e011940611c0335023007208c00308e0198801c823000c238066214600e05180060196801c0a3000c032d2a30070a8c032900385460194951a038064a40700c94a8d419094190851a831d2831d]
private theorem c7_ok1 : verifyRange 35 376 c7_gt 26 c7_s1 = true := by decide +kernel

private theorem c7_all {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 376) (hN : Fintype.card V ≤ 35) :
    ∀ eid < 35, ∀ gb, c7_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False := by
  have h0 : ∀ eid < 0, ∀ gb, c7_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False :=
    fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := verifyRange_sound ctx hN 0 c7_s0 h0 c7_ok0
  have h2 := verifyRange_sound ctx hN 26 c7_s1 h1 c7_ok1
  exact h2

private theorem c7_hr0 : ∃ gb, c7_gt.get 34 = some gb ∧ decodeGoal gb = sunGoal 7 := by
  refine ⟨(c7_gt.get 34).getD 0, ?_, ?_⟩ <;> decide

theorem tf_g6_bound (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8)
    (hC6 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 6) :
    28 ≤ Fintype.card V := by
  have hctx : Context G 0x138 := mk_ctx_g6 hmin hno
  exact sun6_card_ge_of_root hctx hC6 c6_hr0 (fun hN => c6_all hctx hN 442 (by omega))

theorem tf_g7_bound (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧ c.length ≠ 8)
    (hC7 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 7) :
    36 ≤ Fintype.card V := by
  have hctx : Context G 0x178 := mk_ctx_g7 hmin hno
  exact sun7_card_ge_of_root hctx hC7 c7_hr0 (fun hN => c7_all hctx hN 34 (by omega))

end H1Certs

end TFCert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H1_R1.H1 :=
  ⟨TFCert.tf_g6_bound, TFCert.tf_g7_bound⟩
