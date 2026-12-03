import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card

-- Step Erdos64.erdos_64.R3.H1.R2.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos64.erdos_64.R3.H1.R2.H1.R1.H1.R1
-- Credit: @animeinc

/-!
Verified monotone minDegree >= 3 ZeroDFS certificate proof for `H2` of
`Erdos64.erdos_64.R3.H1.R2.H1.R1.H1.R1`:
Every finite `{C3, C4, C8}`-free graph with `3 <= G.degree v` and a `C_5` has `25 <= |V|`.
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

section H2Certs

private def c5_gt : RT := open RT in
(n (n (n (n (n (l 0x1140f34e30d3102cc2d128d29324e24a25220f20e2141d21cb1d519318f1941501551111120d30940550000716) (l 0x1510c1164d241039434e35531130f3162cf2ce2d629128d29224f2562102111d21931531140d40950550008697) e e) (n (l 0x144d24513d239535331030f3162d02cd2d529028e29724e24d25621420f2111d21931541150d60970570000718) e e e) (n (l 0xb28d24c24e20c1ca1c81cd18b18818e14914a10b0cc08d04e000044f) e e e) (n (l 0x161d619518b1944153d638f39235135331130e3172d02cd2d329228f2912502552142121d31941551160d609705700106d8) e e e)) (n (n (l 0x152541d445138f39235034e35531030f3132d22cf2d62932902912492121d31941541150d50960560008657) (l 0x174d24114113d438f39535235730f30d3172d62ce2d72902912522131d31941541150d50960560000698) e e) (n (l 0x111524533d339039435034f35630e3172cf2cc2d52912902952542522512121d31941551160d609705700046d8) e e e) (n (l 0x1241134e35230f30d3142cf2ce2d329028e29525324f2562142112101d11871951521531140d50960560000717) e e e) (n (l 0x164d64103d138e35530d3122cf2cc2d629228d29625425124f20e2141d31d01911521130d409505500006d7) e e e)) (n (n (l 0xa24920c1c81cb18a18718b14814910a0cb08c04c000038d) (l 0x1421321241141138f39435530e30d3162cf2cd2d329228f2932502512121d31941541150d50960560008657) e e) (n (l 0x1349441141138f39434f3523152ce2d528f28c29624c24b25721320d2161d01d71911921531140d50960570000758) e e e) (n (l 0xe14d14e10c10b28e24c20a20920d1cb1c91cd18c18a14b10c0cd08e04e001040f) e e e) (n (l 0x134153d139234e35630e3122cf2cc2d429028d29124f2512102141d31d21931541150d50960560000697) e e e)) (n (n (l 0xe30f2cc2ce28d29024b24a25220d20c2111cf1cd1d119018e14f1100d10920520000593) e e e) (n (l 0x162161d13d139039234e35430f30d3152d02cf2d62932902932522512121d31941541150d50960560008657) e e e) (n (l 0x171941944163d738f39235134e35331130f3152d02d329228b2912502552142121d31941551160d609705700086d8) e e e) (n (l 0x103d334f34e35431030e3122d12ce2d529128f2962522502532112121d31941541150d50960560000697) e e e))) (n (n (n (l 0x1244f39034e35130d3122ce2d328f28c29425024f2552132102161d41cb1d51911921531140d50960560000717) (l 0x1321314f15310f1130d00d309008e04e01038f38f3503112cc2d228d28b29324d24c24e20f1d01911511120d2093053002c554) e e) (n (l 0x171923d339435034e35331030f3162cf2ce2d72912902952542512522112151d21d31941551160d60970570004718) e e e) (n (l 0x1039434f34e35331030f3122d12cf2d529228e2962532512512102121d31941541150d50960560000697) e e e) (n (l 0x172962952944153d03d239138f3933513503533123172d62cc2d129424a2522131d41951551160d6097057000c698) e e e)) (n (n (l 0x1245038f39134e35230f3132d02d528f28b29625024c25421320d2141d11d21931541150d509605600006d7) (l 0x152114103d238f39334e35530d3162cf2cc2d42922912942532502111d21931541150d50960560004657) e e) (n (l 0x113d03d338f39335035530d3162ce2cc2d42922902972542512522112151d21d31941551160d60970570000718) e e e) (n (l 0x144523d539235034e3533113103162d32cf2d729028f29725424e2552112121d31941551160d60970570000718) e e e) (n (l 0x123d239039435034f35630e3132d12d02d529328c29725124f2542151c81d31921941511551160d60970570000758) e e e)) (n (n (l 0x134923d139034f34e35330e3142d02cc2d629429129725125025721520f2151d21d31941551160d60970570000758) (l 0x162511d11913d03d339434f34e35531030e3162d22d02d22912912522131d31941541150d5096056000c617) e e) (n (l 0x124534143d239334f34e35531030e3162d02cf2d72942912912552092121d31941551160d609705700006d8) e e e) (n (l 0x161d51d13d239039234f35331030d3142ce2d528f28b2962512502532112121d31941541150d50960560008697) e e e) (n (l 0x124554113d339334f35430f30e3162d02cd2d729228e2912502542122131d41951551160d609705700006d8) e e e)) (n (n (l 0x1139135034f35231030e3142cf2ce2d529228f2962532502532112121d31941541150d50960560000697) e e e) (n (l 0xf1cd2ce28f24b24a24d20c20a20c1cc18b18714d10e0ce08f04f0004450) e e e) (n (l 0x1245641435030e3142cf2cc2d328e28d29524f24e25720d2131d11c81d619218f1941511551101150d20d70930960570000818) e e e) (n (l 0x1214f34e34e30f2d028c28b29124b25220c2092101cd1ce18f1501110d10920520004553) e e e))) (n (n (n (l 0x114103cf39334e35231130e3142cf2d529028d29625224b2572132112161d41d71951921531140d50960570000758) (l 0x1025340e35130d3132cf2cd2d329228c28e24f2092131ce1cf1901501110d10920520004594) e e) (n (l 0x114153d23943503122cd2cc2d328e28c29325124f25520e20d2141cf1d01911521130d40950550000696) e e e) (n (l 0x1341139534f34e35131030f3142d22cf2d629428e2972532522522112151d01d31941551160d60970570000718) e e e) (n (l 0x175174533d239039535035130f3162d22cc2d728f28e29725324d2542102111d21931541150d50960560000718) e e e)) (n (n (l 0x162152123d03d339139039435035531130d3162d12cf2d72932922922532141d41951551160d60970570008698) (l 0x111533d139039434f34e3553123103162d02cf2d62922912932562092111d21931541140d50950560004697) e e) (n (l 0x114123d33943523132cd2cc2d528e28c29624e24d25421020f2151d11cf1d61901911521130d40950560000717) e e e) (n (l 0x120d20924143d13d039335530e30d3132d12ce2d629228d29024f2512121d31941541150d50960560008657) e e e) (n (l 0x103d439138f3523132cd2cc2d529028c29225124d24f20e2131d01d11921531140d40950550000656) e e e)) (n (n (l 0xf30e3112cd2cc2d228e28d29024f24d25321020e20f1d01911511120d20930530000594) (l 0x112502512102100d009205105201100b00f39035130d3122ce2cc2d328e28d28f24f2101d01911511120d2093053002c514) e e) (n (l 0x134523d239039534e35630f30d3172d02cf2d42912902922512542132131d41951551160d609705700006d8) e e e) (n (l 0x103d338f39535630d3122d12cc2d329029425124a25421220d2111cf1d219019514e1531140d50960560000717) e e e) (n (l 0x113d239038f3933513503563143103172d52cf2d42932922912552092121d31941551160d609705700006d8) e e e)) (n (n (l 0x1341338f35230e2cf28c28b29124d24b25320d20c2111d01ce18f1501110d209205300005d4) e e e) (n (l 0x1545039234e35130f30e3132d02cf2d629228f29425324d2572142102121d11d61951931541150d60970570000758) e e e) (n (l 0x162531154563d438f39235034e3533123132d02cf2d729128c2902542092121d11d61951931541150d60970570008718) e e e) (n (l 0xf21019004f05000f00e30f2cc2d028d28b29124d24c24d20e1c81ce18f14f1100d009105100184d2) e e e))) (n (n (n (l 0x1521141239038f39334f35431130f3152d02cd2d62932912972542522522161d51c81931541150d60970570004718) (l 0x174d441138f39535234f35731030e3172d62cf2d72922912942532502111d21931541150d509605600006d8) e e) (n (l 0x809141338f3913523142cf2cc2d228f28d29624d24c25521020e2151d41d31d61901911521130d40950560004717) e e e) (n (l 0x134523d439039435531030d3132d02cf2d628f28d29724e2552112092121d11d61921931541150d60970570000758) e e e) (n (l 0x153d134f30e30d3142d22d02d529328d29525024e2552122112131ce1cf1901511120d30940540000696) e e e)) (n (n (l 0x100cc2cd28e24b24a24f20c20a2101cd1cb1cf18e18c14d10e0cf09005000044d1) (l 0xa2541551114123d03d139234e35330d3142cc2d528e28b28f2532092101d11921531140d4095055000c616) e e) (n (l 0x134954523d439135034f3533142d02cc2d628e28c29725024e25721520f2171d11d21931541150d60960570000758) e e e) (n (l 0x124534133d139039434f34e35531230f3172d62d02d12922532141d41951551160d60970570000658) e e e) (n (l 0x174944553d739039335630f3122d02cd2d729128d29725324c24f20e2111d01d51941921531140d50960560000758) e e e)) (n (n (l 0x1039134e35230f30d3132cf2ce2d529028f2942522502572132112161d41d11d61921951531541150d60970570000798) (l 0x91080c40c7083086042045004001000028a) e e) (n (l 0x1141139234f35230e3132cf2cc2d528e28d29625424f2542132102151d01d11921531140d509605600006d7) e e e) (n (l 0x174133d438f39535331030d3122d12cd2d729128f29725624e2522102141d11d71921931541150d50960560000758) e e e) (n (l 0x1449038f35131030d3132cf2ce2d428d29724e24a25621120f2151d21d01d51931911971521561131140d509605700007d8) e e e)) (n (n (l 0x1241138f3903533142cf2cc2d328f28d29624d24c25521220e2151d41d11d11901921531140d50960560000717) e e e) (n (l 0x113d03d239039335431030d3152ce2d628f28b29225124d2542132111d21931541150d50960560000697) e e e) (n (l 0x161d51d44153d638f39235135331130e3132d22cf2d729028d2912502542122131d41951551160d609705700086d8) e e e) (n (l 0xe0ce08f04f00f34e34e30f2d028c28b29124b25220c2092101cd1ce18f1501110d10920520010553) e e e)))) (n (n (n (n (l 0xf39135034e35230e3152d02cf2d429128f29625225025421320c2171d51d11d31921961531541150d60970570000798) (l 0x174d44103d538f39635235135731130e3172d22cf2d72902912522131d31941541150d50960560000698) e e) (n (l 0x110d245339334f35430f30e3152cd2d628e28b29125024f2542122102151d01d11921531140d509605600046d7) e e e) (n (l 0x143d135230d3132ce2cd2d129028e29224f24e25521020c2111cf1d31901921531140d40950550000696) e e e) (n (l 0x152151d41ca1d43d538f39135035231030e3122d12cf2d629328d2932502512121d31941541150d50960560010657) e e e)) (n (n (l 0xd30d2ce28c29024b24a24f20e20b2111cf1cc1cd18e14f1100d00910510000512) (l 0x154913d038f39035330d3152d12cd2d529428c29524e24f2101d11921521130d30940540000616) e e) (n (l 0x114123d239034e35330f30d3142ce2d628f28b2952532512552142101d11921531140d50960560000697) e e e) (n (l 0x1511541139334f34e35231030f3142d12cf2d729228e2962542532512102161d51d21931541150d60970570004718) e e e) (n (l 0x175174514123cf39534e35331030d3172d32ce2d729629229024f2512121d31941541150d509605600006d8) e e e)) (n (n (l 0x81c918718a14914814a1061070c808904a000030b) (l 0x1528e28a04a0113d03d339434f34e35531030e3162d22d02d22912912522131d31941541150d50960560010617) e e) (n (l 0xa1090d14123d039335230e30d3142cf2cd2d628f28e2952532512552142101d11921531140d50960560008697) e e e) (n (l 0x153d03d039134e35330d3162ce2d229128b29425224c25120f2121d01d41931931541150d509605600006d7) e e e) (n (l 0x1245541334e3543112ce2cc2d328f28c29624d25620f20e2141d21cf1d71901891931501551111150d20d70940960570000818) e e e)) (n (n (l 0x1321645641034f34e35331130e3142d22cf2d629228e29625524f2502111d21931531140d40950550004697) e e e) (n (l 0xb2522121521120520124113d039134e35330d3142cf2cc2d528f28e2902512121d21931531140d409505500185d6) e e e) (n (l 0x151d43d538f39135034e35231030f3122d12d629328b2932502512121d31941541150d50960560004657) e e e) (n (l 0x1225141439038f39635134f35331230f3152d22d02d72932912942552092121d31941551160d609705700046d8) e e e))) (n (n (n (l 0x1748f39135034e35330e3152d02cf2d429128f29325225025621420c2171d51d11d61921931541150d60970570000798) (l 0x1214e15210e1120cf0d208f08e34f3102cc2d128d28b29224d24c24f20e20e1cf1901501110d10920520020513) e e) (n (l 0x1039235034f35330e3142cf2ce2d628f28c2952512502572122112131d11d51921941531561141150d60970570000798) e e e) (n (l 0x174153d239139335135030f3162d32cc2d728f28d29725424e2512102141d21d71921931541150d50960560000758) e e e) (n (l 0xf2541d31d21c91d41491500d009339434e35030f30d3112cf2ce2d229129029224920f1d01911521130d30940540024595) e e e)) (n (n (l 0x1139038f39234f3533103142cf2cc2d529028d2962522512532112121d31941541150d50960560000697) (l 0x142522121940d40903cf39134e3523132cd2cc2d428e28c29125024f2101d11921521130d30940540014595) e e) (n (l 0x152114123d03d339335130d3122ce2cc2d428d29524e24a24f2101d11921531140d40950550004616) e e e) (n (l 0x140540124523d139335331030e3142d02cf2d528f28e29725024d25621420d2151d11d61921931541150d60970570008758) e e e) (n (l 0x1341241234f35430e30d3162cf2ce2d529128e29725124f2552142132171d01d61911921531140d50960570000758) e e e)) (n (n (l 0x1245139034f30e30d3122cd2d328f28b29425325025621020f2161d51ce1d41921951511531140d50960560000757) (l 0x132574d74114113d238f39535435730e30d3172d62cf2d22902912522131d31941541150d50960560004698) e e) (n (l 0x1420914f0cf0914123d03d33913523132cd2cc2d428e28c29524e24d24f2101d11921531140d40950550010616) e e e) (n (l 0x1315214815210f35230d3102ce2cc2d129028d29325124e24f20f1ce1c81901511120d20930530010594) e e e) (n (l 0x133d039134e35430e3112cf2cc2d529228d29024f2522102111d21931531140d40950550000616) e e e)) (n (n (l 0xe34d30e2cf28b28f24c25020b2092111cc1ca1cd18e14f1100d00910510000512) e e e) (n (l 0xb24d20c1c91c81cb18a18818a14914c10a10b0cc08d04d000040e) e e e) (n (l 0x103d338f39335530d3122d12d429128c29425224d25621020b2121cf1d119019514e1531140d50960560000717) e e e) (n (l 0x1211111344f34e34e3102cc2d328f28b29325224c25321020d1ce18f1501110d10920520008594) e e e))) (n (n (n (l 0x1418f39135034e35231030f3142ce2d329128f29525224b2562132102151d41d11921531140d509605600046d7) (l 0x142132164524133cf39434e35631030e3162d52cd2d229129624f2502111d21931531140d40950550008657) e e) (n (l 0x174934544163d034e35330d3142cf2ce2d529128e29525224c25721020f2161d11d21931541150d60970570000758) e e e) (n (l 0x162552554924113d138f35430e30d3132d02cd2d629328e28f2542092111d01d21931541150d50960560008697) e e e) (n (l 0x151d74d74523d439039535035631130f3172cf2cd2d729228e2932502512121d31941541150d509605600046d8) e e e)) (n (n (l 0x1314f39035130e30d3132cf2cd2d229028e29425225124f2081d01911521130d309405400045d5) (l 0x144513d239039534f34e3563133103172d02cf2d72932922952542512121d31941551160d609705700006d8) e e) (n (l 0x71514123cf39335030d3142cc2d328e28b29524e24d25421221120f1d01911521130d40950550004656) e e e) (n (l 0x124554134133d439135430f30d3162d22ce2d728e28d29725524f2562102111d21931541150d60970570000718) e e e) (n (l 0x1234f34e3132cc2d028f28c29125024b24e20d2111ce1cf1901511120d20930530000594) e e e)) (n (n (l 0xc2cb28d24f20a20920e1cc1c91ce18d18a18b14c10d0ce08f04f0000490) (l 0xf20e2101d019004f05000f00e30f2cc2d028d28b29124d24c24d20e1ce18f14f1100d00910510020492) e e) (n (l 0x171574934513d339435531030d3142d02ce2d628e28d29525224f25721020f2161d11d21931541150d60970570004758) e e e) (n (l 0x144d03d238f39534e35630f3172cc2d529028b29325124d2542122112111d01d61921931541150d60970570000758) e e e) (n (l 0x1038f39134f30d3122cc2d129028b29425324d25220e20f1d01911521130d309405400005d5) e e e)) (n (n (l 0x1645641239034f34e35331130f3162d42ce2d629528f2902512121d21931531140d40950550000657) e e e) (n (l 0x1039134e35231030f3142cf2ce2d529128f29325224d2562132102141d11d21931541150d509605600006d7) e e e) (n (l 0x1515414b1520d20943d538f39235035331030e3162d12cd2d329228f2912542092111d01d21931541150d50960560014697) e e e) (n (l 0x144103d538f39335235135731130e3172d22cf2d72962932972502512121d31941541150d509605600006d8) e e e))) (n (n (n (l 0x1245039034f35130d3132ce2cc2d528f28e29425324f2562122102141d11d21931541150d509605600006d7) (l 0x1521649038f39435134f35631330e3162d52cf2d62912902922532092101d11921531140d40950550004697) e e) (n (l 0x90d24543d03d139335531030d3132d02ce2d728e28d29625224f2562152142111d21931541150d60970570004718) e e e) (n (l 0x134943d439039535034f35730e3122d12d02d629128f29525324c2512161c81d21931541150d60970570000718) e e e) (n (l 0x1641139235034e35431330f3162d52ce2d629128f29625325224f2141c81d01911521130d409505500006d7) e e e)) (n (n (l 0x1215038f39130f2cd2d028d28c29224c24b25321120d20e1cf1901511120d20930530004594) (l 0xc2522111511130530103cf39134e3523132cd2cc2d428e28c29125024f2101d11921521130d30940540018595) e e) (n (l 0x134944153d439135530e30d3162cf2cd2d329129029724f24e2572122102121d11d31941551160d60970570000758) e e e) (n (l 0x132110d10914133d239035430e30d3122cf2cd2d529128e28f2502111d21931531140d4095055000c5d6) e e e) (n (l 0x164543d639039235530f3112d02cd2d629228c29625324d24f20e2131d01d11921531140d409505500006d7) e e e)) (n (n (l 0x1441140e35130d3122ce2d328f29224f24d25520e20a2161cf1cb1d419318c1931501521111160d50d40950560000797) e e e) (n (l 0x1615241141338f39335130f30d3142cd2d528e28b29625224f2542102111d21931541150d50960560004697) e e e) (n (l 0x134173d03d439139535630d3122d12cc2d429228d29725324e25520f2111d01d31921941551160d60970570000758) e e e) (n (l 0x1511345245438e34f30d3102d228c28b29524d24b25421320f2101ce1d018f1911521130d40950550004696) e e e)) (n (n (l 0x110524534103933543152cf2cc2d428f28d29124f24e25620d20c2151d21ce1d61901911521130d40950560004717) e e e) (n (l 0x152524114133d13d439139534e35630f3172d02cc2d329228d2922542092131d41951551160d609705700046d8) e e e) (n (l 0x1619518a14a1154163d03d339139435134f35731230e3142d32d02d229225124a2131d41951551160d60970570010698) e e e) (n (l 0x174524163d039334f34e35431130e3132d22d529428b29725024f2552112121d31941551160d60970570000718) e e e)))) (n (n (n (n (l 0xe35030f30d3112cd2d228f28e29325024e25421220b2151d31cf1d11901941511521130d409505500006d6) (l 0x1025120b2141541103d139234e35330f30d3142cf2ce2d52912902922532092101d11921531140d40950550014616) e e) (n (l 0x103cf39135130e3122ce2cd2d328c29524d24a2542122102141cf1d31901911521130d40950550000696) e e e) (n (l 0x1441341139134f35330d3172cf2ce2d429228c29525224f25621520e2121d11d61901931541150d60970570000758) e e e) (n (l 0x124114113d239334f35430f30e3152ce2cd2d429329725624a2562102151d11d21931541150d60970570000718) e e e)) (n (n (l 0x1545039134e35230f30e3132cf2cd2d429028f2972532502562142122121d11d61951931541150d60970570000758) (l 0x141d14103d238f39435530e30d3162cf2cd2d32922912932502512121d31941541150d50960560004657) e e) (n (l 0x1541140f35130e30d3122cf2ce2d328d29524e24a25621420f2171d61d21d31911941521571101140d30d509605700007d8) e e e) (n (l 0x1108f0903d239139334f3112cd2cc2d329228c29425024d24e2081cf1901511120d309405400085d5) e e e) (n (l 0x1039034f35430d3132cf2ce2d229128f29525124c25621220e2111d01d31921951541531140d50960560000717) e e e)) (n (n (l 0x1341140f35130d3122ce2cd2d428e28c29425324f25620f20e2161d51d21d21911951501531140d50960560000757) (l 0x1428d2952532122124103d138f39335430e30d3152cf2cd2d029124a2512121d21931531140d409505500145d6) e e) (n (l 0x174524133d439234f34e35631030e3132d12d529428b29725024f2552112121d31941551160d60970570000718) e e e) (n (l 0x1345245039535230e3142ce2cd2d428f28c29624f24d2552132102101cf1d11921531140d509605600006d7) e e e) (n (l 0x124534153d039134e35430d3142ce2d629228b29724f24c25120f2121d01d51931961531541150d60970570000758) e e e)) (n (n (l 0xf39034f35131030e3122d12cd2d629228e29425324f2552142102171d51d11d31921961531541150d60970570000798) e e e) (n (l 0xa1ce18a18818f38f35030d3112cd2d228e28b29324e24c24f2101d01911511120d20930530010554) e e e) (n (l 0x124143d538f39335135035731130e3172d32cf2d72962902922542092121d11d31941551150d60960570000718) e e e) (n (l 0x1121105101000f34e3102cc2d128d28b29224d24c24e20f1ce1d018f1881501110d10920520010553) e e e))) (n (n (n (l 0xf39135034e35231030f3142ce2d329128f29525224b2562132102141d11d21931541150d509605600006d7) (l 0x174d14103d438f39535235135731230f3172d62ce2d72902912522131d31941541150d50960560000698) e e) (n (l 0x103d138f3923523102cd2d128c28b29324c25420d2092131ce1cf1901511120d30940540000615) e e e) (n (l 0x133d035430e30d3102cf2ce2d229128e29625224d2552132112111d01d418f1951521531140d50960560000717) e e e) (n (l 0x1321221121218f14f11135230d30f2ce2cc2d028e28d29325024f24e20f1d01911511120d20930530018554) e e e)) (n (n (l 0x124503cf39134e3523103132ce2cc2d428f29625024d25521320a2151d41d11921531140d509605600006d7) (l 0x1225320c2111d119205200f39034e3513122cd2cc2d328e28c28f25020920f1d01911511120d2093053001c554) e e) (n (l 0xf38f35030d3112ce2cc2d228d29324e24a2502111c81cf1901511120d20930530000594) e e e) (n (l 0x140d40923d339335034f35631030e3142d12d02d529128f29725424e2522112151d21d31941551160d60970570008718) e e e) (n (l 0x1321039534f34e35231030f3132d12cf2d629128e2942532522502141c81d51911921531140d509605600046d7) e e e)) (n (n (l 0x134943d134e35030f30d3152d02ce2d429228e2952532512572112102171d61cf1d61921931541150d60970570000798) (l 0x152575174d74114123d539134f35630e30d3172cf2ce2d22902912522131d31941541150d50960560004698) e e) (n (l 0xa1d10510113d038f35030d3122cc2d328e28b29424e24d25221120f1d01911521130d3094054000c5d5) e e e) (n (l 0x121911911503112cc2ce28d28b28f24e24c25220f20d2101cd1ce18f1501110d1092052000c553) e e e) (n (l 0xe34f30d3122cd2d028f28b29325124c25020e2111ce1cf1901511120d20930530000594) e e e)) (n (n (l 0xd2ce28b28f24a24d20c2092101cc1cb1ce18c18d14e10f0cf09005000004d1) e e e) (n (l 0x1448f39134e35231030d3132d02cf2d628e29525124f25721020a2141d31d11d61921951531541150d60970570000798) e e e) (n (l 0x1551441141539634e3533123122cf2cd2d328f28e29725124c24f2161c81d31901921511541150d60970570000758) e e e) (n (l 0x124533d03d439039534e35630f30d3172d12d02d42932922912522131d41951551160d60970570000698) e e e))) (n (n (n (l 0x715034e35130f30d3132cf2ce2d229128e29525224f2542132102101d41871911521130d40950550004696) (l 0x154553d034e35230f30e3152d32cd2d529428e29024f2502111d11921521130d30940540000616) e e) (n (l 0x174524153d234f34e35331030e3162d42ce2d429329129725024f2562152111d21931541150d60970570000718) e e e) (n (l 0x141d31d21d01103d238f3503132cd2cc2d128e28c29425124d24f20e2101d11921521130d309405400105d5) e e e) (n (l 0x142954d545239435134e35530f30e3152d22d02cf29025020f2091ca1911521130d30940540004616) e e e)) (n (n (l 0xf38e35130d3102cf2cc2d229028d29325225124e20f1c71881501110d20930530000594) (l 0x111d11933d139039434f34e3553123103162d02cf2d62922912912522131d31941541150d50960560008657) e e) (n (l 0x103d138f3923503112d228c28b29324d24b25420d20c2131ce1cf1901511120d30940540000615) e e e) (n (l 0x124534113d439334f34e3563123103172d02cf2d729528e2952542512121d31941551160d609705700006d8) e e e) (n (l 0x1641139335030f30e3142d22cd2d629128d29625524e25621220f2151cf1d41931901511120d30940550000717) e e e)) (n (n (l 0xf35030d3112ce2cc2d228e28d29424f24e25321120f2151d21d01d61931901961511541121150d30d40950560000797) (l 0xf1cd1ce18d18f0cf08c2cd28e24b24a24f20c20a20b1cc18d14d10e0ce08f04f0018410) e e) (n (l 0x133d13d439535331030e3142d02cd2d628e28d2952522512572112102171d21cf1d61921931541150d60970570000798) e e e) (n (l 0x113d339039235035431030f3162cd2d728b29425224a25521120e2151d31cf1d21911961531541150d60970570000798) e e e) (n (l 0xf04e04f00e00a00d2cf28b28e24c24a25020c20b20e1cd1cc18d14e10f0cf0900500014491) e e e)) (n (n (l 0x114123d339235134e35331030f3142d02d429129524a25620b2092171cf1ce1d51921961531541150d60970570000798) e e e) (n (l 0x1415038f39135230f30d3142ce2cd2d529328f2932522502512111d01c81921531140d40950550004656) e e e) (n (l 0x144113d239334f34e35530e3162cf2cc2d229129725024a2512102141d21d51931961531541150d60970570000758) e e e) (n (l 0x102111cf1d038f39134f35330d3142ce2cc2d529228f2922512502532141c81d01911521130d4095055000c656) e e e))) (n (n (n (l 0x1039135034f35430f30e3122d12ce2d529228f2962532502532112121d31941541150d50960560000697) (l 0x1628a20a1175113d03d539239039735334f3573163103172d22d12d328a2512121d31941541150d5096056000c698) e e) (n (l 0x1011141239234f35330f30e3152cd2d628e28b29425024f2542132112151d01d11921531140d509605600046d7) e e e) (n (l 0x124513d339038f3953543142d02d529028c29624d24b25720f20c2131d21cd1d31911961521541150d60970570000798) e e e) (n (l 0x174524103d339235530f30d3142d12ce2d729328d29725424f25721620e2151d01d11921531140d50960560000758) e e e)) (n (n (l 0x134914113d238f39434f35531030d3162d02ce2d72932912922532141d41951551160d60970570000698) (l 0x122111511130530103cf39134e3523132cd2cc2d428e28c29125024f2101d11921521130d30940540014595) e e) (n (l 0x154524133d239435330e30d3162cf2cd2d429129029724f24e2572152102161d11d21931541150d60970570000758) e e e) (n (l 0x1118f14f10b00a00f38e3503112cd2cc2d228f28c29325024d24e20f1d01911511120d20930530014554) e e e) (n (l 0x114153d139234e35330d3132ce2d628f28b29425024c2522141c81d118f1921501561151130d40950560000717) e e e)) (n (n (l 0x103d239039235134f3533113142cf2d529028c29625124e25721320b2141d21d61951931541150d60970570000758) e e e) (n (l 0x131d31930d30934103d139134f35230f30e3142cd2d528e28b2902522092111d21931531140d40950550010616) e e e) (n (l 0x143d538f39135034e3533103132d12cf2d629228c2902522092121d11d31941541150d50960560000697) e e e) (n (l 0x124534153d134f30e3102ce2cd2d628d28c29425224e25120f2121d01d41931931541150d509605600006d7) e e e)) (n (n (l 0x123903933553132cf2cc2d228f28d29425024f25620d20c2141d11ce1d51911901961511521130d40950560000757) e e e) (n (l 0x141d038f39134f35330d3142ce2cc2d529228f2922512502502111d21931531140d40950550004616) e e e) (n (l 0x151d41ca1d10d10943d538f39135035231030e3122d12cf2d629328d2932502512121d31941541150d50960560014657) e e e) (n (l 0x124534153d139039434f34e3543133162d22cc2d729028f2972512522131d41951551160d609705700006d8) e e e)))) (n (n (n (n (l 0x1244e35030f30d3132cd2d428f28e29525024e25321120f2141d21d01d619518b1961511521130d40950560000757) (l 0x161513d03d239435034e35630f30e3152d32d02d72922912932512552142121d31941551160d609705700046d8) e e) (n (l 0x154533903923533122cf2cc2d129028f29624f24d25720d20c2151d41ce1d61941901921511541131150d609705700007d8) e e e) (n (l 0x113d139039434e35631030f3132d22d02d529228d29725324f2522112151d41d31941551160d60970570000718) e e e) (n (l 0x114123d03d339039434e35530f30d3132d22d729628b2942512552112121d31941551160d609705700006d8) e e e)) (n (n (l 0x1139038f3923503543113142cf2d628f28d29725024b2552122112151d31cc1d31921961531541150d60970570000798) (l 0x113d03d338f39435035730e30d3152d22d02d62922912952542562132111d21931541150d609705700006d8) e e) (n (l 0x113d139039235034f35530f3162ce2cc2d42932902972542522512151c81d31921961531541150d60970570000758) e e e) (n (l 0x100cf08c08d2cc2cc28f24a24e20d2092101ce1ca1d018f18b14c10d0ce08f050000c4d1) e e e) (n (l 0x1441139134f35030f30e3172cd2d329228f29525224b25621320e2131d01d21911951541561141150d60970570000798) e e e)) (n (n (l 0x1139039334f34e35231130f3142d22d02d629028f2962552532512141c81d21931541150d509605600006d7) (l 0x1321241141138f39435530e30d3162cf2cd2d329228f2932502512121d31941541150d50960560004657) e e) (n (l 0x124143d339234f34e35531030e3172d02cf2d329129625424a2552112161d11d21931541150d60970570000718) e e e) (n (l 0x151941931943cf39134e35230d3152ce2d129028b29325024c25020f2131d21d11921531140d4095055000c656) e e e) (n (l 0x124564113d338f39434f35430e3152d22cc2d729028d2932552092111d01d31921941551160d60970570000718) e e e)) (n (n (l 0x1245034f35130e30d3132cf2ce2d429028e29525224f2562132102141d11d21931541150d509605600006d7) e e e) (n (l 0xe0ce08f3503112cd2cc2cf28e28c29224e24d24e2081cf1901501110d10920520008513) e e e) (n (l 0x1541339434e35130f3122d02cc2d528f28d29525124e25220f2101d11921531130d40940550000656) e e e) (n (l 0x111110d108e08d30e2cf28b29024c24a25120c20b20e1cd1cf18d18e14f1100d00910510010512) e e e))) (n (n (n (l 0x1134e35030f30d3132cf2ce2d229028e29425224f2552132112101d11871921531140d40950550000696) (l 0x1444f38e35230d3142d02cd2d429328c29024f25420e20f1d01911511120d209305300005d5) e e) (n (l 0xf39034f3102cc2d128b29224d24c25320d20a2111ce1d218e18f1501110d209305300005d4) e e e) (n (l 0x103cf39035530e30d3122d12cd2d629228e29425325125120f2131d01d41921931541150d509605600006d7) e e e) (n (l 0xe1cf14e14f10c2ce28f24b24a24d20c20a20b1cd18718c14d10e0ce08f04f0010450) e e e)) (n (n (l 0x1139038f39234f35331030d3142cf2d529028b2962522512532112121d31941541150d50960560000697) (l 0x1649038f39335134f35631430e3162d52cf2d62912902902512121d21931531140d40950550000657) e e) (n (l 0x1349038f39134f3523142cf2d528d29325024a25420e20c2161cc1cb1d51911901961511521130d40950560000757) e e e) (n (l 0x130d30923d639038f3923513503543133103172d32cf2d52942912912552092121d31941551160d609705700086d8) e e e) (n (l 0xc2103d439138f3523132cd2cc2d529028c29225124d24f20e2131d01d11921531140d40950550004656) e e e)) (n (n (l 0x134933d139034f34e35230e3142d02cc2d529429129725125025721620f2151d21d31941551160d60970570000758) (l 0x1329228e28d2941d41910d10940530510540130110114103d239334e35430f30d3152cf2ce2d02912512121d21931531140d40950550038596) e e) (n (l 0x1345441341239234f35530e3162cd2cc2d728f28e29425124f2522112151d01d31941551160d60970570000718) e e e) (n (l 0x144103d538f39335235135731130e3172d22cf2d72962932952542502111d21931541150d609605700006d8) e e e) (n (l 0x1139039234f34e35331030f3172d42cf2d62952902942532522552112161d11d21931541150d60970570000718) e e e)) (n (n (l 0x141565124564163d13d33953503132cd2cc2d228e28c29624e24d24f2101d11921531140d40950550004697) e e e) (n (l 0x103d239334f34e3523113103142d12cf2d628e29725024a2552132112151d21d41931941551160d60970570000758) e e e) (n (l 0x151523d439534e3513103132d02cd2d329128e29624f24c25020f2121d11d41921931541150d509605600046d7) e e e) (n (l 0x154913d03d039135330d3142ce2cc2d528e28d29524f2502111d21921531130d40940550000616) e e e))) (n (n (n (l 0xe2cd2d028c28b29124d24c24f20e20c2121cf1cd1d119018e14f1100d10920520000593) (l 0x110510154113cf39234e35531330d3152d42ce2d528f2902502111d11921521130d309405400085d6) e e) (n (l 0x103d138f3933503523103122cf2d528b29624c24a25421120d2141d31ce1d51911921531140d50960560000717) e e e) (n (l 0x100cd00d30e2ce29024a24c20b20920f1cd1ca1cf18b18c14d10e0cf09005000084d1) e e e) (n (l 0x113cf34e35030e3142d32d22d629128c29625224d25621520e2161d31d01d418f1951501511120d30940550000757) e e e)) (n (n (l 0xb28a24d20920c1cb1c81ce18c18918e14d14a10b0cc08d04e000044f) (l 0x124544103d139334f34e35630f3172ce2cc2d52932922952502562142111d21931541150d609705700006d8) e e) (n (l 0x140d33d439239535331030d3142d12d02d628f28d29525225125721120e2171d01cf1d61921931541150d60970570004798) e e e) (n (l 0x120d20924544113d339334f35630f30e3152d02cd2d729228e2912502552142121d31941551160d609705700086d8) e e e) (n (l 0x154153d039235130e3132cd2d529128b29525424c24f20d20f1ce1d31921901511120d30940540000696) e e e)) (n (n (l 0xf35030d3112ce2cc2d228e28d29524f24e25421120f2161d21d01d41931901931511551121160d30d40950560000797) (l 0xd18c18d14c10b24a24c20a20d1cb1c81c918a14b10c0cc08d04d001038e) e e) (n (l 0x1519515511139134f35230d3132cf2ce2d428e28c29525024f2522102131d01d11921531140d4095055000c656) e e e) (n (l 0x123d539634e35131030d3132d12d329028e29424f24b25020f2121d11d41921931541150d509605600006d7) e e e) (n (l 0xf04e04f00e00d2cf28b28e24c24a25020c20b20e1cd1cc18d14e10f0cf0900500010491) e e e)) (n (n (l 0x103d134e34f3122d328e28b29224e24c25520c20b2141d01cd1d419319119114f1551101120d30940550000716) e e e) (n (l 0x1038f39234f35330d3142ce2cc2d529128f2922512502502111c81d21931531140d40950550000656) e e e) (n (l 0x162554543d638f39335235331030e3122d02cf2d729128d2902542092121d11d51931941551160d60970570004718) e e e) (n (l 0x1139038f39234f35531030d3172d32cf2d62942902932522512542112161d51d21931541150d60970570000718) e e e))) (n (n (n (l 0x1421341034e35130f30d3142cf2ce2d229128e29525224f2502131d11c81921531140d40950550004656) (l 0x175174113d338f3953523523113103172cf2cd2d729628e2932502512121d31941541150d509605600006d8) e e) (n (l 0x122134913d03d439039434f35630d3172ce2cc2d52922902952532512512161c81d21931541150d60970570004718) e e e) (n (l 0x144d039134f34e3523132ce2cc2d528f28c29625024f2552142102171d61d11d21911971521531140d50960570000798) e e e) (n (l 0x174533d439535034e35231130f3172d32ce2d729628f2972522502542102111d21931541150d50960560000718) e e e)) (n (n (l 0xb28c24d20a1c91c81cc18b18818914a10b0cc08d04d00003ce) (l 0x151d11d24533d03d539634f34e35731030e3142d12d02d42932922912522131d41951551160d60970570008698) e e) (n (l 0x124564133d439135330e30d3152cf2cd2d429229029624f24e2502111d21931541150d50960560000697) e e e) (n (l 0x111501110cc0d108c08e30d30d2d028b28f24e24a25120f20b20c1cd18e14f1100d009105100184d2) e e e) (n (l 0x114133d039235230e3142ce2cd2d528f28c29625124d25020f2141d11d51931921531140d509605600006d7) e e e)) (n (n (l 0x1140f30f2ce2cd2d228e28c29424d24c25221020d2131d11ce1d318f1901511120d30940540000655) e e e) (n (l 0x161d615241141339135330f30d3142ce2cd2d528f28e29625224f2542102111d21931541150d50960560008697) e e e) (n (l 0x172552554543d738f39235034f3533103132d22ce2d629128c2902542092121d11d61951931541150d60970570008718) e e e) (n (l 0x114133d034f30e3122ce2cd2d428d28c29525124e25020f2121d11d21931531140d40950550000656) e e e)) (n (n (l 0x134524103923543152cf2cc2d428f28d29324f24e25620d20c2151d11ce1d11901921531140d50960560000717) e e e) (n (l 0xf39030e30d3112cf2cd2d329228d29225125024e20f1c71881501110d20930530000594) e e e) (n (l 0x160d44123d13d139335230d3152ce2cc2d628e28d2952532572102092131d01d418f1941511561121150d60970570004798) e e e) (n (l 0x91d13d03d239335030e30d3142cd2d528e28b29325225124f2101d11921531140d40950550004616) e e e)))))

private def c5_s0 : List Nat := [0x5129243128b0c2c9082a2c888b052122456114844a2162446115445111060050d10ac225108a42308a422a88a2220a918465149446110546111114c42490a242c48ac230888c42308aa22888810661548612166049812206481890544111056850010c3110a322d08c242a489422c888a221a9885121624561184446211845511444404110,0x9986261448556168862116444683108443090a2428a8b0a34a892a2428c8a2228810230188422184851214505841a5049412106441110418018,0x581460488156464910206641910569559349444f40e34c2c92862071421035c10000709602c0a302440ab232488103320c882b218856119886521484611144459110a49222c0a3023208103220ac98b190c6661688412124c62210886121063163218ccc2d108242498c442110c2420212c2ab0888602140842111445611195544d21913ce30d2d024a207141103080000c1185544d21913ce30d2d024a207140103081000c018,0x88849219484611148619158459115444192908a430c88c23110a322b08831921a60588142049419104441848518165048415e001010848c3210a4a2308c4231108442108c2221291859219a45491298622188442118444492409482b10c442290b482420c882220af062091859219a4549129862218844211844444508,0x4916504941924618195064411105794428922ca08a830c0a3032208882bc22e1a21488661189842618846111664449310c522cc89322b08c222308aa22888a8c214b882cb8918465149446110546111195944d254640c3ce34b2894481c10851030000f0461651349519030f38d2ca2512070021440c1003c018,0x48429c88c23108c8c31108442108c2221c91c5931998546129c6231888422184840860c,0xb028c09102ac8c922040cc83220af249116051812206441564588199057825c49222c0a3023208103220af2caa6928ba089e71a59460e49018830a1020002e1ae2caa6928ba089e71a59460e49010830a1820002e12e2cb88885021144602158442111d55649350740f38d44b28c20904414600308013047155924d41d03ce3512ca3082401051810c2004c01c,0xa2a3249a079c6985a251048e20ab0200610036194485191466251956651195154931903ce34c44b2882470441400c2002c1185154931903ce34c44b2882470041410c2002c018,0x112c24a330a4c231092430b082c30908d066158862216486121448589112462111885611484408118,0x88860210844511988561188459111a5951944d240d38f28c2d12481c11440d7080008c11844430108422288cc42b08c422c888caca8ca2692069c79461689240e00a206b8408046988622180842114086211644464018,0xaa83a49a279c6985a051048c28622c1020004e9496625849465562448911d,0x2121684451198865212845211644459090b422908cc432909422c888b002898846219485861848512109443524c33d138d30a2c9408187545084594040009d50c4c42310ca42c30c24289084a21a92689e72069851649038c1a828812a080015a8189a489e81c69851649038c286204080aa800f8a18464548186448918605181120534a40c322448c3028c089029a88965619884561848512119,0x9996265499506581959258495255225975484d445038f34c48b24a047105183002008c1205975484d445038f34c48b24a007105183042008c020,0x2442a90d423130a4c2d10c4230888b02616186461588462148859216144a61888485191442831404c2c30c8c2b108c42910b242c2094c311090832208704280894a511545151184491189461111d,0x98112050812104491660618199064415e048a420cccb0c0cc83220af1cb8898519114466611846211215945524c840f38d44b30a243187085101000370c8165154932103ce3512cc2890861c314404000dc220,0x10aa89a489a79c61651280e288184080b0c01da55515558656156515845511521,0x216184851911446521a844a114844788c2ccc2930b442910c243442910b222c4420400e2555155661518558559456115445495459525348e40f34c2ca4471880c204014400ec724,0x44608f39030b24a3481c35451164d44810004334c2530cc42310b0c2490c24289084a230479c81859251a40e18aa889a89020007e2841a6129866211885861248612144843533090c2230b24248888a33088ca121284621124466212485911444459444518f40c28b24834e1c30814c4497016540330451090942310892233109242c88a2222aa2228c7a061459241a70e184026224b82b2a019a12188449114446621248591115005115023c638c2c928d4080c7152113595040006c2142423240c422288c3028c08902a28a831e72061649469038612628892a080015a2a1e30471859252069018e2a6908a820001628426a04846481884451186051811205450a2b4c331094c3090a2421a18c1a6129866211884921618612144842533088c2c909222228cc223288c81e71859449a40e10a2069020005e99844616484451984464218,0x911849465565866111e5d54d458740d3cc3922ca448242184143040001c21c,0xa495921848661144461251885211165242090d423108cc430908922908a222144645211844644564446111a2420414,0x3442290ac23130aa42308aa22888891521584461116162615445111120040290c4c2d10ac22308a22224aac3a622469e81c610592522a0c08ab801840278220aac3a622469e81c610592522a0c00ab82184027802030814619946961894455185449111d,0x29222c0c9024c8c3020c0c1024a0af149116064812646181060608125057805c292324093222c0c3030409282bcb2e0525458606140846518586251215155924c83d039130d28b241187003085100530481455649320f40e44c34a2c90061c10c2144014c020,0x14b092430c8ac22c88c4c30909222a88892961248619158449115446261848449128924a2c2c2c2c288d2111585611526449819205782185c406104a2ab08c0cac12c4c3090892020649552514966619586161249626109849211d,0x62444911606481264618106060810205782488b0324093230c083030408102bc02e012585851619896061808465121,0x22c3030a0c2810c2c30108c23108910185a216261588658582156611984621888408020,0x2832642291a71461e5a04882aa38612eb02000c664859119984961858661104446544c819244d38c2903cb2451165470c2040017c5183242c88ccc24b0c2c33088222321895925645606598966151454851288c82c2088828a8b3024c0cc83220ab2251190515166049819906441560951310a443210ccc313088431288aa6a0a90c41a61c7a052259208ea88b0018402d8228988522190866618984421894455350548620d30e3d02912c90075445810c2016d310b10b330c4c2210c4a22a00a245504458959986161984464620,0x131d245038d2cc3ca2481440c2506040019ccb2922b0b2b32b30ac22a3a98840e92259a61479c81218432c2aaa02000ae119491599952252154455985484b309242c88cc43090942288888a52119462516146451888665149444511a5131922111d034b3cc38a1090c11425c0595012c1184a42328c4a2c28c8a3110cca292888a232a263244223a0696798714212180284b82b2a025a52199446518946451888525111446401842c2320d0822208cc2c40cc83220a8a6a244063a069859e89c50848cb0a12a080009a2619885221648625124843544c84870d034b3113ce28910118214054003043144c84870d034b3113ce28910018214154003003065042c2320d0822208cc2c40cc83220a89020598492164466218484a1144444431c,0x1e71a61651240e30a206926102022800d6618445118449119984461984444cb0c2c2cc8cc2308886999112451819204f4cc889228c0c9027a9996125918512515,0x4503ce30d28b247206114143081013480670c42c90b2230b0cc43308822222264549186051814205144c8a9230c0a302840a292659496421149662119]
private theorem c5_ok0 : verifyRange 24 280 c5_gt 0 c5_s0 = true := by decide +kernel
private def c5_s1 : List Nat := [0x1d211340f30d2ca21124e1850405d60c2554018d50894c34b0c2c3108d222088888e92621e8186945a241270a32c080184aa802b8a20a844a61a58616188469110444444b0b0c30308aa30a8c8a23a2585861818455185464511d,0x28c2288d2c33088c23108c2220889114451115661948484598846218886121048408020,0xc308ca253090c2a309022208890018428221030e5126166aea9e72ca22826900f620218611944a61218546120444111130c232894c2430a0c228884a9816506441510462114861816104841520c0b2828902d20c482a20c302520b082420a120a08614651a044a616184861104444930b2c3110b24253092c251082881069859612585a216484a6128841432894c2430a0c2288848028818211038c6165126a8aa282eb1e726900f66184a612185461494481110444453090c2a30a4a240888222268864452984a2105490a53090c28308a22120841a616585a216484a6128840450cc34400718a20b2524c109140f380774b0a530a8c2208888800698596168859212984a21010c528d08018730824b4d20443ce45001dcd10c88a5309442029214a614184511090800348c0c2288868a19a61438c41648220402079c03982181a4606114443450cd30a1c620b2401020503ce01cd0308a221a0060691918454534c2ca1c81890440c200e01bc1140d232308a8a69859439031200818409c037a461150050e34328c2461c82c50843c1011400474b02d20c0828208c230c09c9a4181050411846181390d23288c30a1a1a46411861454314,0x18516292390308684182000fea4961a115,0x4a2071891440c200c2c0834cc2490a3220a248519105,0x21614a446114845011518621180469211222630b0a2c29108ae2230ac43010a0420410821614a4461148450115186211804692111,0x5619884621658652154861214e44582b0cc42310b2c3290aa43090a7222c10a252568549915896815824484b208c831208122a40c2820a0c902bc5904641850414102464815e4523108ca224c8a422488a8c34c8890cb8aae392156441911945891814475655251320740f39134c2ca2450c4182040022c31c5954944c81d03ce44d30b2891421060c10008b0870520,0x1651094595185878611546611844468d109442b0882423088a22908c2222498c5161688613128859210485461021061618,0xd10ac225108242308a422288c22214e18565109446111546111194c628b0b443098a8c2510b2420908326314585a2184c54612885921048404218,0x1318c26231082630b0ac42c90a2420498c5161848512161056216484841510418300,0xe185651094461115461111e5d65135474503cc38d2d2289203106142040026c31c5d65135474503cc38d2d2289202106143040026c21c,0x1348440f44e34b30a2481561c65540c2040010d2b08ac33108c42c30ca43090a2422a8485a111444a1148479119484788c2ccc2930b443110a442442f2432228302388485a111444a1148479119484748c2ccc2930b443110a442442f2432228121216845211284791194847401c444b2b0cc422b0c2428908aa4289584561988462161865218485121114d21103d138d2cc2892051d51940c204000fc288ac43090b4233108f24aa680839c6a2616792414282a0c02eb061013e08e24aa680839c6a2616792414280a0c0aeb061013e00e11a112061a122861814605201554935501c438d44c2cf2482855171960400c2024cb10b422288c2433108ea4aa680e21c6a2616792414282a0c02c18404b823892a9a038871a89859e49050a028302b061012e00e28a8468448186848a186051814805552144ac22b0a242240b0c3290c2432408a8e2095845619884621618652184851211142425088a23110a423c88ca423c918462198865218484641164935101c538d44c2cf2482845971950400c2024d6144935101c538d44c2cf2482845571960400c2024d51414710909422288c442908f2232908ea4a268a079c69859241420e08c280b2a18404782389289a281e71a61649050838030a0aca861011e00e11915206191224618146044815129030c891230c0a302240a8a22595866211586121448445210,0xa78661c51231a40e58422690202280146a58616118866914a4411124843453c330e28918d2072c108448045000bc10c52c30b08c43348a52208892421a29e19871448c6903960042240a28005e8586691044508524843400c40a2508b222488acc32308a8a116444911598646115,0x924588122058411104991160524121064415e32428c8a44b310c4228888a9825488499186445112485211944439322a88a908b32ab08c222888810018925522198461110445245648424214,0x4922c409102c209522c488c82420c882bc44c5221a4c622164866118444111065571310c442c90a44b108a2222a9255221844411119159210608c3110a44308ac88ac90ca221410211459185221884541188849211108c2910c2a2c288c231109242908ca22288852495664689184441116484891050c40114,0x910b2428c8a44b310c4228888d122184441119254645648439110a44292ac22b222ca222444548918845211444644511856118444282101030318,0x256151846514844921594625184451110a244a88aca431089223128c8a224a2154451985161188412108942210e0a42428ac22c889222288b442ca8a4222cb8600200042561518465148449215946251844511109,0x18514144611098621180450111e124a8b0824291284c33108c423489856218484891124621101164910a146021c,0x12619186421a844461488461184443845034d03cd28e30b207489446045097016540bb0430930c8c3210d422230a442308c2221a2281a681e6947185903a44a2300284b82b2a05da4619084461488461184443400c08c29088423230d423088822222498646111864218946a114884611844439310a443090a302320a2424c0d0832208882ac086126191844619086251a84522118461110d4c42910c2428c08c828909303420c882220ab24611186421894522118461110d0030090cc22088d443108a4228888492218485181190512126068419104441562443090a24232093030c0d083220ab00a849864218945451a84522118461110d5031103d308d28e1cc20b489445181556000b70430930c843128a8a3508a442308c2221aa062207a611a51c39841691288a300aac0816e9086251514522118461110d00305080840230a422108c8c3508c222088888151444516191444511a0845101921cd30b38a3c92134430450155d602cc1180845101921cd30b38a3c92134430050555d602cc0181242090cc23510c422908a22208884926121864611114a11844438530acc2b10a442c909242ca8c2a2428a2a2c28a8a2040860a615985621488592124859418504841450584151041800c02a2228a2228b0c8a23212880832439a6167147924268860aa280b015e08c04a2020c90e69859c51e4909a2180a8a0ac0578030a8409210486611a8862114845111044424930cca222290c2508c2221c421686164865212454a6148841810c210b430b243290922a530a44204006015191451114584451191025101921cd30b38a3c9213443045016540ab0460409440648734c2ce28f2484d10c014159502ac018248a4908243308a422088d443108a2221228421854844a619186111044444310,0x10c0830324089028a0a8832a0c282c209083220ad21819204481189614161048419105692584242890a2a2c888a22430b0a2b088aa18106065414505441488614161048419105690a2a4c3230b08a422c88a310c2420a08a21214485151644451121858515844550c083032a0a282a20a4230a0b082420c882b48515261918584521164451886121014242890a2a2c8890c2c28ac222a00a06614585a212886121448625194852510d4833c644e24d30a2c81d01424c4501000bf1430330a2c2d109443090a243128ca4292886922584946612884521448652119,0x30c2a10b0a2408c823230c843c08911445548508595150459e846a148841812030c2a10b0a2408c823230c843c089084a16185421284561120464619086811904478020]
private theorem c5_ok1 : verifyRange 24 280 c5_gt 29 c5_s1 = true := by decide +kernel
private def c5_s2 : List Nat := [0x222564866118886211244468432c44ac48c2233108c23108a2222c08c0865889589184466211846211444458018,0x5442c90ca42308c222290cc22a88a22224a8865211844521984551144444801032432908c22a88d442290cc2224aac90e22679852071a590a2248a0ae3001840658220aac90e22679852071a590a2248a02e302184065802028805519145211114621194461111d,0x4b022c0c90244889030a0c883020a082bc258512105442258586121215565124c83d038d44c2c9285187101003080cf1481559449320f40e35130b24a1061c50400c2033c420,0x1061a4845214146911144585121449111234c24c2b10a442c90b222944309085042069851615886921048462124861210500540134f1cb24a308391106583093495500d31010d30a2c2b10d2420908c42490c2420a4a028068279639489c61022c32aa269061018e929492184841490434c28b0ac434908242310924309080822a001a78e59251841c8883281849a4b2a069a9210485481248612162044810531031a0a88248893030c0c902a40c882b41485851921664589149111124114908242a409243090b1022408288006985161588692104846212486121012501413403cb1ca44e308114196553483080c70c43490c882490c242d2082820a220634151044112606181920548191056829090a3242ca0b0829222222020621a4864412486121690414105494a490c24202480065151468111046161818455015134f2c930a1c83811060120c2030c1140ca2a28d022208c2c30308aa02a269e59261439070020c0a418406186515146161818454014,0x2079a70c61459048e888286102001ae94846118a8611119,0x26119468514145a1128445115947a119444590a0c883290c243cc0b2820a0d082bca6041419106521e60594185054415e28c34288823d08c28a242985a215887885a21588585141811014c2d10ac43c42d10ac42c28a040080cb842e08280984651a1450516844a111445651e84651115,0x9a401e88e72069859449020ca062aca84081be594595145469110446561918404a308843428a8a2208f422508b0224088b38852214a617885a21a21622194861450a0850a308843428a8a2208f422508b0224088ab8852214a617885a21a2162219486145060842a28c30bd089422c0890222a08a2445a187a21688561194846110d0c00b28b2a28a8d222088cac323080a86556851a1658456191865251d,0xcc2110f042b30a4c3510c443410b04224ea056614986a218884221aa062811654403308443c10acc2930d443110d042c1088b821a0858211506a2159046414906141050459010,0x298496199462514844051404459242c28ab30a4c231092432b0ac422908302289216145598526118849219585621148408014,0x892c4aaa30cc232088d2a4908b149196048819205841264564119054411105681141323248a9232c0c902c20ac82320a882220aca56198445118445061648651111,0x2961258415140466614945951484448b10c443108a422430c842308c022808870220a584961054501199852516545211112c42910c42290890c32108c23008a0221ca5849614046661494595148444401000c2b10c843108c08a310cd23008872961258595105460859985251684444310,0x58562168469118186421484551106410a84294c2128c4a30a882a29088b0a08058562168469118186421484551105428a0b0ac43488aa23030c842908832085a11616128456611985a51814424204,0x9184a214484251584616118458118044490c2c08a530c2c20a8a90ad30ac22c0887062014861219a45a114445291884454888c302a409283020a4234a0c282c208082bc925644591846114045595948444414,0x528d0a32c0ca82a28c302aa0d083220af28515146581950684106064415e4b2b2828c43028a422a4aaa221412e2cb80a55a1164460659544a11195924d454638f1cc34a2c9211401083105000fb0461649351518e3c730d28b2484500020c414103ec018,0x14b092c20a8a022b30c4a2ca8b4221ca5849614045661894595168443800c4b0a022d2c2528a823022b4a34a8c822343062845a5841518215661198625165443820c,0x2ca26922a8e7a059c49869442e10c2881820020685966918a466a108847565134554873d02ce30d24a20508610304003fc51c5944d54911cf40b38c349288046142103000f7047165135524473d02ce30d24a2001850840c103dc01c,0x2a9a48a83a071a61651279032c10a206080083a26524840112584a51804475551244341338f28d2cc24720658510204003cd4a2c08a530ca42b088c221aaa892280699c7946966123903022881000778218aa892280699c794696612390300288102077801818e2045058462126160215846411120935514042ce1c848f30d24a5011850035d603ac1100935514042ce1c848f30d24a5001850435d603ac01004c2230b122248ac22288a423288822212984698189041119606081020464141057902282c231091224c2c042b08c8222208402611185891124561114452119444111094c234c0a482088cb030408102320a082b4261604505846211246021584641111002041c,0x1308c42110c423010d4a2d08d2230888506210885a118846021a946911844428008,0x9985a510944451198616151452111a290b4a2cac2310b243242c28a930ac42290850430094445182166611986161694468518,0x1a65849512589859211446461a48458ccac32b4228cc3230892aa22c8420c08a1995865684519864611255445908408014,0x1242d288222b3094a2508c22224218625111454112986861a1452110e10c3128a822530d0c3428a4221c006286121862511146145298685148443850c0840490b4a2088acc2528942308888a86129444515044a61218685118443943094a2a0894c2430d0a230887001811454112984861a1446110e1941034d038a34c2c948844f1c50815c0595045c10c1941034d038a34c2c948844f1c50805c1595045c00c08308c29242088acc25289423088888a20a1066118844211144694185044415e4c231088422288d2830a08882bcaae2085851566169441112944a1184444431032c20b0cb230b08b22c8892223222832092671449a59842278e1062aa080bac089892169441115984a5128461111114c252888a2a08b4c2430d0a2908871085198696114860852515661488652106043053094a2228a822d3090c3428a4221a4214661a5845218214945598522194840853094a2a08b4c2430d0a2908868018288092169441115984a512846111115083308c4221088a234a0c282220ad2121160464198162215906441565105864d210e2873493112c854f0c25c5040043c7545561420cc231088422288d2830a08882b2851566169441112944a118444443100860cb082c32c8c2c22c8b2224888ca832682472251a616490788386284a8200216851596196461610585191244464418,0x9a281e90c71a59261440ea0428818200236a5861614946461118625119,0x286169459510445a6141846118444680c2c88a290ca42b2894230c287054161041811206541910444186057850c0c61430b4a2ca88222d30a0c2308c22232a505841910661104441819504441860579022b4c2d28b2a2088a0c2308c2223220c286566865a18a4565192844a11d,0x2ac35088423488c0cb2c88a223c86144a19a462916845511a4446861c,0x2a256496525518506178861651896521223342948c4a2acacca23ca88662194852919245491148661148462110a1070720,0x9985921984491181846214846111044449330b243308922308894422c8c42234b082661648661124460611885211844411111,0x2c42310c522948c4232108d22308a42214811562118864218a462119a446914844284084ac3308ac22288c0c2830ca2232588529188464211a4461148454110a0c42a48c222d309243248ac22c88a2220420416214a4621190846911845211504424318,0x6158846218a45291884642118452110e4523108a90b2108c22908870018018562118864218a46211811669148443850c]
private theorem c5_ok2 : verifyRange 24 280 c5_gt 50 c5_s2 = true := by decide +kernel
private def c5_s3 : List Nat := [0xb229a890ea9e49671869481012e28620c08009b9a6585965252586a1184442111d5914d44951cf24b38c34a40804214310600133047164535125473c92ce30d2902000850c418104cc01c,0x512cd2b32ac923012a52aac8912195825409508441112186211844468620,0x130ac43348cc223088c43010c5222cb2eaa6922a2069c79661448a09038c20018409f8228b2eaa6922a2069c79661448a01038c20218409f8028451426158866918a466118114621808458614,0x66169458510445961294661184447933088c2228a82233090c2c28ac222c42169451985961148608525156615886521060450842d28a330b2c2290c10a4a2acc2b10ca420400a08381985a5161441116584a5198461111d3083308c4221088a234a0c282220af261161062110844511a506141110579082a20b330ca2a330c4229088506612884921048612186456118844411120cc251092430c8c242b08c42220889002018404b832e2145198596169458510444a5198461111d14712908243b28d2c30b082c3090cca29288d216519858510446611844474f1c,0x44c2d109443490b423088d2c290887249591564616484611544556165442820c,0x10b2b2aa22ab123332a4cac2acb224444859914245621164615145447975154d64881d03ce44d2cc2890860450c40014b047175154d64881d03ce44d2cc2890860050c40414b0070220,0x11616944a510944451998616161446111a5d55944914d038d3cb30a2460c81c5084040053c3185d55944914d038d3cb30a2460881c50c4040053c218,0xd288222b3094a2508c222346944a515984a118444682180222b3094a2508c2223442aa2098c91859c6944a278a188384080bac0a9863042aa2098c91859c6944a278a108386080bac0a9843028c21455985a5104460852944a1184446841842ca088c22a508c2223470c196185841619645191215485124d044e34c2ca24f0c61c4142581001470c80cb0c2c20b0cb228c890aa42892682271a61651278430e20a1ac0800a3996105861619645191210881551049320630e34b28944f5d61051c3081001434b0a3228222b3094a30888caaa2092640c61c69651289e1ac20a38408009d8630aa882499031871a5944a2784b0828e1820027610c296121861219645491858416146451111e10c3090a923242c2c28c8a2223c00e06114444141a104481850644111051815e50710908223222acc2328c2222aa2a42098a61692269c49431e0883ac0061025e08a28a908262985a489a71250c78020eb02184097802828c196185161610586591464484620,0x2691e8a040e71a616512a2a288306102002ae698412198866116446121164c548844f50e28c34b40724358611509704004ac31434c2090cc43308b2230908aa62a44227a871461a5a039212c308a86b820025616166216446121150850090cc43308b2230908b26910788a0a71461689a80e486b2e32a1020024e18a26910788a0a71461689a80e484b2e32a1820024e10a2485e18412184849916445845110243310cc22c88c2422c825611592151610614645611438314412b08ac90a8b0830a322b08a1410a211586144858644191990524155544041430c223088a30c2b08a328f022346515911845604519861211210610a2b4c2090cc22c88c10b310c2422a30a252566466414904191514d244f21050e28c34b1c90c5546102040048c3504d244f21050e28c34b1c9085546103040048c2504d4083294cb0c8c92224890a691e82239071a5985121a820a30408008d86409a47a088e41c696614484a0828c182002361101065199619192444911d4904cf44734b38930a0481060050c2047c11c4904cf44734b38930a0081060450c2047c01c,0x16189441514046651954455168458110a310a022c2c252892a2c08c8230228c22a0889081069864211846211a446111188629115,0x6514946511688652158469111444190c2ca42328ca22d10cca29288a220c18221259186691184681129852911924a30c0a882308d223088c902ca0c882bc925618568866519444595584414118,0x22c2d10944349094c30908ca2b088521856886921298612119456110a1c21242c88a8b0b443490ac22530944309085061065851618a461614a45651194454b08d223288cb02d208b030c09482c20af16119446581a4461816904a415e4a4a5309442408c242328ac2214298486124846118844511618525148469110e14c24309242308c422c30a4a2908d2221c0060e1032e04b884965119605a4161046110605792cac88a8b0a8a2b08892b1108d0cb8aae0585a58616141866911846291584445540f4d414420d38b28c2524415820c7180058c1105503d350510834e2ca3094910160831c604163004041432c28b0c5230b0a522b288ca22aaa098a11e91641c6a86144a220ebac18c080081a5854584a21a48612119456110928a2b0882232c089028a0b082ca0c283020a082bc961441129859615846411195454d23c650c2d038d4482890811c40d60015f0461515348f19430b40e35120a242007103581057c01818204309242b088c22288b4c3108a42348887248521849215844611698621148469110e043124290c2490ac22308b4c3108a423488870018961688529454519045a611d22a230882234c0cb02c40c902240af14550615a618484121861604541141411c22a230882234c0cb02c40c902240af14550615a618484121861604541140401c1c20cb0aca32c2c2c29488ca22aaa098478a91641c6985284a220eb06302001fe849658528848118484651584424b08cb02d20c483488c302520b082820af261158445118505141e106181810504162056955c0b0b348c822208c243148ac22225844511220614145058412106611a506041410568d3082422a8b0a32a8c2a28a8c8a22288082205844511220614145058412106611a506041410568d3082422a0b0832a0c2828a0c8822208280209614a515145a618484748a88c22088d3032c0b1032408902b40615a618484121861604541141411c22a230882234c0cb02c40c902240ad01856986121048618581150450100707081050214,0xa2291e3a681869259441c284a8c1880800b38661694695125441116484a519846111124cc3108882233090c2928b422c088726618844661218525168458110e00302100cc2d28d2a24a88222c9094a3308c2222261066118844211044694195044415e4a82c20c883308c422088d282220af26111855205844560164056965c1971022b242d28d2a24a88222528cc230888886208515181911619159046415508a2c88b0232c08c822c0c302b20c882b41986a21694495198441116484a514846111120960228b222c08cb023208b030c0ac83220ac84516446581604618159046415a4cc3430b4225088822430b4a2908b0221c99868616844a112185a5148458110e0030258220a330b4a33088222c9094a308888a89acaa090871679a61489240c3862ae1020021e989591111158118604641590c404580c8a488cc2b08aa2432c8b2223232a0aa8a586561464646111861911d,0xd308c43508c422108a023408c02312887114594850512516045388561118445850c,0xe61814627585450516844784eaa92b2a2d08a822a8c2ccac30a1410e09d55256545a115045518599586141811c,0x9e56395698469158478119a4478830cc42310c90a242ca4302287063841866211886485121652181142821c,0x94964619a44611e044e614a447924ac30ad18ccc3290832ab10830238925618568c6661948419558840801c]
private theorem c5_ok3 : verifyRange 24 280 c5_gt 78 c5_s3 = true := by decide +kernel
private def c5_s4 : List Nat := [0x19a1168669196846915944651222d0b4b0cac22309423348c522d088d2ca908a6a0c51e71a61691280620a3ae102002f618c2ca908a6a0c51e71a61691280420a3ae182002f610c0c4066845a19a465a11a45651194484530d0c22908822710ca42328b42224a1845211044e21948465168444801014c34308a42d08c28ad309c43290890a204a464459685651194485655350621128f38d30b4894075c4143081001772d0a508cc2b08acd22d08c242323100e409a16861648452194846516844494c2c90ad28a2a2530c2223c51541854185a21948644511161850e0c70a2a830a830b443290c88a222c30a1410e0e20b2a4268a421c51ea1a6164a008c38ab861000b98220b2a4268a421c51ea1a6164a000c38ab861020b9802086159a19a465a11685291194484b429422208cd22d08c22a34b2a88898c51c790698a169204862ae3840800b78630b2a88898c51c790698a169204842ae3860800b784309a1592120461259484651684444b4294232088823348b42308a8d2211484451195045416104881910444186057831844229088a232a08a82420910322088830c0af04309215a514544a618484748888302308b303440c902a40c302bc06150616886521911444586143431c22220c08c22cc0d103240a9030c0af01854185a21948644511161850908707101880420,0x2a4a4b0c8c30a8a0a24888aa2c888f206186451915245a111244a11a44491184444801c,0x1a61a58562164841215846121184448890cb02c40cc43290c2422408c82c20af062598851219606481848448161057945c1c40d30d2c2b10b242090ac230908c222292150619886521148584518862510e55648445050334b4ce3cc2890481c65c5002060c10c55648445050334b4ce3cc2890081c65c5042060c00c2c42c90ac224a2c242308888861a08441161852519844611484458430d042c30a4a33088c229088b002892150619884621948612512158450d1c4031024c3310a44349092432908a433288c42328c4a21c98852212486521161462119462510e0031042c08ad30d2c2b108242530c242222882caa82248a06a671e59851240e30ab861020026e9216961048599584846111159551244440d4ce3cb30a2481c6143081000f31c40810,0x66845a19a452919685911244489342b243228c92b290b4a24888d24856985a114444a11864458242888a830cc42310c90a322c88a1c18a048511150619884621921464591142821414606205d649354850b40f38d30a2511441870c204005dc520,0x4a859218946265549492199452511e4cc22309442a909122248c4c2d10d4232888526a148862414a848819104441222c2041c,0x2565495419152444658646491265975544932503ce34c2d12880461c51000c2063c1245975544932503ce34c2d12880061c51010c2063c024,0x52c30b0c8c2a30cb230c8a3223ca5861619185461964619146447961c2145524d140e30d2c928f1c11841400c25d6064c11c2145524d140e30d2c928f1c01841410c25d6064c01c52c30b0a323230a8c30c88f2aa1092298e71a616520792b8830ab0610200316b8e2aa1092298e71a616520792b0830ab8610200316b0e2a38a58656191844619646191464485521449341138d30b2893c3187105096040061c32052c32b0c8c2230cb230c8a32242a90a249a089c69859449e10c388286b020030ea58656191851911186591864484220,0x135103d221138b34c24a155107181003081975133d021214e34b30a4495845461c30810017f52c30b0a4a3230a8c31288aa8282995165a5864618494161215134123d120e34b30a2431471060810016b0c8144d048f44838d2cc2890851c418304005ac220,0x2496125a1544154a45111884488530c8c289088a2110c242ca88aa2c28c8a2040902495125615509860559184621848408020,0x2125a184461248552188964616484521225d55944d244840f38c34b2890c7182144040067c3205d55944d244840f38c34b289087183144040067c220,0x70c323094a2a089242d28c8230a88b2045e18492129454116946411854458414,0x4d42d10c722308ca22088c44234925556118450115656085a48458518,0x3122048d1030c8c122440b2824a0ad2aa2c9a292079871669448e40a308b86102002262ac1891024688186460912205941250565320c4830b2a7421109126050906201464689194057955124535d03c738c2cd2882560c4185081001ab0d7155124535d03c738c2cd2882560841850c1001ab09717205544d149620f40c38b34a1c90d7146102040069c3205544d149620f40c38b34a1c9097146103040069c220444ac48d10304881222409282b2aac2a218885251848412189447544934415503ce34b30a2472005861050c2041c442c442110c12a242c242090828238a249a202a81e71a5985123900ac3082861020e22162210886095121612104840401c,0x4585621948691169861214485611944429242a2c2b10ca42b08b4c3090a243488850a1044969618586651194612581850611d,0x91849515044a518545151184459042a10a2a2b08a330a2c3490aa430b08c43290870628461608515161a10945a11604618528460111e1c51042a10a2a2b08a330a2c3490aa430b08c432908504281494461a5468518544051215954914d420f2ce34c2894031051c6081001b30c8165524535083cb38d30a25008414718304006cc220,0x14c8b12304881232a08282bc6244091a64609195041415e0970c48ca820a0d322048af09610585921948649552569610e0d704b082c2c90ca4324aa92b4b08504b8aae21650196091024654105057935c204a312c2a302880a242aa84a488a99e71a616520408b8e32c1840800a1854590860950516161818406115148155094911133ce34c2ca4081571c6583081001430a8b210c12a0a2c2c303080c22221026a2a89291079a71851680232c3801842880db82409a8aa24a441e69c6145a000cb0e08610a2036e010105529565911646091254d54944493ce34b30a40320708604014406bc3244d54944493ce34b30a4022070c604014406bc224,0x2342d28a2a2888b242528c2a30888f2861884581110448618486451a84459242a28a42284c2b10890b0a2c08a310c2421410a08384685a5145451116484a5185461111d4c23108a422088cd034a08a82220af20456485a514545111294615184447451c,0x1a614585921448625185861214944788b0b242890c4a30b0c2429288f083869851614486045298616184847881c488ad30a2c304ac2c23c58e2a258494a6115842258586121255955114d22503cd38c2ca147188103081001bf1491655445348940f34e30b2841c62050c204006fc424,0x1a614584121298696125861211222c209094c34b092c309089042069841218114a61a58496184844881048aad30c08b4b092c224508012181969612586121123c40528a0a2288b4a328892a4aa84a689c79a61652029022c18408038c0e18a4829450511445a5194449544d255140e3cd28c2c9048007185103081bb0491255425344e3cd30b2901081560c20401c6070cd2894a2828ca224a928aa689271e69851680809028018438c0d78248212289a4aa281c79a51859201008e30a2061037601226111846211144694185054415a5544d259124e3cd30b2902075c61440c2040068c7584c22308c422288d2830a0a882b2aa89a4b2249c79a61652040cb8e2881840800d1a6111846211144694185054415919605288a230c2c28ad28ca224a4121eaa89264a27186a059442c28838c18408007385118596105944494f24,0x9a488c7a0718696512390aa82881840800e38a6141845216986521194d24463d038c34b2891472141030810019b1460530a0c2290b4c32908ca292099e69c49851608c40038610a202b608c2692231e81c61a594488390a0a1840800cd9a61298506194846524d13d018e30d2c92840472050030811f04604184524133cd38930a2c01880470c2144056c018]
private theorem c5_ok4 : verifyRange 24 280 c5_gt 95 c5_s4 = true := by decide +kernel
private def c5_s5 : List Nat := [0x81092279469649c60c18408098e2880e5a881090c894696792718106b8202638a22ca80c61846481150644186065415e4c0ac20c40aa82ac82220c402b4b2e260561062055415641110620156557085c22cb220a8831328c22240ca82bc82e10612484511861465441221118a34f2ce24c0930c7040144595015d31851048844628d3cb3893021c34c1005116540571c61421241118a34f2cc24e0850c40404c7595017c51850849044628d3cb3093821031410131d65405f1060308aa22288c222cc0c302840a88611544451184459818605081510cc2a10c30b2a2acc2210848c1052040690479649a89c60ca0202caa638a201ce5984661290442195054410d2c428c0e103040c202cc0c302840aa02280ab3085148608542145052886521151430b308cc252088432a0a8821a5845181c20608184059818605081540450156610a290c10a8428a0a510ca42225984a41108654151043440c1302308a822208c30324089032a0ab06612906185598442195043483091a24888a230c28a0b0828c8c1850861a58514421092821292cd4b1528c2b08a909261a185621e48412118859212486121027242090a902c909243090b102240830c004986861588792104846216484921848404310f243220b242490c242d208a820c12959212486121012800330c8c3410a843138c2e21a8a011e902406698714496a8eb0032898a201be4616085a184621e4841212486121050430330c8c3410a843138c2e21a8a011e900406698714496a8eb0232898a201be4616085a184621e4841212486121010cc3230c4e30b88680181986461a08542189c6171094504823c834c38a24b047193005103038c1080cc3230d042a10c4e30b884a282411e41a61c51258038c982288181c6198646189c6171090021120,0x39c79a3104945988a42020061202839e8105a919245581860514352c8c23239e71a310512598188102020281b618c0e79c68c41449660420608080a06d843094966a518161051d,0x3452c430718828908f0ce040029d2908c230888886a5918624515,0x9586611858416161849214846111124ac21288ac30b0b242490a42224a446215498422188461110e0c40210,0x9619086451114426588460111e5975154c744e3d03123492ca2011841400c2076c11c5975154c744e3d03123492ca2001841410c2076c01c,0xa328aa3108c2228888f22652184521111656155849211a088a930d442308930a290b1224488502301115261a884611261452162448910a006021c,0x998462148859211986221884521184444965444d245440f38d2cc2892070c6157081001e30c413308c42910b242330c443108a42308888aca889a48a881e71a59851240e10c2ae182003c6998522119862218845211844444210,0x110c842a108c2320894c3108a8222c461656185859216214a2188861210484080142c23208d48a510c4a2128c422a088908289084651094666585947552144d21cf34e40c2d124a0c5102586040079c31c5485134873cd39030b4492821440d6181001e708713328cca4b2c2ca8b2b24b102d20a4219442518596495118479510850748d3ce25030b4ca4450c2197581001df0c71510850748d3ce25030b4ca445083197581001df08711288422128a8a3108c822a0888a48545165618585a21648492188842218484121060442d488c2320888c2448c4222a08822510844251514621190454111140a2828d3028c0a482b28c102840d482420ad04610884a9118464111246211150040520,0xa5861614185a212885921888422184841210252c30b09442090c442110c242a40a1020c96561610485245888422184841880458014b0c2c2830b442510b2431108443090824202a5850616884221648412151062218484841110418022d2c30b09442110b243110c242090808c0085842215505061888612125065415104192cac2c2090a48b11084430908090000a556159644951885609129469511d,0x1a610985961058682190862618586211484448322928a2a2c4c30b08912206995965a58656168859218996165288492121,0x16460658a549918244982b0c2c2290c12a84ac48b3308cc20c0920561858452182550958916661198408024,0x4842a10c5223088422230c4223c90854218a4461111862111e1071350655044f34e2922cc247048017583085101f70471350655044f34e2922cc247008057583085101f70070308842353288c31088f29612584455821666185845211614714b092c222ac10b330c2c229089083870e26515846251094621108446544d519140f38d48a30b2412075801440c207cc1184ca2b08c4a2128c4221088ca89aa32281e71a91461648040eb022881840f9a651584625109462110844640185544d14903ce34c2ca2481871440c204007bc8185535104913cd38b30a2471880c214404007bc718,0x4c81d245034c2cf38a2440c254650504007ed332c8cb4cab42aa0ac0ca8328c2a3a9909223a069879671448c22a184a0a0800f5a5214646651194585118841918145051191071332d0cb4cab22a28aa82b032a0ca4298e92042269671879448a1a8204a8c0800f5a665a654495819506548946151d12a2cc08303240a10232882a30c0d4828a0ad12559984251114665581549211124ab330cc22108ccab02a8688381886121864665159454510646051414454320,0x29a61651038c7122069a41027a2803fe4a44611a44451129848618184349488c2340894c2430c8c222a985961688592158455110132c2d10b242b08aa2202518505115,0x8554a1154455258a445111e4b22248b5031408502440c423040a102c20ad25916a062810a04881884608142058415a016041c2c42110a242888aac3230c242108c22222488491184966a1908561119,0x4a951958586a112846215a044782c2c08ac308c4332ac28b130c8c20c08e058581158611886655851626191840801c,0x1261158516124841216984a6195869211e5974d551244740f38d30a2c92011441800c2082c11c5974d551244740f38d30a2c92001441810c2082c01c,0x88866618985261088621180446955161924503ce31334b24a2011d70051030820f0461110ccc3130a4c2110c4230088caaa2c3248a079c6266964944003ae08a2061041e888666189852610886211804464018,0x2f430508f43350ca43a08c8231088917a1828652158466a1d046411884448010,0x4a4a92aaac2c088a4b3288f086124865215845265888452154445811c10c2490ca42b08a4cb1108a42a888b0038909686188454118a452910844652928a4a92ab022252cca23c21849219484521499622154445811c10c2490ca42290a4cb110aa222c00e06618445111825484568842492aa8ab428b022252cca23c15848612484521499622154445811c0ac24309242290a4cb110aa222c00e1221524461566164456846011111020218,0x910a042908aa22888ac22308ca230888b11854885021184521154461114445611944458114230a910a042308a422a88c222888ac232888b00286895225058692198465111d5945534913c734e3102ca2480c61421010021b0c7165154d244f1cd38c40b2892021850c4040086c21c,0x949452549555618585811994488b30a442a908a434a892a32a8aaa2c28a8a222885064059852215484521a50494195055416105441110438220,0x50a3228b223328a8a2488aa222888d2451544642599445111a3c6084882cb48ac32304892aab2898c82249a718796524390b8a20200610446465685191454516446651144464624]
private theorem c5_ok5 : verifyRange 24 280 c5_gt 115 c5_s5 = true := by decide +kernel
private def c5_s6 : List Nat := [0x2c3210cc224888f1185a1854616485521998646114845851c02c3210cc224888ea82268a479c81a61651238640a304b2a0801138638a089a291e72069859448e11028c1aca820044e10e28616486661918546154845211148420b0cc22c8892223c9084161984591124447821c50c2a309103230aa42290c9022408aa89882a272079a61651291038cb2a18408010f8e28a185461220646154845219204481151841430b243330c8c2a30aa422908881619086611644478551344438f1cc34b40a252203546081017582230c70551344438f1cc34b40a2522025460c1017582230870a30aa43330c8c2290b082a208aa898a22272079a61651291038caac18408010f8c285185521998646114858415104548c8a302a40cb230c88aa3080a202b48289ac88871e5a451a498290a8e32e18408010baab04645181520659186445518405101592883212ccc32308a422a80a1185a18546164855219986461148444710,0xa80469c59e41448e60c188a240809a21159151a205841260648112064411105488a8d102c20930324089032208882a4b282881610444145449819206441523854153543cb2421c830a4865c31160404d1085d7503854153543cb2421c830a4865831170404d1085d6500d408a8d3224c8c3230a8a402880aaa99126461918545201440554220b24a4c0c903220a49c9084869114445a21584491184442521500cd3cb28824e1cc0861140404d1595084c890d102c2093032408903220888292a20584126064811206441110524230c90ac9092221a184066159446519144451918611115228a430d0a24c288a21ca61614529848614885121060430d10c442490a4c2c3090c2910a2420288849214485261618486148861411104183000cca9129222888a4ca3212281a70c29050e49661e182200aa89a4103823012281a70c29050e49661e180202aa89a410380308485121650644111046219484981450514890b2832208882310ca424c0a2828a84869114445a21584491184442431442434889222888b442b08c2221219856511946451918611115,0xa4b4b092c2d30c842b08c2228888d044596155859116251804458518,0x896125185622594569912646491225d65544884d044e3cd2ca3091471840c204008cc520,0x65591845510546411698465195446922ac30b022a08a310aa420c08c245586160454114621548408018,0x130a443490ac231088422d30c8c3308c222146984261a4862115116461844428508,0x42caa32a42b2c8b42b0c891223cb289aa28e89e7186a091459240c0ae10818011f8238b289aa28e89e7186a091459240c02e10818211f8038a18542191456118445951984651115,0x8896861418592194845219984861248479330a4c2c909322b08c4c3290c32210889261549856118846261948421112344061c,0xa186911298506124845110a508b222acc3242928a422ac42310d24204004286141869118514a6124845110a1021528b2a2d089423230c2a24888c9221448694195045419886221a1064415a5085924504c630d2cf2893825451035c7040091d5582442890d2832a08a83310c443420c882b2a10b248a098c61a59e51270438a206baa080123a621488694195045418885121a1056475842a2888c303240b283308d3024a0d083220af1855a185061a444511298424851140248634c2932cf24e583045100547090c10821445009218d30a4cb3c93960c01440551c24300203580861528b2a2d089423230c2a24888caa516844a119186151244469298d0c3488cc62530a0c228884a861a44663129850611444253186ac32b0ca43230c242988ac220888b21619a4529168465118a44a1148475111444395146ac32b0ca43230c242988ac220888aa1619a4529168465118a44a114847511144439ab0cac3230ca42b08c24298882222a38a2a5165464618544911193460a32b2aa8aa94cb0aad0ab02a90a5619184461548561104445835114c819030d28b48f24e1415470840175823704512b0c8c2230ca42a9082222c868652144851a1988462195447940d14c61c53103ce34a2d22485570845810023b5c7140d14c61c53103ce34a2d22485560845c10023b58715140d445318520c40a34b3c948e1c15421005d608cc1141c5035114c819030d28b48f24e1405470840575823700510b0c442910cd22d08a423288c5229488a221a948512146451a1988699195445511e0b03420cc8aa90b482520a882b49186121958446154855915844111160561230c2432b088c2a90a922b0882222c02c2c38948512146451a1988699195445511d4ac323088c3290aa420888b218561164455986121485491558841210604510c2b08b222acc3090a42a48aac4209081002862151a194851214644551988462195447451c54310b0c442910cd22d08a423288c5229488a221a46565550556a512845911854464620,0x33903cb30620a2473514c4141002512092d2b0c323308ac22888b32308886a861988631164449218484a11444428242d0c3310c243188b2224909422888850210d1866216544a21888535185458511550c3310c622c8892430909422888850485a1866218486311644492128451110a0420cc8c90224893028c089028a98a08d19345651114661186858a1228445130d443110a523308c4231909443b08a422044d86261988636121849214a4725189441940068c2510c4430a890a2230b0a290884222a4d866218d848612485291c94625106108b310c5224308c42490e4a31288304088986a214a4661188463212887611484404210d1032a09083210c2828a0a882910ab1445948612149052016884a218805354004c51130d442510c442948cc23108c643b08a422028883461288662165462214d46151614455268aca2228cc230d0b142450889418620448166444914606481454ac30c8ac22888b32308886a1259185921999512519,0x4308a23330c0c2c90c7229c8d2222c46148614e46911144666181859218e4458614,0x126515859212485a5129461519444782b0a4424908ca30a89022346986221925452158455110e24aa910ab0ac10ca22246585621488442155458511146151454485191440811032c2b10a442210aa82c2088830a0a282420c8820c008081818c054558464958615a21288651112106051c,0xa49524584841214846565a445511225975544c849044f38d2ca3091c11851000c2095c1205975544c849044f38d2ca3091c01851010c2095c020,0x22559a962a50895991a244891265d655348951044f34e30a2c52071840c2040096c524,0x84455219a462914a441112259550949344e34c2d028f2051875c40c2040097c52059550949344e34c2d028f2041875c50c2040097c420128aa90c22304acd224451009054a46111a456291044488c2034a252888a302ac8a24aa2caa291299c6985a051e30e40610200a204263122161918662188857118c4561114447844098830508b030c0c102840b082bca8e2161918662188857118c45611144474d24,0x9c894234888222c90cf23088c2c21c79864618544151e144e619114882b0a323230c322808c28a3431004183986921948512185441511144461848488d0c,0x9e96925949452529869613885a618585e21265d65535124493903cd30b283207146102040099c3245d65535124493903cd30b282207146103040099c224,0x3422508822300ac2224cbaca249aa49e59c6988a050840c38a18408012d8848baca2a91299e71a5988a050c40e20a1840801078c484586061908662188857118c44611544478e24,0x34230b0a2c32309422888931a1185851619184a11444498424430b0b0a2c32309422888930e48861616145864612845111261890d30c8c2d10b242b18c262530c2428908d1a61918563184c4a6184851211a1061424]
private theorem c5_ok6 : verifyRange 24 280 c5_gt 138 c5_s6 = true := by decide +kernel
private def c5_s7 : List Nat := [0x129aaa248a059c69851e40e30610200a22eb04e668465119a462914a44511250c43420cc43090b482520c882a20ad2aa26b248a049a71661e51028e32e206102004de2ac0621a1066218485a412906441510565551359245024d38b30f2881071971430810026f0c43420cc43090b482520c882a20ac88b04121a1194466918a45291144494d20c3228c8c122520a882b4a2ab2692281c69e59461229038c22e0801841358ab06906191464609129054415951559349140e34f2ca3091081c61570400c209acd20c3228c8c122520a882b222c264509151052846151444489455359148834e3cb40a3091461d7101003082531481455359148834e3cb40a3091061d7141003082531080520d083222c323048a882b242c246594462914a445112550909b0b422508c6c3230e2a30a8a22244488684198862214484d81150644111057862026c2d0894231b0c8c38a8c2a288890a18546165119a4494a2426a2d089423a30c8c31a8c2a288891122115068419886221350644111051215e18809a8b422508e8c3230c6a30a8a2224286552919446291144494c24,0x92202079c99869649409038caa828818413b9a2184866618985261048405245440f4ce00d30b24a2011c65951440c2098c310d103310a242cc093032408902a2a206621448598126064811205448003443090ccc3130a4c2090808e51614591124460518846461222442890f2830a082831109083220cc42bc48879418504141988622144864415e55714b0c2c3c88822282adcc234921684559866211886245e4864450e0c61242d08ab30cc42310c48bc90c88a1410c02b83100e516145911244605188464612152c30b0f223318dcc2088ca62348103161858661121861214c445119484798b0c2c2430cc23290c2429888a223ca8e0e5161460518846461213080cc0a323048a1224c08902a24985a214885281990624199862618a04241064520543d020d31324e28b0161875570c2144094d60424c2d10a442940cc83120ccc3130c502120828645891520539449118145211212140cc0a323048a1224c08902a290961218985261048405100,0x111503cc34b24a3881871030934810027b5443090ac833308cc28908c830a08311a192844a1660488112059015e4011510c242b20ccc2330a242320c2820a8e8521124461a1d144451644465d08b4234409422888b3032408902280ad068599861215904661a8861410504611d0a422488c343a2888a2c888caa215904941998466188851211906141064c23b088c23108a222740a283220aab61118462114444e814506441551b0a488c343a2888a2c888c8830865519584862610138014a0c4c289092828a0c88222083348194051a192844a122044814405790045283130a2424a0a28322088820a8d4521164471a18684451244464d08d103a40942288893032408902880ad06854486261a50514111041411846a2908b2238d0c342228922232a504941210626188851214506441110419308a282308e4231089a83220a222aa4504611c8462113506441444554642b2238d0c34222892223220c2185998612119851210128010c8a322888cac30888aaa6118859218484461d8866210a490a8a098838c2c30b140c282220a92810a98462164861211187621988425242a282620e30b0c2c5030a088829ca986121118762198842530854c3b108c42c90b082230cc4242088821c3843621648594111866218d0484111043880810c3490e242c68a222490c24222c6051818444981860648112058815a54c2c90c68a422ec433108686202186921c4858d144449218484458c0a30308893030c0c902240b102b4a9859218d14845d886621096242c68a2232429243090888420114531124461a1a2858a161446498892230d0d142c50b0a23240a2191464511195861111546c29b0c8c22308c42c90cc42490a2421c91861218c44a11244511111690ac90d08b3108c4249087048591861218c44a112445111110c411b0a6c32308c42c90cc42490a24212918522184863112844911444448c10c8426c08a42410c3028c0b103240aaa42136045212086181460588192055520846c29b0c8c2310b243310924289084a3614d864611185921448492191044410e30432109b024408a42410c3028c0c902880af24188d85361918446164851212486441110435a42b243422cc42310924212121646184863112845111111021a3088c3290c2429a8c2a23a918791189861218c459112445111124c629b08c42c90ea63310a2421a4d84621648753198851210d4c629b08c42c90ea63310a242124d8462164875319885121094071a3088c3290c2429a8c2a23a4446561844454b14,0xa71669831048e51e184202022804fe60464611514e2cd3062091ca04f0c21004024f0450c08c8c22a29c59a60c41239401e1842028049e6046461150050e08b18c2872483450cf11004008bd3308cc3308c4221210a252519864211938d30b2862481c11440c2002030460e34c2ca189207005103081080c018,0xa618584621a984961058662124841210244ca32898a2208c0ca490c0a23c6002151054491114565112114c30b082c2110d4c33108c42090caa22288122652194921894441181960511d04804cac8aaa22c2c353082c3310924204899486524862511046065814474020,0x42c33088c228b0c523108c022808892621488612169062219485581290484101057821042c33088c228b0c523108c0228088898e519562a1848561154462951e4942508894302880a2d08ca222888b121598462110844a658a44484b0c8a3308a02300aa4c2308c42214108062830e24a128444a181440516846511144454e10,0x830ac42210b2a30a8d2222888d22a522965251496251614605120448811820c2b108842ca8c2a34888a22328a944a59494525494585181448112220c2b108842ca8c2a34888a223200c126564956610586921149696185841211d,0x11611185251908605124461111e4c42b10cb02ca092830a08283220c4430c0a302220af0638458446149464218144911844475308ac232c0b2824a0c2820a0c883108c3028c08882bc45844614944911908605184447421c,0x2121158592106451111642428888ac2c9083222c00a048521146214485845618486198865210e0c50242908a310a242c22b0c2430cc432908504288485121494662526847484c44901cd38a2cc4493c31425950405060a4c31c21311240734e28b31124f0850d6541014182930870110c242890a423208c422a0888a442622071e6948985923822aa0283061051e0880221848512148464118845411114884c440e3cd29130b2470055415060c20a3c890b30a4c2c422a08888020189592524965055196625881485330cc423108cc2c3090c3290aa421421166611884661618486198865210a1420c30832a33090c3310ca421480409a1448525192544511d4c42310a2424a8d0a2c30caa22a8c8a2a2885063898846214484941a105861950454191054410e0871090a322c48a443248d0232088ca622032419e71a8985164903ac12a2a8080145848549160459885521998586194843431842428c8b122910c923408c8223298880c90479c6a261459240ea86b0aa020051648861214645891a04641119090a922c08b310aa43330b0c329084843008861219046415884444420,0x1244f39034c2ca2481074c6143081002970c42c909243288a8c3310c422229114561848468450c242328a4a331293432508f06302286121194525198949a19284782180c428909422908c823110c4222088aa29a429a72021849e59440c382b00aa8184143822818851212845211904622188444111545348534e4043093cb288187016055503082870c4289094224c2c44310888222a00a11815846211444648191054414d2c23108a223240c882a20a6958564849215186621884444610,0xa49592561856254586461858498c289c22e8892224b0c8a2b088c233309124486985851384491125864515844611994489724]
private theorem c5_ok7 : verifyRange 24 280 c5_gt 157 c5_s7 = true := by decide +kernel
private def c5_s8 : List Nat := [0x9646491294585111459815205a41290644191451815e10cac92c8c28c8c922a48d222488ca22c488b2cb84196295948529118449111943230c0cc82320c4828c88922920c882a20af0865649646146448919245491a44491194445411843230c0cc82320c4828c88922920c882a20af0865649646146448919245491a444911944454018,0x5952611885691a84606101862111a24c2d10a442090cca2128a8a3288ca43128b2221c48966614984861808669112449251e0030518,0x13308cc24b0ac22908c2c3108d223088a22214998496158452118586211a446111444428008,0x52524962458644792c28c42888c90ac909243088892ab0c98881e89239859a7149284022ae006105560882ab0c98881e89239859a7149284002ae086105560080838aac98ca0e7a062259a7144a440222e2801841538238aac98ca0e7a062259a7144a440022e28218415380385894921948452158462114845911195954d44113d218e34c24b287203105081002a30c61655351044f48638d3092ca1c80841430400a8c218,0x312c2c2d089422308ac230888d14a19e451911846111d2851111e048a4b08a43242ac8a222ca421c18e02452584521921564511165210a0870418,0x1395185451541861218a4468432b24aa50a322448c122848d2232888a224418c086564954a146448918245091a446511144488218,0x8111045a4190462414905941850578408b482920c923208c4830a0af08b820464111045a41890524165057965544d245021730f38d2ca1491c6103081002b7157165544d245021730f38d2ca1091c6143081002b7117165c232a48ac2430cac5223c6aab289903a059e5189227122ae3080801841598a386aab289903a059e51892271222e30a08018415988386ae12059a4449124962059244651215545932104523ce34c2ca1c9046005103082af048155164c841148f38d30b2872401811440c20abc020,0x414ac8aa22b0c8a322c48c32a30a930525594465188842919244491914488224,0x40c3090a242928b222888c4a23088d2eaa8b248a099e71851a58c19240e10a2020057e18c2eaa8b248a099e71851a58c11240e18a2020057e10c212144859118616145184468e18,0xa212485a116446211484611144446955161924504cf38d30a2c90481d7005103082c304605109242d08b223108a423088a22232aa8b0c92282679c69851648040eb822881841618a212485a11644621148461114444640185955124d044f38d2cc2881891c5103081002bb2061651545341238f30b34a1c62480c21440400aec718,0x186518959255647891a2468111045625904488b22c08a822b0c3230b442b10c32a242101645811504561864616885621865438320,0xb308c42290cc42908b223088a2222ca1164459a0698511162814a061811905696145475134523cb38d30a2501442060c20575800b2c4145475134523cb38d30a2501432061020575800b2c3145342cb088c30c8a223250c8c23088a223a65844618645111928646118445111d,0x1512b4c29309242348c223508a2221c198596188856611646491184621144440820c,0x41852518144a1164462514145a114444394c2c88a4909423330c8a2d08922224206106149460512845911894505168451110d3422908ccc249090a3228b2224888910618145911188625168451110d122a4d2b24b2888a2234b08aa431c7866945a84a2610826384282b801698230b08aa431c7866945a84a2610826384280b821698030a6149219986451684491111103020c,0x1052a14b04a912314aa12b4c8c32244aa564559186561a144a11a44438320,0x40c2830a4a3228c4a22288c228888b2caa832281e92671a616512286390b88102005b618a2caa832281e92671a616512284390b88182005b610a1a25248652158469118845111195954d44503d218e34c2ca247203105081002d70c61655351140f48638d30b2891c80841430400b5c218,0x1052a14ac48c52a94a8c2b0c89326959155861288692198446110a24c323088c2310c42348884430909423288891061488512149448518844911844511119850511844580100c20224,0x1230a8c2890a4a31288c228888b2ca12aa482299e71869458a18e40c12e202005c618a2ca12aa482299e71869458a10e40c1ae202005c610a26251495a056416891881610586449565544c949044f38d30a2c71881440c20400b7c624,0x12659a54a118a55911244488492acc293092c2a10cca212890a3088a2231288f024024956614984961508665109448518445111894478020,0x2095425689122462954a56191265d45952534912cc40e3cd2871832040850400bac3245d45952534912cc40e3cd2871822040c50400bac224,0x20c2328a4a3228c0c3128a2223c41846514946451818625144447841c5d551649141338f34b30a1c32480861440400bbc31c5d551649141338f34b30a1c22480c61440400bbc21c,0x18945256816625881590584151052a5d654a51345240f38d2cc2471881440c20400bcc728,0x2caa89229a079c698516312b9038a206102005ee18845216846621884591184451111959551245340f38d30a2c6149207103081002e7146165544914d03ce34c28b1842481c50c20400b9c418,0x1030a0c2510a442490a0a2c889222888c4a302887126521965251255a118a5591124447800c,0x40c2830a242928c4a2308a22234818506144852518944611444468218530b2309443222b442490cc22308891061448461189451111a5d649444655010f31328e34b2452031c20400bfc3185d649444655010f31328e34b2452021c30400bfc2181440418,0xb2aa248a681e71a61458c4ae40e28818408017bacaa83248a099e71a6145922903ae2061020060628c06211485a119886211644611144446565541924504cf38d30a2c91081d7143081003034c423108a42d08b223290c4230888c8830b2aa0c92282679c6985944903ae28818408017985219884621684621184446565544864504cf38d30b2892051c40c20400b7c5185955121914133ce34c2ca248107143081002df1060818,0xcb2c8a2b08cb4349092423088f216124856511846411a484651254655160446821c,0x818506158859251886651225975124d544840c38f34b2812441871400c20c2c1205975124d544840c38f34b2802441871410c20c2c0205d65124d544840c38f34b2832441871420400c2c3205d65124d544840c38f34b2822441871430400c2c220,0x2125624619546561912a5d651549329134e3d030b1491c81060c20400c3c5285d651549329134e3d030b1091c81460c20400c3c428,0x1090b3224c8c2223c2129a882279a71661490e00a302184a90bac1898038212a268a079c69859490e18c284080a90bac1898638212a268a079c69859490e10c286080a90bac1898438998562189852618885221112544c43d140e34a30b486147583081015203071841330ac43130a4c3110a442224a6a087a089a71459890a30eb0200612a405f6a616661588522189852618884445102544c44503ce34c2ca487185583081015202c72d0a322ccc2930ac42910c4c3110888e205a444911944451924645126048815a348aca2b323488ca23122c28ac489222288ab2ab05a44491194445192464512604881592d222488ca2228c9232289302440ad1a456515991a44651189161456244911144484858424b08aa4c2910c4c3110889e20999562589952658895225251144c93d140e34a30b486147203081016543074cc2930a442c48c4c31109122a48889ea264a222071a52461632a2901840803859e7882661498522162462618884891524444624]
private theorem c5_ok8 : verifyRange 24 280 c5_gt 168 c5_s8 = true := by decide +kernel
private def c5_s9 : List Nat := [0x1245340f38d30b2890142071811440c20c5d330ac43130a4c3110a442020a290071e81869251698c390a0610a22ca85f64985621488584189862212104441053914803c140c3494ca2c65475030851080b3ce0424c2b10a442c20c4c3110908222082a98599856214886261498622101180014910103ce34c2ca2532071941440c25950b1c930a443420c883130c44242088820a8486991d84461148443619184491884468922b08ba309243242c48b3108c428908908306605881a9066418c462118444a41190544408a5028c08903088a223140c303208af16a1198498122064a191861014405555503302c40d483320c623108c2225208c82a27021261488684191062618884841110414b428c8b330a4c2b10a443130c4420240014611884921d186621b486921123944844d03d134c24b2800c51c60570965480a7c31028c23109243a30cc43690d242227289089a07a269849650010a38c0ae1aca9014f946118874619886d21a4844421028c2490c883a30da43490b0822c5186441d186d21a4858411608506a2c243248ec236a2c422b108d1c282486485d1866211886d21111840a309083a30cc42310d8832208b218544152619184d214487461b4865214614282142461a88a77cd458486d45844488e142d0aa309a42490c88ba30da43490889020d186621b4869216906241450458682c243248ec23682c4229108d0c28d186621b4869216906241450454b42e8c2690a283690d242d20c4822c48c35110ef9a0b090da0b08890902870816911244651114649191449812205442488ca2228c9232289302440a8a12584552614886261888404e00,0x103ce34730a24b2061531030810124431b49223a81e71a60e5125903062881020248853618e2079c69839449640c10a20608092214d84380505991924464185050523ce40d1cc2c82891465444430810144c1fb082b0c8c9223a91e81a70e61651048a3041aa222080a260f5a621188592105861214486551a1442431c48f40d38730b28824518309511104051307ad3108c42c9082c3090a2432a0d0821a10e0181420544124454118606441492102a209222a08c303220a4a06189165051515000a0b3232488c830a0a086654645051999619119,0x32c32b0a8c2c90c3428d08ac2908a22224958592186851a11585211444448210,0x4211e47961088669156465111e12c2490a843c0890232b08c23008a0224420e04211e455918217961088669194447881c,0x21a5469566592866a1988489550a25349120e40f34c2c31440971d6181003270c81550a25349120e40f34c2c21440d71d6181003270880352c4ca932c40aad2cccbd02d40a90292a9e10884591c644911e586691644501112434a8d2f12b44acd43310909c481a950a598946259a96525e916a45295242148b123c90a242d48c922a48c44234899526551949055696665e816a05481494428,0xa985a219a46191a1852218a45a51164442c90b1233d0a443108a423c88ca220408a1a618544e115844461084591119,0x34c28b0ac432c88322710a442bc8a52224698516158852210644e215e45291120040a50a0c2490d2a32a8b023490ac224088ca9812205a4148441116204641a5049415e22c2b10cb220c8b4c2910af2222aa6a2090c7086a261679051208eb062801065e0882a9a882431c21a89859e4144803ac18a084197802020c14a14184921a5465516046921584481119,0x392140867911e45291a48659106462110e5242810cf223c8a523c908323108870018a59529559552551645491924484412f2432c8bca2528b4a2128b2a24a88f24a16184061a644611818692148458111a4942030a50b030d242908b0223400c0a38e4850219e447914a462116956921964434320,0xd3290c3028bc22108b422908b2224888f0845e086995498479182443831c,0xe0867911e4519189456256086691225d65524d444840f38d30b24a0c71051820400cec3205d65524d444840f38d30b24a0871051830400cec220,0x108aacc22b09222f08a4224421869215e454918845111e984a611a46121120480430d242bc8a923108a223d3094c2348c2422401006a548965a16586861608496191844611d4b42a5092c3430ca424488923528c8c2a48c4a21c5a568619144411258646119446461c,0x9958455661244799548449814ab30b0a2d0c294ab4c3c30d2421c19202956616145a1852956987861a48428224,0x11222c0c902240b083348a522328c283020af21614485851214561160462251d0caac22a4c3230ac42310ca8b022acc20c21949254986561158516124841216984a61a4845411c0caac22a4c3230ac42310ca8b022acc20421949254986561158516124841216984a61a4845401c,0x12c2c3090c28309242c90c4a2928891495258616121458118894a61a54468310,0x51946259095991524626588161052259754845349440f38d30b2891461c11000c20d3c12059754845349440f38d30b2891461c01010c20d3c020,0x48cb112c24b2a8a8a222894c28a88f186552861918886521a84621184446821c,0xb32cc4a2c8c922248d0a2b28a0a23cb2a9a4a1088e71e81869651208cb862881001ab8238b2a9a4a1088e71e81869651200cb862881021ab8038665489599862614984221894458110a823442cc2310888222412460514a048819206251a144a8152066415e0440248c0a29409103240c4a34289502a40cc82bc008082828e2565a495125105599122442152132a2488a3030a882a34c0b103240a902bc9956055898552192568559884621050480ca892228c0c2a20a8d302c40c902a40af265581562615486495a156621188404020,0x198696145851212844211248411116108ab30c90b4a2c88a130ac42310830228198696145851212844211248411115108ab30c90b4a2c88a130ac423108106614584a110844111921492115005154d421141234c2c93ca3850c71960840400d6c31455350845048d30b24f28e1421c65831010035b0850d2894a322888a302a909a61a185621908621111852210846111122c43210c422230a442108c222240082a32899092069849689e71420628e12eb02006a61882a32899092069849689e71420428e1aeb02006a61082691844622154862914a441111955419340848d30944b3ce2851c31160810034b0c61348c223110aa43148a5220888caaa0c9a04246984a259e71428e108b060801a5a691844622154862914a44111190860520,0x5544d24503ce34c2ca2481c61440c20400d7c8c09102620c1222c0c303040a102c20ad246185862218c45611144474c20,0x1134901cf38d3092ca448196143081015502634cca892c8c2310ca234908e8892681e39c69849689440230a00612aa06c608e0892681e39c69849689440030a08612aa06c600e1261884521199866118445111113d24c640811138c2c928d1d45455d60400c20d1d098a2628c8c222888b2430c88c9e9a432040889c61649468e1a8a8ab040801a1863084c513146461114445921864464f4d219020444e30b24a3470945455830400d0c898c2228888b0ac90c3223210c086534958d11944451914484f1024c3108a423330cc23088a222228c45111e4859218645311844468c4d21901c42093cd44a2ce5155855c30810033f5061188a223c90b2430c8a6230888c989a440e80879289a59470c1aa2aca0408019b86306269103a021e4a269651c304a8ab281820066e10c1125188651119169211d3124cf40810725134b38a0555051800c20ccc11c3124cf40810725134b38a0155051810c20ccc01c4cc2c90c423308a4230888898e51145445914484c10,0x54869118a866211886211e446511024542310aa43310c423c88d222048896445058482108978218845211060c001002543c10a522310d0430c8c4a23a9885521a4462a11885891884791194440811c]
private theorem c5_ok9 : verifyRange 24 280 c5_gt 198 c5_s9 = true := by decide +kernel
private def c5_s10 : List Nat := [0x11916a06641e106091914528119058415e2322d40f083048c8a2320b082bc90c6621e4c593186851a11886921020d7145c48ca4c8ac223088d430c88eaaa249908a039859c69449e08c288b041801b58238aa892642280e61671a51278030a22c106086d600e25e5909421128152112144c2930d0c32309242912888bc908242349846111e205841494591146048818905694d0b0c22308ca3428b222488c8c32888a222c13952152644e1158464659a846a11e00503581060828b223088a223c40b082928a302440c902b29054645e1148459185221088424220,0x850f0230d0ca4230890223c908465149842618886821994425111443821c,0x9485a1186866211887a114846111125955044914d03ce34c2c92881c31855c20400dcc3104a42d08c3433108c43d08a42308888acaa82248a681e71a61649440e10c2ae182006e618865218686621e845a11844444210,0x20c30b0c8423088a222c099486524961916245091604441106462111e2cc2430ac42310b242290b1224488922c8885003808a218509864616486521644608518845210a090b0c8b10a442b28a0c894223c0040428909460584160651894205524484c12c3230b0c8423088a222c86142619185911244608518862110a2323248c4229089102a408483420a082320c483020af001010a2525864509160444119884191624474120,0x34c34b0ac43210ac230b08c42108c2221c6215845a18646164855214946445894448c50cc42910d302840b082220cb022c0b103220af04202061a61a5856219085611858462108461110d55359251044f38b34c2890c12071850040837b043154d64944113ce2cd30a2430081c61411020dec00c,0xaaca269128a071669851e40eb8c288080184137a46558146914a4651114462912555459348945038b34c28f2011c61401030837f049155164d225140e2cd30a3c80071850440c20dfc024,0x1242928b42348892220888ac32288423088832095158492168442114556451844418114,0x9496161a18506164841619944651161242c08c2ca128c0a25088f21450985061184488562465110a5d45424454cf28e34741230b5892060c11000e1c1085d45424454cf28e34741230b5892060c01010e1c0080870314,0x242518161058194a250815491265d559425245340e3cd30b2871832050840400e2c3245d559425245340e3cd30b2871822050c40400e2c224,0xd30d2c2b10c842b08c2c231084230888d1a61a585621188642185856118444684185955d35124503cc34e28b1812481c01440c20e3c1185955d35124503cc34e28b1802481c11440c20e3c018,0x504a348a5232888a22232c5224c9aa32889282471669851e406384bac0802881c986489aa32889282471669851e404386bac0802881c9844808456211886611884611144446544d51914123ce34c2ca2480475801440c20e0c1180422b108c43308c423088a22232a26a8c8a091e71a6165124003ac08a20610706084562118866118846111444464018,0x1348544f39034c2ca2481c6115503081003970cc33088c23130a4c3108c8222a48892678e2a071a594622428a8c080184bac1a3a621084451118866118846511112521133c715038d2ca31120151518058308343044131084222888c43308c423288889290899e38a81c696518890028a8c0ac1841a1a621084451118866118846511110040c728cc26309042428c4a34288e9228198661118462614986211904454c709042a28c4a22288f1a90899e40a3944a281859c0a8b8c02ca861067e08e1a90899e40a3944a281859c028b8c0aca861067e00e052519862414916145118484d4c448f14844e28940c2c70d41825950400ddc3203531123c521138a25030b1c25060d65410037708803108423310cc23108ca22288889a92621e29c8225126163900a832a006106de0880621084662198462119444511113524c43c539044a24c2c72005065410c20dbc3108423310cc23108ca2228888802049866118984611884454d14,0x1112c2c331082c2b10c242890a4a23c889616198868810585621848512149048831c,0x9596995685421550566658596491265955d449324f41134e30b2812061c50040c20e7c1245955d449324f41134e30b2802061c50440c20e7c024,0x4944611a444a61218506114445931142103d12cd30a489385007195057583083a3005141132103d12cd30a4893850c7195097581003a30c5141132103d12cd30a4893850871950d7581003a30850830a4a3488c28a8a294c24308a222c38a2a616585a2164861614584a2198455111132c2d10b2430b0a2c2510cc22a88888a615186151454605121,0x200879839a4125947202aa30612eb248a8984e6858516148459612586611884444710d242490d0a2430c4a2c2890a22c8604a218885121620488192061415e1850710d242490d0a2430c4a2c2890a22a8082161458521165849619846211116922248ca23088c7028c0b102440ab1931e0c4831618486194845210a3d51a488923288c2231c0a302c409102aa48459612586611884444b106b22888c9032c889228c0b102440ab16619884621d484521618486148865211144283546b22888c9032c889228c0b102440aa966118875211485861218522194844410e248a902acc2310ea42c3090c2910ca421212a216145859612586611112040892a8c2490b2ca4b2c24a3a08079871a3905944a018a20c1248a89874e18e0201e61c68e416512804288306922a261d384384985621448626184841403c138c34b20a2501c51844c30924439b1410930ac42890c4c3090829401e60271a4205922883aaa263061248865685851618c849214844321d8466118844451b0ac4349086c2490e4a31288aa1454486121052810930ac42890c4c3090809e89c62068059441228e08c226906106ce9485221a60498192044814524434c0930324089028a28012615885121898612101,0x40f38d30b289207185103081003ab2813cc00e34840b2451074d54460c25120cad1b090c2910d2429b09243928c4a22a610484189861214504144b2a6c2a30b082b1092423c52421e60a00e41a7200964868a8304aa6bac191863852421e60a00e41a7200964848a8306aa6bac191843894874814884521260648112061014969029108a424c0c902240c20292458632148453212487611984441111220b1b090c3490e4a2910c4a22a282216145863214c85211d846611884444c20c4c3090a2820a8515121848404a00,0x5986221488469191860210846111124c42110b242c4884c3110c422108c2220c84552618655a215845111020450010,0x1492a0c2348ac2b0108ca234a61655122140856186051161461328aca20a88c22a08d2a30a8c8222208869219485941858654115060414105688b080a2b28c4a34288f2caa888e99a79631462090849070608a100b876608e2caa888e99a79631462090849070600a102b876600e06b008869219485941858654115060414105646104ca2b2882a2308a8234a8c2a320888a681250691194465412106041410569192d24ab0ae0430108d223281556515046951904444910,0x4558519596a5189442111e008a830d242308d28b510c44209089083845859212484521a896961258606119,0x1030cac3508c4220888f01851116461a116a21888492104841811c030a222c8c3422d44311092420908100384985a2180850211846a61898421184446544d51914123ce34c2ca2481c15801440c20eec11824c2d10c0428108c23530c4c2108c22232a26a8c8a091e71a61651240e02c08a2061077649860211846a618984211844464018,0x94854219986261498452148461111a508a422c8c24c2cc43110a442890870630948542199862614984521484611119508a422c8c24c2cc43110a44289085266189852611485211844464218,0xc12b123332c4cb4c89122248931221848519188959912646491824488724]
private theorem c5_ok10 : verifyRange 24 280 c5_gt 219 c5_s10 = true := by decide +kernel
private def c5_s11 : List Nat := [0x661498516185859212486121021112121872cc34928f3900135970450c25540f1d3001112121872cc34928f3900055970530c25540f1c5000cc2c90b02a8c2c2c249081140091844611845821884464811244718c2cd2893d03835820405544c50f0c3182044911c630b34a24f40e0960c1015513143c30861212884a23090cb2908e9088890e7a061a59251c30202aa061262877e08e1088890e7a061a59251c3000aaa061262877e00e12619185461084611198462114444450c8a1224c0a2230c0f102a40c222ac8645091260511186078815206111561551240b3432d08942cc0a302220a899a196844a16605181110545212884a432c4c32908ea4204986461518421184466118845111110ccb23288ca322c88b322c48a42498516198851218584621248612106488a8b0c2c231092420c50212614585121858462124861210122c29109242890b103090a30324089020c38012614585121858462124861210130830b0cc42310c2420a0c8820c91151618584621248404a0042432488c430c8a322c888aa220a90279c81661a49440c3aa0289861076e121526148852459886121050451090c922310c3228c8b2222a8882a401e72059869251030ea02aa61841db862184851919246191644454242a4c29109242922c2420200a091549854618446611884444420,0x2089c69e61459048830e90a0801841e5866191854610846511984621111,0x892239e71461649081a30a98610202aa03f6a9850616885021818602118445111120c2d10a043030c0423088a2222158606105460511d,0xb3084c223092a3c2890a30a88f2a61a186651e18562149461511150c3328f0c2b10a4a30a888a9251885921445562121,0x2861918669159446518a4429189442512250c3230cd22b28c522148c4a2128910040248652114861214c462110846111044499020,0x858546185450512654c28b0b442890c2c3090ac22a8880916168851218586121584551101,0x24c28308c42890c4c3310c2420c41846214486621848418b0424830c8c92312092828a0a68081e71098249a6165223aeb2430a20612aa07b6491450541846218986121050530920c323248c4824a0a2829a8a078071039a6165129a432aa0a2061021efa298498506118851218986121010503ce21300934c2ca4475174861440c25950f6d0c8c923120b2828a0a692614184621448648142062618484148308c42890c902840c4c309082a6004985061188512189861210128f41120e1cc24d2c04c64810c21440f5ca002d03d13881cd24c2804d21811440c20f5cb00124a24888a3492c8a23a81e89c40e69849650290c00a206107a608e207a271039a6125940243022881841e9803884961912141138f20d2cc24a1471060400c20f3c52041138f20d2cc24a1071460400c20f3c420,0x44d4e11244561118449826aa28ac30b24344ac8c2b108c421c19204d5451586164868959185621188428224,0x13308ac3290acc30b0a2c2290b222141586661598616114859110a52c24b0aa428c8ccc30b08a422c8b2221cb840c1092166619485661858516114859110a490b330aa428c88cc30b0a2c2290b2221cb840610a59516556461651646491524484eb0ca43508cc22308cc42290c422908b2221479025654596591859459192454911d,0x10b2c24a930a8c331084c2310c2428908f0a61498692164868910986621848449189443841c,0x2a6105855212984961858652106490b530aa4253092c30b0ca420c1822485a98552129849618586521060810a11100738f48824d2cc4011464d7583095503e7281153082c2a9094c24b0c2c3290808161548488125861619485481061014401cf38828c2c94123460c54d60975540fbc30402c2a9091024b0c2c3290a9020a20288039e71051859282468c10a9ac1aeaa81f795212204961858652152041420432830a0ca224a08283020a082b08af194505165a18d464112516051584464a04180153082c2a9094c24b0c2c3290808892239e71461649081a18030a9840aaa07d61800892239e71461649081a10030a9860aaa07d61001422208e71e91049a59880028c9aeb0612aa07ce9484a6125861610506841810414ca0c28320892820a0c082820ac22bc641410596863519044905814521119181129094c24b0c2c20a0d083020829400a9850616885021818602118445111120c2d10a043030c0423088a2222158606105460511d,0x4322c88ab428c884232889128459114a1124446450886521864458520,0x11754145611184511185d6051265d55925132503ce35130b2831c62021440400fdc3245d55925132503ce35130b2821c62031440400fdc224,0x29a196866514145611184501181460111e53432d0cca2828ac22808c0a30088f2c38a0caa499e81a51871289639020a080bac1841fda838a8ca2691e81c598692894390288184bac0801fdaa3895861615a4665119462910a462510944653108c4311084429a8c2a20a8c0a202891288599856216a860618084a412505696204c42310c442110a6a30a882a302880a24260c2561858569199446518a44291894425119,0xcd0a342250c8c2a108843450c9434b08904a19185421a2051a192869614606481163440cd0a342250c8c2a108843450c9434b088942169058412104441a2864a1a585141910458e10,0x44964512845a11a444a824aa28b42af0c3230ac434908706501255145a1578619185621a48428228,0x2cc2830ccc3030b243090b222244185921998566184859111248c2a30a323330b2430908b22c888b2e20388248559866618185921848591112490b0c8a323330c8c2c90c242c888b2e20288246599959918646491124494e30cc43308a423330b243090c422c8889164881966656646191924449121,0x10b2c24aa30824ad30c4c3310c842442986421508689169862619884491894458620,0x2a614184a618186921848439242d4c2530c0c3490c2421c2862485a984a61818692184843840c2484424cf41228b38c3431870405d6144554101c90c54c283094c3030d24309084a0614186921848688122043884c344240f28d30b2523871465845c10155040f1431030a0c3490c24344091021a4261a212079469859291c38832c2ae080aa8207a061a486121a2048810d103092114c24123ca2ce34c1c3196040144554100c90c1c21530a0c2530c0c3490c2421242692281e69859449c28438c206080aa82058a1042692281e69859449c20438c286080aa8205881049088699e82451671868430e080bac288aa82038a618186121150684191043492114c34123ca2ce34c1c2196040144554100c70c14c3030c2422a0d0832208692104546161518615141448524503c84c134c24b28e540507185103083ff0b0a8c28a8a0a2d4c2d10c2c30908282404546161518615141448524503c84c034c24b28e501547185103083ff42c2a30c2a282890858546145450516a616886161848404020,0x92281e7106985944a638c288184080209a48a001e7106985944a638caa8288184087be5985161188512164c583185861210122c2310a242c98b0630b0c242029260525118442194964212145048f38834c24b2811c6005103083f3048114123ce20d3092ca0071811440c20fcc020,0x68951151845611a444a944ab0c34caa28ad30f0c2d108b0a50a255861a6551456987861688448428,0x289aa92281e71a61259440e30a20612eb020083616056911a46581d205481860554b488d232c0e902a40c302aa14861a54897861618552125,0x2692281e49c69859440ea0c28818408020f8491e1952455a4649125,0x8c8a422c30c323048c2228889104a1508566509968a192844412a0942a10c122b22848b450c9423288f2e50390119148458618646091844511121,0xc30b442108cac3c30ac2290882224419864616884a21a0858214986221488782121444852030c2d1084232b0f0c2b08a42208890958521164616885821498622148878211230c32b0f0c2b08a42208890884011858114896421484781125]
private theorem c5_ok11 : verifyRange 24 280 c5_gt 242 c5_s11 = true := by decide +kernel
private def c5_s12 : List Nat := [0x12468519145141e1068415a2543110a443150c242890e8a3228c0a2040ac0491a1464514507841a10564950c442910c543090a243a20c8830208328519145141e1068415901614308c42110b262218a4c3c30ac4224a18593110c5261e185621121840248d082b12d0a28a0f082b292c0a114495a11295544d141228e34f30b1442481c60c204010ac5285544d141228e34f30b1052481c60c204010ac428,0x30c330890c3248ac23288c222888913885618519192466115846511444488720,0x2caa84248a099e71a61651220e30ab86102008665496191464652544962914a4649121,0x86951a598964a5589652584951252a5d654a51245340f38d30b1462071090c204010cc528,0x4cc233090c3c30c0c2830b442908d2223490846510946665e196065491499418,0x45546145460512a5d655351244a3ce35030b1492041c60c204010fc5285d655351244a3ce35030b1092051c60c204010fc428,0x155064d23d038d3112ca247205103097581004432323048acc3a30a8c30c8c2228888ca09159874615186191844511119,0x830a0430c8a322908c0c30108c223c611666125841618214085198616190843831c20c2810c3228c8a423030c0423088e984599849610586085021466185864210a20430c8a322908c0c30108c223a10e096141862215146061648465189442512212c311084a2a288b0b030b24312891004041861914646145818602118447491c,0x8594261849512589854619484988c2ac4311084222ca892b108850448965698544844958486191884468624,0x330cca2c2880a2a0892c3028c82244aa842c9a291e71a59881409230e280b8818422782401986651614405150449618146411215542164d148f38d2cc40a0091871415c40c2113c330cca2c28a8224b0c0a320890804041856218514145818602118446930aa0c3090c30b0308ca312884a23c38c0661994585101461852586051904484620,0x20c281094c3030c0423088d1021298606180846111a0860830c28a530c0c30108c223440c1490e9a879289a5a071832a40200612eb0a2083650c2061418465189442511d4d21d43c944d38a30b401195200585103084530471030a0c2328c4a21288ea690ea1e4a269c5185a000ca900ac2881842298651094606141862511d007135121cf25134e30a2d01952161440400c2112c830c30b0308ca312884a23a30e169289a279281c51a60ea9030610200a2088e58e106180961610586061253142124d044e34f2ca2425c61c314459504010ed330c642a108cc24b0c2c20b0c8421262842692089c69e59448810c38a1aca820086e20401618c8542125861619086441110439082a3c29308ac3490ca43042a10b2b0924224206232182166611984961858642109182132880a2e08a82313092c3028c822420145c1150462612586051904484c24,0x249a279081a71851648ca0e28808018422b90918096191064609121,0xb2a9a4a2281e71a616504b9240638c28808021da5210a079215a052815204481888579290a502140a903c90ad02240c442bc22e121086851a198864a158865218485121095954d449140f38d30b2870892060c5101004371c2165535124503ce34c2ca1822481c314404010dc6084143310c482b10ca43090a243d20a4821c96844a13586861518492160851a152869214084686b0d0c2a30d242810ac4a3478c12188286621890562194861214487a41490435508,0x4612485521518652164449111608c2a90a8c3290b2224888b062824864c551865216444911160050a48d222488aa22088a46b112ca224480a08915195a2528964d1134699125,0x549616191865254585461849498e8892224b0a8a2d089423288c4c244812045124449615145a112846511994489724,0x230b442490a8c2510ca42a908d2caa83248a681e71a61650a39242e206102008ce28c046168849215184a219485521195955064914d03ce34c2ca1072485c50c2040119c230b442a309443290aa423220c2caa89a48a079c69859430249038a2061002318230b2aa2692281e71a61650c01240e288184088c600c1461688692194855216906241410478482aa0b098c4c2b10ca0a918c4420c08e1461688692194855216906241410475490a8c2d10ca43120a0823c241550584c6261588650548c6221010071018,0x2411199496119460512632c20b0a4caa22c2c3030b2424909104488996161058622149960614885921248488524,0x34c253082c3210a8434b0c2c3288892aa1222482299871a59479018c38abac102008de1881a6129841619085421a58616194444555091124114cc38d2ca3c80861c55d60c10046f34c2530c842a10d2c30b0ca22221082585184544519860518044592c8c4cb122b08a0c8d1224450a0a6105864218115a61858651111144021098a2308a023028e0230088cc22c29448510145311851414519860519044686144d2a530a84302ad2c321088942001941959646065164609125,0x34c20b0aa42530b2c30b0ca42046985521298596185865210210000b0c08ad3094c30b0ca42044001a611904a6165861619484141810418d00432aa90c0aa530b2c32908116008185061194625109447535121cf25134e30a2d01952161440400c2112c61c40c28308ca312884a23a9a4a1e89281a714616382a8c40028818423982389a4a1e89281a714616380a8c40228818423980385a4a2689e4a07146983aa40c184080288223963841860258584161818495421349044e30d2cf2891871440c259504011ac53080a2f08a8224b0cca3028c822420145e1150449619946051904485424,0x144d24503ce34c2ca2481c61440c204011dcc51321241138d3cb2891871445950c2040117d32880a2e08a82313092c3028c822420145c1150462612586051904484c24,0x11614086691984461185860214a44785228cc22b0c10a042ccc32b0a2c2210870638291466115860850216661958516110842821c,0xb2aa2489299e71a61652032e40e28818408023f822501462252186551154605125,0x448cb022c0c3030408102bc2244581960618182040815e1170040c44a448cb022c0c102bcb2e189aca2a92251e69681cb9240610a20200e3088662e11618894225858602129,0x92aa2652279c6985a0490b0a20610200e3090eaa89a452249e71a61680e42c30a206102009063922aa2691489279c6985a0310b0e2881840802418c486aaa2499489e720616490b0a20e306102008be69200919056191064609129,0x5955124494cf38d30b2901972071440c204011fd092a342c90a2a2c28a02300891242110852619586161458495121454510a0c8034294c2022d4c32b0c2c2210850440a10022501462252186551154605125,0x59551349140f38d30b289207185103081004875544d64912903ce34c2c12480071851030848f04a1551359244a40f38d30b0092011c61440c2123c02855651349140e3cd2cc2892071851010030846b54a0e55459349140f2cd30a2481c60401440c2117ce28,0x4b4249090a2850f0a3028a0a2308930a21e11584596861a14686a21048408024,0x24a124850514447851a1460518444985108243222888bc30d0c3230d4420401205219084151e4469118444a8b24,0x8c2290c8c349092432908d0461918692124865211a1060290c90b230d242490ca423408c05219216461a48492194846801808c2290c82b2908d209a8522aa431661c69e08e01242eb0610a2093608c209a8522aa431661c69e00e09242eb0610a2093600c203011864159186921248468c4ca45455218e2d03cd047003089217585104970460c4ca45455218e2d03cd007043089217585104970060c180a4308ad242490ca423434841514986461a544951954615121444851808aaa30c30b230d242490c2422420c1e3011444119146411294554d22943cc38d2d00c2587185101009204930ca02288823228c822528aa9a452879871a5a0106b0e30a2020124092611464519044a42285124d15503cb34e30a0402481441c60c2122c1285124d15503cb34e30a0012481441c60c2122c028]
private theorem c5_ok12 : verifyRange 24 280 c5_gt 267 c5_s12 = true := by decide +kernel
private def c5_s13 : List Nat := [0x1e82290099459869c0aaa0610a20e3124093e62091e022994716682288aa849018438c217980859e8a0024994698702184aa838c288490217960845851218586121013d149001328d2cc3870541830851092047b1c008b0a2430b0c242027a292002651a59870c0a838610a212408f644861618484046004904533ce28c34b2402011441c60c2116c9004904533ce28c34b2002411441c60c2116c80031048f0514ca38b3401445542480c21c610bc8b0c2c3090a283220829891e8a00a651c696380a0c28849018420f8e0845861618485141910414c48f4504ca38d2c11801c5109203084231810c00,0x44f40838c34a2c91c64d20c2144040128d1b0a8c2910a6c2230d2424908f23615185221248536111869211e10711b0a8c2910a6c2230d2424908c9681008c79c89269850a00e22caa89a41842138a308d8546148853611186921248464b4080463ce44934c2840071565544d20c2109d1b0a8c291092429b088c34908c883049862618485141110414b4083ce05124d30a1c05061444d20c2107c70424c3130c2428a088820a5a041e72249a61408c00e2889a41842118c085802121844485044e3c834b3092854841c60400c2105c520424308890a089c79069661250890a38c08018420ba1218444844204503ce34c2ca2481c61440c20400f8c7204503ce34c2ca2481871440c20400f8c620,0x1c31e69651061238a2020228061094e818464e3c634b2883091471100400c20ebc51840c23271e31a59441848838a8020061075e8184644183cd38b30a2091831c21440400c7c3183cd38b30a2091821c31440400c7c218,0x10c34928720b1460400c23ce12ad0b0889a60851239640630a7040801418620858444d3042891cb2021853830400a0d0b088842061a48850e41670a78c0801840e9a18146051411105941250614191068815643028c0a282220b2824a0c283220d102b482a218146051411105941250614191068815522822208ca2ca092830a0c883440ad118119959412506441860554d5470c223088a2d1094434888c9181920598186058812204481944568710b28a4a2c88a330c30a0a08c386111844516884a21a444648c0c902cc0c302c409102240ca22b43885945251644519861850170c223088a2d1094434888c80306984461648512184c64310d08c2c90a243098c8621a6984461648512184c64310908c2c90a243098c862128a968a11530e1220b423088cb0272858444d30910a1c82c50c6081001d70c40d30910a1c82c50860c1001d70840510,0x61421030012091cb28d304af42a23228c10620009240e6165010648c2151192450860c01013083872ca3cd074c8c8d023280c0224a29011848808030669c39e594053a401829484c244a82280c222008989191940601125200b0a88c9030151440420c02071892808720502a28220610039048c5010e501454714]
private theorem c5_ok13 : verifyRange 24 280 c5_gt 296 c5_s13 = true := by decide +kernel

private theorem c5_all {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 280) (hN : Fintype.card V ≤ 24) :
    ∀ eid < 301, ∀ gb, c5_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False := by
  have h0 : ∀ eid < 0, ∀ gb, c5_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False :=
    fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := verifyRange_sound ctx hN 0 c5_s0 h0 c5_ok0
  have h2 := verifyRange_sound ctx hN 29 c5_s1 h1 c5_ok1
  have h3 := verifyRange_sound ctx hN 50 c5_s2 h2 c5_ok2
  have h4 := verifyRange_sound ctx hN 78 c5_s3 h3 c5_ok3
  have h5 := verifyRange_sound ctx hN 95 c5_s4 h4 c5_ok4
  have h6 := verifyRange_sound ctx hN 115 c5_s5 h5 c5_ok5
  have h7 := verifyRange_sound ctx hN 138 c5_s6 h6 c5_ok6
  have h8 := verifyRange_sound ctx hN 157 c5_s7 h7 c5_ok7
  have h9 := verifyRange_sound ctx hN 168 c5_s8 h8 c5_ok8
  have h10 := verifyRange_sound ctx hN 198 c5_s9 h9 c5_ok9
  have h11 := verifyRange_sound ctx hN 219 c5_s10 h10 c5_ok10
  have h12 := verifyRange_sound ctx hN 242 c5_s11 h11 c5_ok11
  have h13 := verifyRange_sound ctx hN 267 c5_s12 h12 c5_ok12
  have h14 := verifyRange_sound ctx hN 296 c5_s13 h13 c5_ok13
  exact h14

private theorem c5_hr0 : ∃ gb, c5_gt.get 300 = some gb ∧ decodeGoal gb = sunGoal 5 := by
  refine ⟨(c5_gt.get 300).getD 0, ?_, ?_⟩ <;> decide

theorem tf_g5_bound (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 8)
    (hC5 : ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 5) :
    25 ≤ Fintype.card V := by
  have hctx : Context G 0x118 := mk_ctx_g5 hmin hno
  exact sun5_card_ge_of_root hctx hC5 c5_hr0 (fun hN => c5_all hctx hN 300 (by omega))

end H2Certs

end TFCert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H1_R1.H2 :=
  TFCert.tf_g5_bound
