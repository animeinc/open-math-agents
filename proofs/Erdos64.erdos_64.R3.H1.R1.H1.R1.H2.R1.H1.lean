import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card

/-!
Sound monotone minDegree >= 3 + hHind flat-Nat ZeroDFS bitstream DAG verifier for R6.H2.
Supports up to k <= 48 vertices (6-bit IDs, 64-bit adjacency rows, 3-bit capped-at-4 degrees,
24-bit 4-slot FIFO neighbor lists), dynamic exact3 propagation via hHind, O(1) saturation mask
sat = exact3 &&& deg3, auto C3/C4/C5 filters, guided 2-bit/hop C6/C8 witnesses, and 6-bit/hop
raw fallback witnesses for paths traversing vertices of degree >= 5.
Includes root-embedding soundness theorems for:
  - Depth-3 tree rooted at a deg >= 4 vertex (k = 29, girth >= 7)
  - Depth-2 tree rooted at a deg >= 4 vertex (k = 13, triangle-free and girth >= 6)
  - Matching-at-N(v0) 3-way split rooted at a deg >= 4 vertex (k = 9, 11, 13, general C4-free)
-/

namespace R6H2Cert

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

def updExact3 (E' p2k deg3 exact3 u v : Nat) : Nat :=
  let e1 := if Nat.testBit deg3 u then exact3 ||| rowM E' p2k u else exact3
  if Nat.testBit deg3 v then e1 ||| rowM E' p2k v else e1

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

/-! Soundness proofs -/

structure Context {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (fmask : Nat) : Prop where
  hmin : ∀ v : V, 3 ≤ G.degree v
  hHind : ∀ ⦃a b : V⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3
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

private theorem rowM_lt_shl (M k v : Nat) : rowM M (1 <<< k) v < 1 <<< k := by
  unfold rowM
  simp only [Nat.shiftLeft_eq, one_mul]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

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
  | 0, cur, seen, code, v, hcur, hv, hsc, hb => by
    simp only [followCycRaw, Nat.testBit_and, testBit_rowM E k cur v, Nat.testBit_xor,
      testBit_allk, hv, decide_true, Bool.true_and, Bool.and_eq_true, Bool.true_bne,
      Bool.not_eq_true'] at hb
    refine ⟨[], rfl, by simp, hb.2, ?_, ?_⟩
    · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        List.nodup_nil, not_false_eq_true, or_false, and_true]
      intro h; subst h; rw [hsc] at hb; cases hb.2
    · simp [hb.1]
  | s + 1, cur, seen, code, v, hcur, hv, hsc, hb => by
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
    {fmask k E X adj deg deg3 exact3 : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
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
  have hex3_step1 :
      let e1 := if Nat.testBit deg3 u then exact3 ||| rowM E' (1 <<< k) u else exact3
      (∀ ⦃i⦄, i < k → Nat.testBit e1 i = true → G.degree (f i) = 3) ∧ e1 < 1 <<< k := by
    intro e1
    by_cases hd3_u : Nat.testBit deg3 u = true
    · have he1 : e1 = exact3 ||| rowM E' (1 <<< k) u := if_pos hd3_u
      rw [he1]
      refine ⟨?_, or_lt_shl r.exact3_bound (rowM_lt_shl E' k u)⟩
      intro i hi hb
      rw [Nat.testBit_or, Bool.or_eq_true] at hb
      rcases hb with h1 | h2
      · exact r.exact3_ok hi h1
      · rw [testBit_rowM E' k u i, Bool.and_eq_true, decide_eq_true_eq] at h2
        have h3u := r.deg3_ok hu hd3_u
        have hgt3 := deg_lt_degree_of_adj_not_in_E r hv hu hnotE hadj.symm
        have hadj_ui : G.Adj (f u) (f i) := hE'_edge hu hi h2.2
        rcases ctx.hHind hadj_ui with hfu3 | hfi3
        · omega
        · exact hfi3
    · have he1 : e1 = exact3 := if_neg hd3_u
      rw [he1]; exact ⟨r.exact3_ok, r.exact3_bound⟩
  have hex3_res : (∀ ⦃i⦄, i < k → Nat.testBit exact3' i = true → G.degree (f i) = 3) ∧ exact3' < 1 <<< k := by
    dsimp only [exact3', updExact3]
    set e1 := if Nat.testBit deg3 u then exact3 ||| rowM E' (1 <<< k) u else exact3
    by_cases hd3_v : Nat.testBit deg3 v = true
    · rw [if_pos hd3_v]
      refine ⟨?_, or_lt_shl hex3_step1.2 (rowM_lt_shl E' k v)⟩
      intro i hi hb
      rw [Nat.testBit_or, Bool.or_eq_true] at hb
      rcases hb with h1 | h2
      · exact hex3_step1.1 hi h1
      · rw [testBit_rowM E' k v i, Bool.and_eq_true, decide_eq_true_eq] at h2
        have h3v := r.deg3_ok hv hd3_v
        have hgt3 := deg_lt_degree_of_adj_not_in_E r hu hv hnotE_vu hadj
        have hadj_vi : G.Adj (f v) (f i) := hE'_edge hv hi h2.2
        rcases ctx.hHind hadj_vi with hfv3 | hfi3
        · omega
        · exact hfi3
    · rw [if_neg hd3_v]; exact hex3_step1
  exact ⟨r.hk, r.inj, hE'_edge, hE_symm, hE_irrefl, hE_bound,
    r.missing, r.X_bound, hdeg_cap, hdeg_zero, hd3v, hbd3v, hex3_res.1, hex3_res.2⟩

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
    {fmask k E X adj deg deg3 exact3 : Nat} {f : Nat → V}
    (ctx : Context G fmask) (r : Labelling G k E X deg deg3 exact3 f)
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
  have rEdge := rLift.withEdge ctx (adj := adj) (u := u) (v := k) (by omega) (Nat.lt_succ_self k)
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
    {fmask k X : Nat} {f : Nat → V} (ctx : Context G fmask)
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
      have r1 := r0.withEdge ctx (adj := adj0) hab.1 hab.2.1 hab.2.2.1 hf hab.2.2.2
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        (addEdgeM E0 a b) (addAdjEdge adj0 deg0 a b).1 (addAdjEdge adj0 deg0 a b).2
        (updDeg3 (addAdjEdge adj0 deg0 a b).2 (updDeg3 (addAdjEdge adj0 deg0 a b).2 deg30 a) b)
        (updExact3 (addEdgeM E0 a b) (1 <<< k) deg30 ex30 a b) r1

private theorem goalLabelling_of_map {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask : Nat} (ctx : Context G fmask) (g : DecGoal) (hwf : checkGoalWF g = true)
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
  exact buildInitE_labelling ctx g.edges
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
              (r.withEdge ctx (adj := adj) hu hv huv hnotE hadj) (congrArg Option.isSome hres)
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
              obtain ⟨g, _, rg⟩ := r.grow ctx (adj := adj) hu hk1 v hadj hfresh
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
              have rg := goalLabelling_of_map ctx g hwf f'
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

/-! Context constructors and root-embedding soundness theorems for R6.H2 -/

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

theorem context_of_gen {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hHind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) :
    Context G 0x110 := by
  refine ⟨hmin, hHind, fun w c hc hbit => ?_⟩
  have hlt : c.length < 9 := testBit_eq_true_lt (by decide : 0x110 < 2 ^ 9) hbit
  have hmem : ∀ n < 9, Nat.testBit 0x110 n = true → n = 4 ∨ n = 8 := by decide
  have h := hno w c hc
  rcases hmem c.length hlt hbit with h1 | h1
  · exact h.1 h1
  · exact h.2 h1

theorem context_of_tf {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hHind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 8) :
    Context G 0x118 := by
  refine ⟨hmin, hHind, fun w c hc hbit => ?_⟩
  have hlt : c.length < 9 := testBit_eq_true_lt (by decide : 0x118 < 2 ^ 9) hbit
  have hmem : ∀ n < 9, Nat.testBit 0x118 n = true → n = 3 ∨ n = 4 ∨ n = 8 := by decide
  have h := hno w c hc
  rcases hmem c.length hlt hbit with h1 | h1 | h1
  · exact h.1 h1
  · exact h.2.1 h1
  · exact h.2.2 h1

theorem context_of_g6 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hHind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8) :
    Context G 0x138 := by
  refine ⟨hmin, hHind, fun w c hc hbit => ?_⟩
  have hlt : c.length < 9 := testBit_eq_true_lt (by decide : 0x138 < 2 ^ 9) hbit
  have hmem : ∀ n < 9, Nat.testBit 0x138 n = true → n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8 := by decide
  have h := hno w c hc
  rcases hmem c.length hlt hbit with h1 | h1 | h1 | h1
  · exact h.1 h1
  · exact h.2.1 h1
  · exact h.2.2.1 h1
  · exact h.2.2.2 h1

theorem context_of_g7 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v, 3 ≤ G.degree v)
    (hHind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧ c.length ≠ 8) :
    Context G 0x178 := by
  refine ⟨hmin, hHind, fun w c hc hbit => ?_⟩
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

private theorem exists_two_other_nbrs_ge3 {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {v a : V} (hd : 3 ≤ G.degree v) (ha : G.Adj v a) :
    ∃ b c : V, G.Adj v b ∧ G.Adj v c ∧ b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  classical
  have h1 : 1 < ((G.neighborFinset v).erase a).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v a).mpr ha), G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp h1
  obtain ⟨hba, hbN⟩ := Finset.mem_erase.mp hb
  obtain ⟨hca, hcN⟩ := Finset.mem_erase.mp hc
  exact ⟨b, c, (G.mem_neighborFinset v b).mp hbN, (G.mem_neighborFinset v c).mp hcN, hba, hca, hbc⟩

private theorem exists_four_nbrs {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {v : V} (hd : 3 < G.degree v) :
    ∃ a b c d : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  classical
  have hcard : 4 ≤ (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
  have h1 : 0 < ((G.neighborFinset v).erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp h1
  obtain ⟨hba, hbN⟩ := Finset.mem_erase.mp hb
  have h2 : 0 < (((G.neighborFinset v).erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp h2
  obtain ⟨hcb, hc1⟩ := Finset.mem_erase.mp hc
  obtain ⟨hca, hcN⟩ := Finset.mem_erase.mp hc1
  have h3 : 0 < ((((G.neighborFinset v).erase a).erase b).erase c).card := by
    rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
  obtain ⟨d, hd_mem⟩ := Finset.card_pos.mp h3
  obtain ⟨hdc, hd1⟩ := Finset.mem_erase.mp hd_mem
  obtain ⟨hdb, hd2⟩ := Finset.mem_erase.mp hd1
  obtain ⟨hda, hdN⟩ := Finset.mem_erase.mp hd2
  exact ⟨a, b, c, d,
    (G.mem_neighborFinset v a).mp ha, (G.mem_neighborFinset v b).mp hbN,
    (G.mem_neighborFinset v c).mp hcN, (G.mem_neighborFinset v d).mp hdN,
    hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm⟩

private theorem no_c3_tri {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask : Nat} (ctx : Context G fmask) (hfm3 : Nat.testBit fmask 3 = true) {p q r : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (e1 : G.Adj p q) (e2 : G.Adj q r) (e3 : G.Adj r p) : False := by
  have hnd : ([q, r] ++ [p]).Nodup := by
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, not_or, not_false_eq_true, or_false, and_true]
    exact ⟨⟨hqr, hpq.symm⟩, hpr.symm⟩
  have hch : (p :: [q, r] ++ [p]).IsChain G.Adj := by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨e1, e2, e3⟩
  obtain ⟨cy, hcy, hlen⟩ := exists_cycle_of_ring p [q, r] hnd (by simp) hch
  have hlen3 : cy.length = 3 := by simpa using hlen
  exact ctx.hnoCyc p cy hcy (by rw [hlen3]; exact hfm3)

private theorem no_c4_quad {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask : Nat} (ctx : Context G fmask) (hfm4 : Nat.testBit fmask 4 = true) {p q r s : V}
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
  exact ctx.hnoCyc p cy hcy (by rw [hlen4]; exact hfm4)

private theorem no_c5_pent {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask : Nat} (ctx : Context G fmask) (hfm5 : Nat.testBit fmask 5 = true) {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e) (e5 : G.Adj e a) : False := by
  have hnd : ([b, c, d, e] ++ [a]).Nodup := by
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, not_or, not_false_eq_true, or_false, and_true]
    exact ⟨⟨hbc, hbd, hbe, hab.symm⟩, ⟨hcd, hce, hac.symm⟩, ⟨hde, had.symm⟩, hae.symm⟩
  have hch : (a :: [b, c, d, e] ++ [a]).IsChain G.Adj := by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨e1, e2, e3, e4, e5⟩
  obtain ⟨cy, hcy, hlen⟩ := exists_cycle_of_ring a [b, c, d, e] hnd (by simp) hch
  have hlen5 : cy.length = 5 := by simpa using hlen
  exact ctx.hnoCyc a cy hcy (by rw [hlen5]; exact hfm5)

private theorem no_c6_hex {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask : Nat} (ctx : Context G fmask) (hfm6 : Nat.testBit fmask 6 = true) {a b c d e g : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hag : a ≠ g)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbg : b ≠ g)
    (hcd : c ≠ d) (hce : c ≠ e) (hcg : c ≠ g)
    (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e) (e5 : G.Adj e g) (e6 : G.Adj g a) : False := by
  have hnd : ([b, c, d, e, g] ++ [a]).Nodup := by
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, not_or, not_false_eq_true, or_false, and_true]
    exact ⟨⟨hbc, hbd, hbe, hbg, hab.symm⟩, ⟨hcd, hce, hcg, hac.symm⟩, ⟨hde, hdg, had.symm⟩,
      ⟨heg, hae.symm⟩, hag.symm⟩
  have hch : (a :: [b, c, d, e, g] ++ [a]).IsChain G.Adj := by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨e1, e2, e3, e4, e5, e6⟩
  obtain ⟨cy, hcy, hlen⟩ := exists_cycle_of_ring a [b, c, d, e, g] hnd (by simp) hch
  have hlen6 : cy.length = 6 := by simpa using hlen
  exact ctx.hnoCyc a cy hcy (by rw [hlen6]; exact hfm6)

private theorem list_nodup_getD_inj {α : Type*} (l : List α) (hnd : l.Nodup) (d : α) :
    ∀ ⦃i j⦄, i < l.length → j < l.length → l.getD i d = l.getD j d → i = j := by
  intro i j hi hj eq
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at eq
  have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) eq
  exact Fin.mk.inj this

/-! Root Family 1: Depth-2 d0 >= 4 roots (k = 9, 11, 13) for GEN, TF, G6 -/

def d4Tri2Goal : DecGoal :=
  { k := 9,
    edges := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (2, 6), (3, 4), (3, 7), (4, 8)],
    nonedges := [],
    exact3 := 0 }

def d4Tri1Goal : DecGoal :=
  { k := 11,
    edges := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (2, 6), (3, 7), (3, 8), (4, 9), (4, 10)],
    nonedges := [],
    exact3 := 0 }

def d4Tri0Goal : DecGoal :=
  { k := 13,
    edges := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 9), (3, 10), (4, 11), (4, 12)],
    nonedges := [],
    exact3 := 0 }

private theorem d4_tri0_refute {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {fmask : Nat} (ctx : Context G fmask) (hfm4 : Nat.testBit fmask 4 = true)
    {v0 v1 v2 v3 v4 : V}
    (e01 : G.Adj v0 v1) (e02 : G.Adj v0 v2) (e03 : G.Adj v0 v3) (e04 : G.Adj v0 v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (n12 : ¬ G.Adj v1 v2) (n13 : ¬ G.Adj v1 v3) (n14 : ¬ G.Adj v1 v4)
    (n23 : ¬ G.Adj v2 v3) (n24 : ¬ G.Adj v2 v4) (n34 : ¬ G.Adj v3 v4)
    (href : let res := buildInitE (1 <<< d4Tri0Goal.k) d4Tri0Goal.edges 0 0 0 0 d4Tri0Goal.exact3
            let X := buildMask d4Tri0Goal.nonedges 0
            ∀ f, Labelling G d4Tri0Goal.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False) :
    False := by
  have h01 : v0 ≠ v1 := G.ne_of_adj e01
  have h02 : v0 ≠ v2 := G.ne_of_adj e02
  have h03 : v0 ≠ v3 := G.ne_of_adj e03
  have h04 : v0 ≠ v4 := G.ne_of_adj e04
  obtain ⟨u5, u6, e15, e16, h50, h60, h56⟩ := exists_two_other_nbrs_ge3 (ctx.hmin v1) e01.symm
  obtain ⟨u7, u8, e27, e28, h70, h80, h78⟩ := exists_two_other_nbrs_ge3 (ctx.hmin v2) e02.symm
  obtain ⟨u9, u10, e39, e310, h90, h100, h910⟩ := exists_two_other_nbrs_ge3 (ctx.hmin v3) e03.symm
  obtain ⟨u11, u12, e411, e412, h110, h120, h1112⟩ := exists_two_other_nbrs_ge3 (ctx.hmin v4) e04.symm
  have ne_of_cn : ∀ {a b z : V}, G.Adj v0 a → G.Adj v0 b → a ≠ b → z ≠ v0 →
      G.Adj a z → ¬ G.Adj b z := by
    intro a b z e0a e0b hab hz0 eaz ebz
    have ha0 := G.ne_of_adj e0a
    have hb0 := G.ne_of_adj e0b
    have haz := G.ne_of_adj eaz
    have hbz := G.ne_of_adj ebz
    exact no_c4_quad ctx hfm4 ha0 hz0.symm hb0 haz hab hbz.symm e0a eaz ebz.symm e0b.symm
  have h51 : u5 ≠ v1 := (G.ne_of_adj e15).symm
  have h52 : u5 ≠ v2 := fun h => n12 (h ▸ e15)
  have h53 : u5 ≠ v3 := fun h => n13 (h ▸ e15)
  have h54 : u5 ≠ v4 := fun h => n14 (h ▸ e15)
  have h61 : u6 ≠ v1 := (G.ne_of_adj e16).symm
  have h62 : u6 ≠ v2 := fun h => n12 (h ▸ e16)
  have h63 : u6 ≠ v3 := fun h => n13 (h ▸ e16)
  have h64 : u6 ≠ v4 := fun h => n14 (h ▸ e16)
  have h71 : u7 ≠ v1 := fun h => n12 (h ▸ e27).symm
  have h72 : u7 ≠ v2 := (G.ne_of_adj e27).symm
  have h73 : u7 ≠ v3 := fun h => n23 (h ▸ e27)
  have h74 : u7 ≠ v4 := fun h => n24 (h ▸ e27)
  have h81 : u8 ≠ v1 := fun h => n12 (h ▸ e28).symm
  have h82 : u8 ≠ v2 := (G.ne_of_adj e28).symm
  have h83 : u8 ≠ v3 := fun h => n23 (h ▸ e28)
  have h84 : u8 ≠ v4 := fun h => n24 (h ▸ e28)
  have h91 : u9 ≠ v1 := fun h => n13 (h ▸ e39).symm
  have h92 : u9 ≠ v2 := fun h => n23 (h ▸ e39).symm
  have h93 : u9 ≠ v3 := (G.ne_of_adj e39).symm
  have h94 : u9 ≠ v4 := fun h => n34 (h ▸ e39)
  have h101 : u10 ≠ v1 := fun h => n13 (h ▸ e310).symm
  have h102 : u10 ≠ v2 := fun h => n23 (h ▸ e310).symm
  have h103 : u10 ≠ v3 := (G.ne_of_adj e310).symm
  have h104 : u10 ≠ v4 := fun h => n34 (h ▸ e310)
  have h111 : u11 ≠ v1 := fun h => n14 (h ▸ e411).symm
  have h112 : u11 ≠ v2 := fun h => n24 (h ▸ e411).symm
  have h113 : u11 ≠ v3 := fun h => n34 (h ▸ e411).symm
  have h114 : u11 ≠ v4 := (G.ne_of_adj e411).symm
  have h121 : u12 ≠ v1 := fun h => n14 (h ▸ e412).symm
  have h122 : u12 ≠ v2 := fun h => n24 (h ▸ e412).symm
  have h123 : u12 ≠ v3 := fun h => n34 (h ▸ e412).symm
  have h124 : u12 ≠ v4 := (G.ne_of_adj e412).symm
  let l : List V := [v0, v1, v2, v3, v4, u5, u6, u7, u8, u9, u10, u11, u12]
  have hnd : l.Nodup := by
    simp only [l, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
      not_false_eq_true, or_false, and_true]
    exact ⟨⟨h01, h02, h03, h04, h50.symm, h60.symm, h70.symm, h80.symm, h90.symm, h100.symm, h110.symm, h120.symm⟩,
      ⟨h12, h13, h14, h51.symm, h61.symm, h71.symm, h81.symm, h91.symm, h101.symm, h111.symm, h121.symm⟩,
      ⟨h23, h24, h52.symm, h62.symm, h72.symm, h82.symm, h92.symm, h102.symm, h112.symm, h122.symm⟩,
      ⟨h34, h53.symm, h63.symm, h73.symm, h83.symm, h93.symm, h103.symm, h113.symm, h123.symm⟩,
      ⟨h54.symm, h64.symm, h74.symm, h84.symm, h94.symm, h104.symm, h114.symm, h124.symm⟩,
      ⟨h56, fun h => ne_of_cn e01 e02 h12 h50 e15 (h ▸ e27),
            fun h => ne_of_cn e01 e02 h12 h50 e15 (h ▸ e28),
            fun h => ne_of_cn e01 e03 h13 h50 e15 (h ▸ e39),
            fun h => ne_of_cn e01 e03 h13 h50 e15 (h ▸ e310),
            fun h => ne_of_cn e01 e04 h14 h50 e15 (h ▸ e411),
            fun h => ne_of_cn e01 e04 h14 h50 e15 (h ▸ e412)⟩,
      ⟨fun h => ne_of_cn e01 e02 h12 h60 e16 (h ▸ e27),
       fun h => ne_of_cn e01 e02 h12 h60 e16 (h ▸ e28),
       fun h => ne_of_cn e01 e03 h13 h60 e16 (h ▸ e39),
       fun h => ne_of_cn e01 e03 h13 h60 e16 (h ▸ e310),
       fun h => ne_of_cn e01 e04 h14 h60 e16 (h ▸ e411),
       fun h => ne_of_cn e01 e04 h14 h60 e16 (h ▸ e412)⟩,
      ⟨h78, fun h => ne_of_cn e02 e03 h23 h70 e27 (h ▸ e39),
            fun h => ne_of_cn e02 e03 h23 h70 e27 (h ▸ e310),
            fun h => ne_of_cn e02 e04 h24 h70 e27 (h ▸ e411),
            fun h => ne_of_cn e02 e04 h24 h70 e27 (h ▸ e412)⟩,
      ⟨fun h => ne_of_cn e02 e03 h23 h80 e28 (h ▸ e39),
       fun h => ne_of_cn e02 e03 h23 h80 e28 (h ▸ e310),
       fun h => ne_of_cn e02 e04 h24 h80 e28 (h ▸ e411),
       fun h => ne_of_cn e02 e04 h24 h80 e28 (h ▸ e412)⟩,
      ⟨h910, fun h => ne_of_cn e03 e04 h34 h90 e39 (h ▸ e411),
             fun h => ne_of_cn e03 e04 h34 h90 e39 (h ▸ e412)⟩,
      ⟨fun h => ne_of_cn e03 e04 h34 h100 e310 (h ▸ e411),
       fun h => ne_of_cn e03 e04 h34 h100 e310 (h ▸ e412)⟩,
      h1112⟩
  let f (i : Nat) : V := l.getD i u12
  have hinj : ∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j :=
    fun i j hi hj eq => list_nodup_getD_inj l hnd u12 hi hj eq
  have hwf : checkGoalWF d4Tri0Goal = true := by decide
  have rf := goalLabelling_of_map ctx d4Tri0Goal hwf f hinj
    (fun p hp => by
      simp only [d4Tri0Goal, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact e01
      · exact e02
      · exact e03
      · exact e04
      · exact e15
      · exact e16
      · exact e27
      · exact e28
      · exact e39
      · exact e310
      · exact e411
      · exact e412)
    (fun _ hp => by simp [d4Tri0Goal] at hp)
    (fun _ _ hb => by simp [d4Tri0Goal] at hb)
  exact href f rf

theorem d4_tri0_card_ge_of_root {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N fmask : Nat} {gt : RT} {r0 : Nat}
    (ctx : Context G fmask)
    (hfm3 : Nat.testBit fmask 3 = true) (hfm4 : Nat.testBit fmask 4 = true)
    (hhi : ∃ v : V, 3 < G.degree v)
    (hr0 : ∃ gb0, gt.get r0 = some gb0 ∧ decodeGoal gb0 = d4Tri0Goal)
    (href : Fintype.card V ≤ N → ∀ gb, gt.get r0 = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False) :
    N + 1 ≤ Fintype.card V := by
  by_contra hlt
  have hN : Fintype.card V ≤ N := by omega
  obtain ⟨v0, hv0⟩ := hhi
  obtain ⟨v1, v2, v3, v4, e01, e02, e03, e04, h12, h13, h14, h23, h24, h34⟩ := exists_four_nbrs hv0
  have noE : ∀ {a b : V}, G.Adj v0 a → G.Adj v0 b → a ≠ b → ¬ G.Adj a b := fun ea eb hab eab =>
    no_c3_tri ctx hfm3 (G.ne_of_adj ea) (G.ne_of_adj eb) hab ea eab eb.symm
  obtain ⟨gb0, hgt0, hdec0⟩ := hr0
  have h0 := href hN gb0 hgt0
  dsimp only at h0; rw [hdec0] at h0
  exact d4_tri0_refute ctx hfm4 e01 e02 e03 e04 h12 h13 h14 h23 h24 h34
    (noE e01 e02 h12) (noE e01 e03 h13) (noE e01 e04 h14)
    (noE e02 e03 h23) (noE e02 e04 h24) (noE e03 e04 h34) h0

theorem d4_gen_card_ge_of_roots {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N : Nat} {gt : RT} {r2 r1 r0 : Nat}
    (ctx : Context G 0x110)
    (hhi : ∃ v : V, 3 < G.degree v)
    (hr2 : ∃ gb, gt.get r2 = some gb ∧ decodeGoal gb = d4Tri2Goal)
    (hr1 : ∃ gb, gt.get r1 = some gb ∧ decodeGoal gb = d4Tri1Goal)
    (hr0 : ∃ gb, gt.get r0 = some gb ∧ decodeGoal gb = d4Tri0Goal)
    (href2 : Fintype.card V ≤ N → ∀ gb, gt.get r2 = some gb →
      let g := decodeGoal gb; let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0; ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False)
    (href1 : Fintype.card V ≤ N → ∀ gb, gt.get r1 = some gb →
      let g := decodeGoal gb; let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0; ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False)
    (href0 : Fintype.card V ≤ N → ∀ gb, gt.get r0 = some gb →
      let g := decodeGoal gb; let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0; ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False) :
    N + 1 ≤ Fintype.card V := by
  by_contra hlt
  have hN : Fintype.card V ≤ N := by omega
  have hfm4 : Nat.testBit 0x110 4 = true := by decide
  obtain ⟨v0, hv0⟩ := hhi
  obtain ⟨w1, w2, w3, w4, ew1, ew2, ew3, ew4, hw12, hw13, hw14, hw23, hw24, hw34⟩ := exists_four_nbrs hv0
  have ne_of_cn : ∀ {a b z : V}, G.Adj v0 a → G.Adj v0 b → a ≠ b → z ≠ v0 →
      G.Adj a z → ¬ G.Adj b z := by
    intro a b z e0a e0b hab hz0 eaz ebz
    exact no_c4_quad ctx hfm4 (G.ne_of_adj e0a) hz0.symm (G.ne_of_adj e0b)
      (G.ne_of_adj eaz) hab (G.ne_of_adj ebz).symm e0a eaz ebz.symm e0b.symm
  have deg_in_N_le1 : ∀ {a b c : V}, G.Adj v0 a → G.Adj v0 b → G.Adj v0 c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b → ¬ G.Adj a c := by
    intro a b c ea eb ec hab hac hbc eab eac
    exact no_c4_quad ctx hfm4 (G.ne_of_adj eb) (G.ne_of_adj ea) (G.ne_of_adj ec)
      hab.symm hbc hac eb eab.symm eac ec.symm
  -- Helper given (a1, a2, a3, a4) with G.Adj a1 a2
  have submitEdge : ∀ (a1 a2 a3 a4 : V),
      G.Adj v0 a1 → G.Adj v0 a2 → G.Adj v0 a3 → G.Adj v0 a4 →
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      G.Adj a1 a2 → False := by
    intro a1 a2 a3 a4 e01 e02 e03 e04 h12 h13 h14 h23 h24 h34 e12
    have h01 := G.ne_of_adj e01
    have h02 := G.ne_of_adj e02
    have h03 := G.ne_of_adj e03
    have h04 := G.ne_of_adj e04
    have n13 : ¬ G.Adj a1 a3 := deg_in_N_le1 e01 e02 e03 h12 h13 h23 e12
    have n14 : ¬ G.Adj a1 a4 := deg_in_N_le1 e01 e02 e04 h12 h14 h24 e12
    have n23 : ¬ G.Adj a2 a3 := deg_in_N_le1 e02 e01 e03 h12.symm h23 h13 e12.symm
    have n24 : ¬ G.Adj a2 a4 := deg_in_N_le1 e02 e01 e04 h12.symm h24 h14 e12.symm
    obtain ⟨u5, e15, h50, h52⟩ := exists_third_nbr_ge3 (ctx.hmin a1) h02 e01.symm e12
    obtain ⟨u6, e26, h60, h61⟩ := exists_third_nbr_ge3 (ctx.hmin a2) h01 e02.symm e12.symm
    have h51 : u5 ≠ a1 := (G.ne_of_adj e15).symm
    have h53 : u5 ≠ a3 := fun h => n13 (h ▸ e15)
    have h54 : u5 ≠ a4 := fun h => n14 (h ▸ e15)
    have h62 : u6 ≠ a2 := (G.ne_of_adj e26).symm
    have h63 : u6 ≠ a3 := fun h => n23 (h ▸ e26)
    have h64 : u6 ≠ a4 := fun h => n24 (h ▸ e26)
    have h56 : u5 ≠ u6 := fun h => ne_of_cn e01 e02 h12 h50 e15 (h ▸ e26)
    by_cases e34 : G.Adj a3 a4
    · -- tri = 2 (k = 9)
      obtain ⟨u7, e37, h70, h74⟩ := exists_third_nbr_ge3 (ctx.hmin a3) h04 e03.symm e34
      obtain ⟨u8, e48, h80, h83⟩ := exists_third_nbr_ge3 (ctx.hmin a4) h03 e04.symm e34.symm
      have h71 : u7 ≠ a1 := fun h => n13 (h ▸ e37).symm
      have h72 : u7 ≠ a2 := fun h => n23 (h ▸ e37).symm
      have h73 : u7 ≠ a3 := (G.ne_of_adj e37).symm
      have h81 : u8 ≠ a1 := fun h => n14 (h ▸ e48).symm
      have h82 : u8 ≠ a2 := fun h => n24 (h ▸ e48).symm
      have h84 : u8 ≠ a4 := (G.ne_of_adj e48).symm
      let l : List V := [v0, a1, a2, a3, a4, u5, u6, u7, u8]
      have hnd : l.Nodup := by
        simp only [l, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
          not_false_eq_true, or_false, and_true]
        exact ⟨⟨h01, h02, h03, h04, h50.symm, h60.symm, h70.symm, h80.symm⟩,
          ⟨h12, h13, h14, h51.symm, h61.symm, h71.symm, h81.symm⟩,
          ⟨h23, h24, h52.symm, h62.symm, h72.symm, h82.symm⟩,
          ⟨h34, h53.symm, h63.symm, h73.symm, h83.symm⟩,
          ⟨h54.symm, h64.symm, h74.symm, h84.symm⟩,
          ⟨h56, fun h => ne_of_cn e01 e03 h13 h50 e15 (h ▸ e37),
                fun h => ne_of_cn e01 e04 h14 h50 e15 (h ▸ e48)⟩,
          ⟨fun h => ne_of_cn e02 e03 h23 h60 e26 (h ▸ e37),
           fun h => ne_of_cn e02 e04 h24 h60 e26 (h ▸ e48)⟩,
          fun h => ne_of_cn e03 e04 h34 h70 e37 (h ▸ e48)⟩
      let f (i : Nat) : V := l.getD i u8
      have hinj : ∀ ⦃i j⦄, i < 9 → j < 9 → f i = f j → i = j :=
        fun i j hi hj eq => list_nodup_getD_inj l hnd u8 hi hj eq
      have hwf : checkGoalWF d4Tri2Goal = true := by decide
      have rf := goalLabelling_of_map ctx d4Tri2Goal hwf f hinj
        (fun p hp => by
          simp only [d4Tri2Goal, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e01
          · exact e02
          · exact e03
          · exact e04
          · exact e12
          · exact e15
          · exact e26
          · exact e34
          · exact e37
          · exact e48)
        (fun _ hp => by simp [d4Tri2Goal] at hp)
        (fun _ _ hb => by simp [d4Tri2Goal] at hb)
      obtain ⟨gb2, hgt2, hdec2⟩ := hr2
      have h2 := href2 hN gb2 hgt2
      dsimp only at h2; rw [hdec2] at h2
      exact h2 f rf
    · -- tri = 1 (k = 11)
      obtain ⟨u7, u8, e37, e38, h70, h80, h78⟩ := exists_two_other_nbrs_ge3 (ctx.hmin a3) e03.symm
      obtain ⟨u9, u10, e49, e410, h90, h100, h910⟩ := exists_two_other_nbrs_ge3 (ctx.hmin a4) e04.symm
      have h71 : u7 ≠ a1 := fun h => n13 (h ▸ e37).symm
      have h72 : u7 ≠ a2 := fun h => n23 (h ▸ e37).symm
      have h73 : u7 ≠ a3 := (G.ne_of_adj e37).symm
      have h74 : u7 ≠ a4 := fun h => e34 (h ▸ e37)
      have h81 : u8 ≠ a1 := fun h => n13 (h ▸ e38).symm
      have h82 : u8 ≠ a2 := fun h => n23 (h ▸ e38).symm
      have h83 : u8 ≠ a3 := (G.ne_of_adj e38).symm
      have h84 : u8 ≠ a4 := fun h => e34 (h ▸ e38)
      have h91 : u9 ≠ a1 := fun h => n14 (h ▸ e49).symm
      have h92 : u9 ≠ a2 := fun h => n24 (h ▸ e49).symm
      have h93 : u9 ≠ a3 := fun h => e34 (h ▸ e49).symm
      have h94 : u9 ≠ a4 := (G.ne_of_adj e49).symm
      have h101 : u10 ≠ a1 := fun h => n14 (h ▸ e410).symm
      have h102 : u10 ≠ a2 := fun h => n24 (h ▸ e410).symm
      have h103 : u10 ≠ a3 := fun h => e34 (h ▸ e410).symm
      have h104 : u10 ≠ a4 := (G.ne_of_adj e410).symm
      let l : List V := [v0, a1, a2, a3, a4, u5, u6, u7, u8, u9, u10]
      have hnd : l.Nodup := by
        simp only [l, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
          not_false_eq_true, or_false, and_true]
        exact ⟨⟨h01, h02, h03, h04, h50.symm, h60.symm, h70.symm, h80.symm, h90.symm, h100.symm⟩,
          ⟨h12, h13, h14, h51.symm, h61.symm, h71.symm, h81.symm, h91.symm, h101.symm⟩,
          ⟨h23, h24, h52.symm, h62.symm, h72.symm, h82.symm, h92.symm, h102.symm⟩,
          ⟨h34, h53.symm, h63.symm, h73.symm, h83.symm, h93.symm, h103.symm⟩,
          ⟨h54.symm, h64.symm, h74.symm, h84.symm, h94.symm, h104.symm⟩,
          ⟨h56, fun h => ne_of_cn e01 e03 h13 h50 e15 (h ▸ e37),
                fun h => ne_of_cn e01 e03 h13 h50 e15 (h ▸ e38),
                fun h => ne_of_cn e01 e04 h14 h50 e15 (h ▸ e49),
                fun h => ne_of_cn e01 e04 h14 h50 e15 (h ▸ e410)⟩,
          ⟨fun h => ne_of_cn e02 e03 h23 h60 e26 (h ▸ e37),
           fun h => ne_of_cn e02 e03 h23 h60 e26 (h ▸ e38),
           fun h => ne_of_cn e02 e04 h24 h60 e26 (h ▸ e49),
           fun h => ne_of_cn e02 e04 h24 h60 e26 (h ▸ e410)⟩,
          ⟨h78, fun h => ne_of_cn e03 e04 h34 h70 e37 (h ▸ e49),
                fun h => ne_of_cn e03 e04 h34 h70 e37 (h ▸ e410)⟩,
          ⟨fun h => ne_of_cn e03 e04 h34 h80 e38 (h ▸ e49),
           fun h => ne_of_cn e03 e04 h34 h80 e38 (h ▸ e410)⟩,
          h910⟩
      let f (i : Nat) : V := l.getD i u10
      have hinj : ∀ ⦃i j⦄, i < 11 → j < 11 → f i = f j → i = j :=
        fun i j hi hj eq => list_nodup_getD_inj l hnd u10 hi hj eq
      have hwf : checkGoalWF d4Tri1Goal = true := by decide
      have rf := goalLabelling_of_map ctx d4Tri1Goal hwf f hinj
        (fun p hp => by
          simp only [d4Tri1Goal, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e01
          · exact e02
          · exact e03
          · exact e04
          · exact e12
          · exact e15
          · exact e26
          · exact e37
          · exact e38
          · exact e49
          · exact e410)
        (fun _ hp => by simp [d4Tri1Goal] at hp)
        (fun _ _ hb => by simp [d4Tri1Goal] at hb)
      obtain ⟨gb1, hgt1, hdec1⟩ := hr1
      have h1 := href1 hN gb1 hgt1
      dsimp only at h1; rw [hdec1] at h1
      exact h1 f rf
  by_cases c12 : G.Adj w1 w2
  · exact submitEdge w1 w2 w3 w4 ew1 ew2 ew3 ew4 hw12 hw13 hw14 hw23 hw24 hw34 c12
  by_cases c13 : G.Adj w1 w3
  · exact submitEdge w1 w3 w2 w4 ew1 ew3 ew2 ew4 hw13 hw12 hw14 hw23.symm hw34 hw24 c13
  by_cases c14 : G.Adj w1 w4
  · exact submitEdge w1 w4 w2 w3 ew1 ew4 ew2 ew3 hw14 hw12 hw13 hw24.symm hw34.symm hw23 c14
  by_cases c23 : G.Adj w2 w3
  · exact submitEdge w2 w3 w1 w4 ew2 ew3 ew1 ew4 hw23 hw12.symm hw24 hw13.symm hw34 hw14 c23
  by_cases c24 : G.Adj w2 w4
  · exact submitEdge w2 w4 w1 w3 ew2 ew4 ew1 ew3 hw24 hw12.symm hw23 hw14.symm hw34.symm hw13 c24
  by_cases c34 : G.Adj w3 w4
  · exact submitEdge w3 w4 w1 w2 ew3 ew4 ew1 ew2 hw34 hw13.symm hw23.symm hw14.symm hw24.symm hw12 c34
  obtain ⟨gb0, hgt0, hdec0⟩ := hr0
  have h0 := href0 hN gb0 hgt0
  dsimp only at h0; rw [hdec0] at h0
  exact d4_tri0_refute ctx hfm4 ew1 ew2 ew3 ew4 hw12 hw13 hw14 hw23 hw24 hw34
    c12 c13 c14 c23 c24 c34 h0

/-! Root Family 2: Depth-3 tree rooted at a deg >= 4 vertex (k = 29, girth >= 7) -/

def g7D4Par : Nat → Nat
  | 1 | 2 | 3 | 4 => 0
  | 5 | 6 => 1
  | 7 | 8 => 2
  | 9 | 10 => 3
  | 11 | 12 => 4
  | 13 | 14 => 5
  | 15 | 16 => 6
  | 17 | 18 => 7
  | 19 | 20 => 8
  | 21 | 22 => 9
  | 23 | 24 => 10
  | 25 | 26 => 11
  | 27 | 28 => 12
  | _ => 0

def g7D4TreeAdj (i j : Nat) : Bool :=
  (0 < j && j < 29 && g7D4Par j == i) || (0 < i && i < 29 && g7D4Par i == j)

def g7D4Goal : DecGoal :=
  { k := 29,
    edges := lexPairs 29 g7D4TreeAdj,
    nonedges := [],
    exact3 := 0 }

private theorem g7D4Par_l1 {i : Nat} (h1 : 1 ≤ i) (h2 : i < 5) : g7D4Par i = 0 := by
  match i with
  | 1 | 2 | 3 | 4 => rfl
  | 0 => omega
  | _ + 5 => omega

private theorem g7D4Par_l2 {i : Nat} (h1 : 5 ≤ i) (h2 : i < 13) :
    1 ≤ g7D4Par i ∧ g7D4Par i < 5 := by
  match i with
  | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
  | 0 | 1 | 2 | 3 | 4 => omega
  | _ + 13 => omega

private theorem g7D4Par_l3 {i : Nat} (h1 : 13 ≤ i) (h2 : i < 29) :
    5 ≤ g7D4Par i ∧ g7D4Par i < 13 := by
  match i with
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => decide
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => omega
  | _ + 29 => omega

private theorem g7D4Sib_lt :
    ∀ i : Fin 29, ∀ j : Fin 29, 0 < i.1 → i.1 < j.1 → g7D4Par i.1 = g7D4Par j.1 →
      (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 3) ∨ (i.1 = 1 ∧ j.1 = 4) ∨
      (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 2 ∧ j.1 = 4) ∨ (i.1 = 3 ∧ j.1 = 4) ∨
      (i.1 = 5 ∧ j.1 = 6) ∨ (i.1 = 7 ∧ j.1 = 8) ∨ (i.1 = 9 ∧ j.1 = 10) ∨ (i.1 = 11 ∧ j.1 = 12) ∨
      (i.1 = 13 ∧ j.1 = 14) ∨ (i.1 = 15 ∧ j.1 = 16) ∨ (i.1 = 17 ∧ j.1 = 18) ∨ (i.1 = 19 ∧ j.1 = 20) ∨
      (i.1 = 21 ∧ j.1 = 22) ∨ (i.1 = 23 ∧ j.1 = 24) ∨ (i.1 = 25 ∧ j.1 = 26) ∨ (i.1 = 27 ∧ j.1 = 28) := by decide +kernel

private theorem g7D4_tree_inj {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 0x178) (f : Nat → V)
    (hEdge : ∀ i, 0 < i → i < 29 → G.Adj (f i) (f (g7D4Par i)))
    (hSib : ∀ i j, 0 < i → i < 29 → 0 < j → j < 29 → i ≠ j → g7D4Par i = g7D4Par j → f i ≠ f j)
    (hGrand : ∀ i, 0 < i → i < 29 → 0 < g7D4Par i → f i ≠ f (g7D4Par (g7D4Par i))) :
    ∀ ⦃i j⦄, i < 29 → j < 29 → f i = f j → i = j := by
  have hfm3 : Nat.testBit 0x178 3 = true := by decide
  have hfm4 : Nat.testBit 0x178 4 = true := by decide
  have hfm5 : Nat.testBit 0x178 5 = true := by decide
  have hfm6 : Nat.testBit 0x178 6 = true := by decide
  have h01 : ∀ ⦃i j⦄, i < 5 → j < 5 → f i = f j → i = j := by
    intro i j hi hj eq
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · subst hi0
      have e := hEdge j (by omega) (by omega)
      rw [g7D4Par_l1 (by omega) hj, ← eq] at e; exact (G.irrefl e).elim
    · subst hj0
      have e := hEdge i (by omega) (by omega)
      rw [g7D4Par_l1 (by omega) hi, eq] at e; exact (G.irrefl e).elim
    · by_contra hne
      exact hSib i j (by omega) (by omega) (by omega) (by omega) hne
        (by rw [g7D4Par_l1 (by omega) hi, g7D4Par_l1 (by omega) hj]) eq
  have h2_lt1 : ∀ ⦃x y⦄, 5 ≤ x → x < 13 → y < 5 → f x ≠ f y := by
    intro x y hx1 hx2 hy eq
    set px := g7D4Par x with hpx_def
    have hpx := g7D4Par_l2 hx1 hx2
    have e_xpx : G.Adj (f x) (f px) := hEdge x (by omega) (by omega)
    have e_px0 : G.Adj (f px) (f 0) := by
      have := hEdge px (by omega) (by omega); rwa [g7D4Par_l1 hpx.1 hpx.2] at this
    by_cases hy0 : y = 0
    · subst hy0
      have hg := hGrand x (by omega) (by omega) (by omega)
      rw [← hpx_def, g7D4Par_l1 hpx.1 hpx.2] at hg
      exact hg eq
    · by_cases hypx : y = px
      · subst hypx; rw [eq] at e_xpx; exact G.irrefl e_xpx
      · have e_y0 : G.Adj (f y) (f 0) := by
          have := hEdge y (by omega) (by omega); rwa [g7D4Par_l1 (by omega) hy] at this
        have n0px : f 0 ≠ f px := fun h => by have := h01 (by omega) hpx.2 h; omega
        have n0y : f 0 ≠ f y := fun h => by have := h01 (by omega) hy h; omega
        have npxy : f px ≠ f y := fun h => hypx (h01 hpx.2 hy h).symm
        exact no_c3_tri ctx hfm3 n0px n0y npxy e_px0.symm (eq ▸ e_xpx.symm) e_y0
  have h22 : ∀ ⦃x y⦄, 5 ≤ x → x < 13 → 5 ≤ y → y < 13 → x ≠ y → f x ≠ f y := by
    intro x y hx1 hx2 hy1 hy2 hxy eq
    set px := g7D4Par x
    set py := g7D4Par y
    have hpx := g7D4Par_l2 hx1 hx2
    have hpy := g7D4Par_l2 hy1 hy2
    by_cases hp : px = py
    · exact hSib x y (by omega) (by omega) (by omega) (by omega) hxy hp eq
    · have e_xpx : G.Adj (f x) (f px) := hEdge x (by omega) (by omega)
      have e_ypy : G.Adj (f y) (f py) := hEdge y (by omega) (by omega)
      have e_px0 : G.Adj (f px) (f 0) := by
        have := hEdge px (by omega) (by omega); rwa [g7D4Par_l1 hpx.1 hpx.2] at this
      have e_py0 : G.Adj (f py) (f 0) := by
        have := hEdge py (by omega) (by omega); rwa [g7D4Par_l1 hpy.1 hpy.2] at this
      have n0px : f 0 ≠ f px := fun h => by have := h01 (by omega) hpx.2 h; omega
      have n0py : f 0 ≠ f py := fun h => by have := h01 (by omega) hpy.2 h; omega
      have npxpy : f px ≠ f py := fun h => hp (h01 hpx.2 hpy.2 h)
      exact no_c4_quad ctx hfm4 n0px (h2_lt1 hx1 hx2 (by omega)).symm n0py
        (h2_lt1 hx1 hx2 hpx.2).symm npxpy (h2_lt1 hx1 hx2 hpy.2)
        e_px0.symm e_xpx.symm (eq ▸ e_ypy) e_py0
  have h012 : ∀ ⦃i j⦄, i < 13 → j < 13 → f i = f j → i = j := by
    intro i j hi hj eq
    by_cases ci : i < 5 <;> by_cases cj : j < 5
    · exact h01 ci cj eq
    · exact (h2_lt1 (by omega) hj ci eq.symm).elim
    · exact (h2_lt1 (by omega) hi cj eq).elim
    · by_contra hne; exact h22 (by omega) hi (by omega) hj hne eq
  have h3_lt2 : ∀ ⦃x y⦄, 13 ≤ x → x < 29 → y < 13 → f x ≠ f y := by
    intro x y hx1 hx2 hy eq
    set px := g7D4Par x with hpx_def
    have hpx : 5 ≤ px ∧ px < 13 := g7D4Par_l3 hx1 hx2
    set gx := g7D4Par px with hgx_def
    have hgx : 1 ≤ gx ∧ gx < 5 := g7D4Par_l2 hpx.1 hpx.2
    have e_xpx : G.Adj (f x) (f px) := hEdge x (by omega) (by omega)
    have e_pxgx : G.Adj (f px) (f gx) := hEdge px (by omega) (by omega)
    have e_gx0 : G.Adj (f gx) (f 0) := by
      have := hEdge gx (by omega) (by omega); rwa [g7D4Par_l1 hgx.1 hgx.2] at this
    have ne12 : ∀ {a b}, a < 13 → b < 13 → a ≠ b → f a ≠ f b := fun ha hb hab h => hab (h012 ha hb h)
    by_cases hy0 : y = 0
    · subst hy0
      exact no_c3_tri ctx hfm3 (ne12 (by omega) (by omega) (by omega))
        (ne12 (by omega) (by omega) (by omega)) (ne12 (by omega) (by omega) (by omega))
        e_gx0.symm e_pxgx.symm (eq ▸ e_xpx.symm)
    · by_cases hy5 : y < 5
      · by_cases hygx : y = gx
        · subst hygx
          have hg := hGrand x (by omega) (by omega) (by omega)
          rw [← hpx_def, ← hgx_def] at hg; exact hg eq
        · have e_y0 : G.Adj (f y) (f 0) := by
            have := hEdge y (by omega) (by omega); rwa [g7D4Par_l1 (by omega) hy5] at this
          exact no_c4_quad ctx hfm4 (ne12 (by omega) (by omega) (by omega))
            (ne12 (by omega) (by omega) (by omega)) (ne12 (by omega) (by omega) (by omega))
            (ne12 (by omega) (by omega) (by omega)) (ne12 (by omega) (by omega) (Ne.symm hygx))
            (ne12 (by omega) (by omega) (by omega))
            e_gx0.symm e_pxgx.symm (eq ▸ e_xpx.symm) e_y0
      · by_cases hypx : y = px
        · subst hypx; rw [eq] at e_xpx; exact G.irrefl e_xpx
        · set gy := g7D4Par y
          have hgy : 1 ≤ gy ∧ gy < 5 := g7D4Par_l2 (by omega) hy
          have e_ygy : G.Adj (f y) (f gy) := hEdge y (by omega) (by omega)
          by_cases hgxy : gx = gy
          · exact no_c3_tri ctx hfm3 (ne12 (by omega) (by omega) (by omega))
              (ne12 (by omega) (by omega) (by omega)) (ne12 (by omega) (by omega) (Ne.symm hypx))
              e_pxgx.symm (eq ▸ e_xpx.symm) (hgxy ▸ e_ygy)
          · have e_gy0 : G.Adj (f gy) (f 0) := by
              have := hEdge gy (by omega) (by omega); rwa [g7D4Par_l1 hgy.1 hgy.2] at this
            exact no_c5_pent ctx hfm5
              (ne12 (by omega) (by omega) (by omega)) (ne12 (by omega) (by omega) (by omega))
              (ne12 (by omega) (by omega) (by omega)) (ne12 (by omega) (by omega) (by omega))
              (ne12 (by omega) (by omega) (by omega)) (ne12 (by omega) (by omega) (by omega))
              (ne12 (by omega) (by omega) hgxy) (ne12 (by omega) (by omega) (Ne.symm hypx))
              (ne12 (by omega) (by omega) (by omega)) (ne12 (by omega) (by omega) (by omega))
              e_gx0.symm e_pxgx.symm (eq ▸ e_xpx.symm) e_ygy e_gy0
  have h33 : ∀ ⦃x y⦄, 13 ≤ x → x < 29 → 13 ≤ y → y < 29 → x ≠ y → f x ≠ f y := by
    intro x y hx1 hx2 hy1 hy2 hxy eq
    set px := g7D4Par x
    set py := g7D4Par y
    have hpx : 5 ≤ px ∧ px < 13 := g7D4Par_l3 hx1 hx2
    have hpy : 5 ≤ py ∧ py < 13 := g7D4Par_l3 hy1 hy2
    by_cases hp : px = py
    · exact hSib x y (by omega) (by omega) (by omega) (by omega) hxy hp eq
    · set gx := g7D4Par px
      set gy := g7D4Par py
      have hgx : 1 ≤ gx ∧ gx < 5 := g7D4Par_l2 hpx.1 hpx.2
      have hgy : 1 ≤ gy ∧ gy < 5 := g7D4Par_l2 hpy.1 hpy.2
      have e_xpx : G.Adj (f x) (f px) := hEdge x (by omega) (by omega)
      have e_ypy : G.Adj (f y) (f py) := hEdge y (by omega) (by omega)
      have e_pxgx : G.Adj (f px) (f gx) := hEdge px (by omega) (by omega)
      have e_pygy : G.Adj (f py) (f gy) := hEdge py (by omega) (by omega)
      have ne12 : ∀ {a b}, a < 13 → b < 13 → a ≠ b → f a ≠ f b := fun ha hb hab h => hab (h012 ha hb h)
      by_cases hgg : gx = gy
      · exact no_c4_quad ctx hfm4
          (ne12 (by omega) (by omega) (by omega)) (h3_lt2 hx1 hx2 (by omega)).symm
          (ne12 (by omega) (by omega) (by omega)) (h3_lt2 hx1 hx2 hpx.2).symm
          (ne12 (by omega) (by omega) hp) (h3_lt2 hx1 hx2 hpy.2)
          e_pxgx.symm e_xpx.symm (eq ▸ e_ypy) (hgg ▸ e_pygy)
      · have e_gx0 : G.Adj (f gx) (f 0) := by
          have := hEdge gx (by omega) (by omega); rwa [g7D4Par_l1 hgx.1 hgx.2] at this
        have e_gy0 : G.Adj (f gy) (f 0) := by
          have := hEdge gy (by omega) (by omega); rwa [g7D4Par_l1 hgy.1 hgy.2] at this
        exact no_c6_hex ctx hfm6
          (ne12 (by omega) (by omega) (by omega)) (ne12 (by omega) (by omega) (by omega))
          (h3_lt2 hx1 hx2 (by omega)).symm (ne12 (by omega) (by omega) (by omega))
          (ne12 (by omega) (by omega) (by omega))
          (ne12 (by omega) (by omega) (by omega)) (h3_lt2 hx1 hx2 (by omega)).symm
          (ne12 (by omega) (by omega) (by omega)) (ne12 (by omega) (by omega) hgg)
          (h3_lt2 hx1 hx2 hpx.2).symm (ne12 (by omega) (by omega) hp)
          (ne12 (by omega) (by omega) (by omega))
          (h3_lt2 hx1 hx2 hpy.2) (h3_lt2 hx1 hx2 (by omega))
          (ne12 (by omega) (by omega) (by omega))
          e_gx0.symm e_pxgx.symm e_xpx.symm (eq ▸ e_ypy) e_pygy e_gy0
  intro i j hi hj eq
  by_cases ci : i < 13 <;> by_cases cj : j < 13
  · exact h012 ci cj eq
  · exact (h3_lt2 (by omega) hj ci eq.symm).elim
  · exact (h3_lt2 (by omega) hi cj eq).elim
  · by_contra hne; exact h33 (by omega) hi (by omega) hj hne eq

theorem g7_d4_card_ge_of_root {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {N : Nat} {gt : RT} {r0 : Nat}
    (ctx : Context G 0x178)
    (hhi : ∃ v : V, 3 < G.degree v)
    (hr0 : ∃ gb0, gt.get r0 = some gb0 ∧ decodeGoal gb0 = g7D4Goal)
    (href : Fintype.card V ≤ N → ∀ gb, gt.get r0 = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False) :
    N + 1 ≤ Fintype.card V := by
  by_contra hlt
  have hN : Fintype.card V ≤ N := by omega
  obtain ⟨v0, hv0⟩ := hhi
  obtain ⟨u1, u2, u3, u4, e01, e02, e03, e04, h12, h13, h14, h23, h24, h34⟩ := exists_four_nbrs hv0
  obtain ⟨u5, u6, e15, e16, h50, h60, h56⟩ := exists_two_other_nbrs_ge3 (ctx.hmin u1) e01.symm
  obtain ⟨u7, u8, e27, e28, h70, h80, h78⟩ := exists_two_other_nbrs_ge3 (ctx.hmin u2) e02.symm
  obtain ⟨u9, u10, e39, e310, h90, h100, h910⟩ := exists_two_other_nbrs_ge3 (ctx.hmin u3) e03.symm
  obtain ⟨u11, u12, e411, e412, h110, h120, h1112⟩ := exists_two_other_nbrs_ge3 (ctx.hmin u4) e04.symm
  obtain ⟨u13, u14, e513, e514, h131, h141, h1314⟩ := exists_two_other_nbrs_ge3 (ctx.hmin u5) e15.symm
  obtain ⟨u15, u16, e615, e616, h151, h161, h1516⟩ := exists_two_other_nbrs_ge3 (ctx.hmin u6) e16.symm
  obtain ⟨u17, u18, e717, e718, h172, h182, h1718⟩ := exists_two_other_nbrs_ge3 (ctx.hmin u7) e27.symm
  obtain ⟨u19, u20, e819, e820, h192, h202, h1920⟩ := exists_two_other_nbrs_ge3 (ctx.hmin u8) e28.symm
  obtain ⟨u21, u22, e921, e922, h213, h223, h2122⟩ := exists_two_other_nbrs_ge3 (ctx.hmin u9) e39.symm
  obtain ⟨u23, u24, e1023, e1024, h233, h243, h2324⟩ := exists_two_other_nbrs_ge3 (ctx.hmin u10) e310.symm
  obtain ⟨u25, u26, e1125, e1126, h254, h264, h2526⟩ := exists_two_other_nbrs_ge3 (ctx.hmin u11) e411.symm
  obtain ⟨u27, u28, e1227, e1228, h274, h284, h2728⟩ := exists_two_other_nbrs_ge3 (ctx.hmin u12) e412.symm
  let f : Nat → V
    | 0 => v0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4
    | 5 => u5 | 6 => u6 | 7 => u7 | 8 => u8 | 9 => u9 | 10 => u10 | 11 => u11 | 12 => u12
    | 13 => u13 | 14 => u14 | 15 => u15 | 16 => u16 | 17 => u17 | 18 => u18 | 19 => u19 | 20 => u20
    | 21 => u21 | 22 => u22 | 23 => u23 | 24 => u24 | 25 => u25 | 26 => u26 | 27 => u27 | _ => u28
  have hEdge : ∀ i, 0 < i → i < 29 → G.Adj (f i) (f (g7D4Par i)) := by
    intro i hi0 hi29
    match i with
    | 0 => omega
    | 1 => exact e01.symm
    | 2 => exact e02.symm
    | 3 => exact e03.symm
    | 4 => exact e04.symm
    | 5 => exact e15.symm
    | 6 => exact e16.symm
    | 7 => exact e27.symm
    | 8 => exact e28.symm
    | 9 => exact e39.symm
    | 10 => exact e310.symm
    | 11 => exact e411.symm
    | 12 => exact e412.symm
    | 13 => exact e513.symm
    | 14 => exact e514.symm
    | 15 => exact e615.symm
    | 16 => exact e616.symm
    | 17 => exact e717.symm
    | 18 => exact e718.symm
    | 19 => exact e819.symm
    | 20 => exact e820.symm
    | 21 => exact e921.symm
    | 22 => exact e922.symm
    | 23 => exact e1023.symm
    | 24 => exact e1024.symm
    | 25 => exact e1125.symm
    | 26 => exact e1126.symm
    | 27 => exact e1227.symm
    | 28 => exact e1228.symm
    | _ + 29 => omega
  have hSib : ∀ i j, 0 < i → i < 29 → 0 < j → j < 29 → i ≠ j → g7D4Par i = g7D4Par j → f i ≠ f j := by
    have hSibLt : ∀ i j, 0 < i → i < 29 → j < 29 → i < j → g7D4Par i = g7D4Par j → f i ≠ f j := by
      intro i j hi0 hi29 hj29 hij hpar
      rcases g7D4Sib_lt ⟨i, hi29⟩ ⟨j, hj29⟩ hi0 hij hpar with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h12
      · exact h13
      · exact h14
      · exact h23
      · exact h24
      · exact h34
      · exact h56
      · exact h78
      · exact h910
      · exact h1112
      · exact h1314
      · exact h1516
      · exact h1718
      · exact h1920
      · exact h2122
      · exact h2324
      · exact h2526
      · exact h2728
    intro i j hi0 hi29 hj0 hj29 hij hpar
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hSibLt i j hi0 hi29 hj29 hlt hpar
    · exact (hSibLt j i hj0 hj29 hi29 hgt hpar.symm).symm
  have hGrand : ∀ i, 0 < i → i < 29 → 0 < g7D4Par i → f i ≠ f (g7D4Par (g7D4Par i)) := by
    intro i hi0 hi29 hp0
    match i with
    | 0 | 1 | 2 | 3 | 4 => simp [g7D4Par] at hp0
    | 5 => exact h50
    | 6 => exact h60
    | 7 => exact h70
    | 8 => exact h80
    | 9 => exact h90
    | 10 => exact h100
    | 11 => exact h110
    | 12 => exact h120
    | 13 => exact h131
    | 14 => exact h141
    | 15 => exact h151
    | 16 => exact h161
    | 17 => exact h172
    | 18 => exact h182
    | 19 => exact h192
    | 20 => exact h202
    | 21 => exact h213
    | 22 => exact h223
    | 23 => exact h233
    | 24 => exact h243
    | 25 => exact h254
    | 26 => exact h264
    | 27 => exact h274
    | 28 => exact h284
    | _ + 29 => omega
  have hinj := g7D4_tree_inj ctx f hEdge hSib hGrand
  obtain ⟨gb0, hgt0, hdec0⟩ := hr0
  have hwf0 : checkGoalWF g7D4Goal = true := by decide
  have rf := goalLabelling_of_map ctx g7D4Goal hwf0 f hinj
    (fun p hp => by
      obtain ⟨_, _, _, hpred⟩ := mem_lexPairs hp
      unfold g7D4TreeAdj at hpred
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpred
      rcases hpred with ⟨⟨hb0, hb29⟩, hpar⟩ | ⟨⟨ha0, ha29⟩, hpar⟩
      · rw [← hpar]; exact (hEdge p.2 hb0 hb29).symm
      · rw [← hpar]; exact hEdge p.1 ha0 ha29)
    (fun _ hp => by simp [g7D4Goal] at hp)
    (fun _ _ hb => by simp [g7D4Goal] at hb)
  have href0 := href hN gb0 hgt0
  dsimp only at href0; rw [hdec0] at href0
  exact href0 f rf

end RootEmbeddings

section H1Certs

private def g6_gt : RT := open RT in
(n (n (n (n (l 0x185d85934113d03d239139435235830f30d3182d52ce2d52902942532512121d31941551160d60970570000719) (l 0x144d430e30d3142d02cf2d429229128f24d25020d2111ce1d218e19014f1110d20930530000615) (l 0x185923d03d83933903983543513583173153112cf2d42902952512532122121d31941551160d60970570000719) (l 0x1a55349645a41441141a3d73d23da3993983923513543133132d42952552161d61971571180d8099059000071b)) (n (l 0x185d85994d94544123d03d239139835534e35931830f3152d02d42932912522131d41951561160d7097059000075a) (l 0x123d13d83913903983563523583173133182d52d42d328f2942502552102171d61d11921531150d40960570000759) (l 0x175114173d53d03d73963923983573533523103132d12d82912922532141d41951551160d609805800006d9) (l 0x184934934114193d43d03d83953913983563543593183173112d928b2922532141d51951561160d7097059000075a)) (n (l 0x1a6134944534524143d539038f39a35734f35a31931031a2d62d52d72912962522532141d51961571180d809905900007db) (l 0x172161d61995524514163d33d03d93973903993533523593183143142d12d22932542151d51961561170d7098058000c71a) (l 0x1545441341141a3d73d13da39339239a35835435a3193163152d22d62922932542151d61971571180d8099059000079b) (l 0x1a5d345245441241a3d43d33da39839539a3593563553103162d12d22932542151d61971571180d8099059000075b)) (n (l 0x1a59a4d34944574183d13d03da39539039a3593513543123152d22d32942552161d61971571180d8099059000075b) (l 0x154114173d33d03d639439239a35435335a31831131a2d92d22da2962952912522092171d41d81931951561170d8099059000085b) (l 0x183195924114193d53d13d93973933993583543533103142d12d52922922532141d51961561170d7098058000471a) e)) (n (n (l 0x1a5da4944534584134193d43d639539a35134e35a31030f3152d22d62922932542161d51971571180d8099059000079b) (l 0x164514153d43d03da39739039a35435235a31831331a2d92d52d32912932522582122171d61d41951561170d8099059000081b) (l 0x1a4d54934574143d13d03da39839039a35935235a3163143152d12d62922932542151d61971571180d8099059000079b) (l 0x152d42d22920d20920520164563d23d639339039635535434f3102cc2d02912512121d21931531140d4095055001c5d7)) (n (l 0x185184d54163d13d83923903983573513513103122cf2d22932532141d41951551160d60970570000699) (l 0x144134193d33d23d93953913993563543593183173112d02d22912952522532141d51961561170d7098058000075a) (l 0x1a5144954514173d03d339238f39a35935035a31631331a2d82d52d32912962522542151d61971571180d809905900007db) (l 0x170160194934944534594154144193d73d63da39939839a3513523132d42952552161d61971571180d809a05a000871b)) (n (l 0x130d30940540174974533d03d439039735534e35731630f3112d02d12922522131d31941541150d50960560010658) (l 0x164d14103d639438f3963523513573163153122cf2d72902912522131d31941541150d50970570000698) (l 0x1931731631a55349645441341141a3d73d13da39839239a3593543523152cc2d32942552161d61971571180d8099059000c75b) (l 0x1951349945545245941741641a3d93d83da3933923533142d42952552161d61971571180d809a05a00006db)) (n (l 0x102123d23923103122d12cd2cc28d24a24d20e1ce18f14f1100d009105100044d3) (l 0x171595534114123d739438f39935834f3593163113192d42d32d22912952502562122131d41951561170d7098058000479a) (l 0x1a59345741241141a3d43d23da39839339a3593553543113152d22d32942552161d61971571180d8099059000075b) e)) (n (n (l 0x140540164d64913d038f39435035631130d3162d52ce2cf2902512121d21931531140d40950550008617) (l 0x134524584153d43d03da39639039a35435235a31731331a2d92d52d62912972522532141d51961571180d809905900007db) (l 0x164d639038f3963543513563153123112cf2d229028f2502111d21931531140d40950550000617) (l 0x124114193d33d03d83953913983543523583163133192d82d72d42912962552522131d41951561170d7099059000079a)) (n (l 0x195da59a5594d94584124123d13da39438f39a3593503543133112d22932542151d51961561170d7098058000075b) (l 0x1449434e3543113103142d32cf2cd28f24a25020e2111ce1cf1911501120d209305300005d5) (l 0x195d24114133d23d93933913993553543593183163162cf2d42902952512522131d41951561170d7098058000075a) (l 0x1a59345541441141a3d43d23da39739339a3593583523113152d22d32942552161d61971571180d8099059000075b)) (n (l 0x184d84944153d139038f39835634f3583173103122d12d32912922532141d41951551160d609705700006d9) (l 0xc0cc08c04c0195154124114193d63d13d93933923993583573533113122d32942542151d51961561170d709805800106da) (l 0x163153132930d30930530174973d33d03d73943913973563553513103102d12922522131d31941541150d5096056001c618) (l 0xc10b10a0c90c8087086045044003002001000030d)) (n (l 0x112134133d331130d3132d22ce2ce28d28d24e20f1cf1901501110d10920520004514) (l 0x122d75923d739138f3973533503573153143102d128b29424f2552102131d21d11921531140d509605600046d8) (l 0x185114183d53d03d83933923983573563523103132d12d12922532141d41951551160d60970570000699) e)) (n (n (l 0x165565113d03d034e35631130e3162d32d22d228d29324e24f2101d11921531140d40950550000657) (l 0x133d23d73923903973533513573153143182d72d62d42902952502562112181cf1d81911921531140d50960580000799) (l 0x174913d038f39735534e3573163113172d42d32d228f2932502542102111d21931541150d509605600006d8) (l 0x150d50950550184114183d43d33d83953923983573563503122cc2d32912942512522131d41951551160d609705700106d9)) (n (l 0x195d34524183d439038f39935335035931530f3192d62d42d22912952512562122131d41951561170d7098058000079a) (l 0x184d14103d439238f39835634f3583123113182d72d52d52902942532512121d31941551160d60970570000719) (l 0x185514183d23d03d83943933983573563513122cc2d32902942512522131d41951551160d609705700006d9) (l 0x1a4924534114153d43d03da39639339a35735435a3193183162d12d72952922532141d51961571180d8099059000079b)) (n (l 0x184d84944114153d13d839638f3983573503513122cc2d22932532141d41951551160d60970570000699) (l 0x1649639338f3963513503563153143102cf2d128f2902512121d21931531140d40950550000617) (l 0x194924133d03d439138f3993553513593163133192d82d72d62902972512552142121d31941551160d7098058000079a) e) (n (l 0x123d03d83913903983533523583163153182d72d42d428f2932502552112161d11d21931541160d50970570000759) (l 0x195164524153d038f39935734e3593133123192d82d12d328f2932512542102161d21d71951941551160d709805800007da) (l 0x1a4d44974534153d43d03da39839139a35935235a3163153122d12d62902932542151d61971571180d8099059000079b) e))) (n (n (n (l 0x195995574524114133d23d839339935034e35931430f3142d12d22932542151d51961561170d7098058000071a) (l 0x134924163d03d739138f39535435135a31431031a2d82d12da29629329a2592552592122181d71d31941551160d7098059000085b) (l 0x195974114193d43d13d93953933993583523523142cc2d32902952512532122141d51961561170d7098058000075a) (l 0x132940d30d40930940530540130174973d33d03d73943913973563553513103102d12922522131d31941541150d50960560024618)) (n (l 0x1a5da5544984534133d13d939239039a35434f35a3163103152d22d62912932542151d61971571180d8099059000079b) (l 0x134124183d23d13d83943933983573553593183163162d12d52942992502592112121d31941551160d7097059000079a) (l 0x172994d24544113d03d939538f3993573523593183163132d12d62902952542522131d41951561170d7098058000475a) (l 0x184524534124193d43d03d83953933983563543593183173112d22932542151d51961561170d7099059000071a)) (n (l 0x1a5d44924554133d13d03da39839039a35935135a3163133162d22d52942932542151d61971571180d8099059000079b) (l 0x141964d038f39635434f3563113103162d52d22d228e29124f2502111d21931531140d40950550004657) (l 0x162da49349645441341141a3d73d13da39839439a3593553523152cc2d32942552161d61971571180d8099059000475b) (l 0x1a59345245a41541241a3d73d43da3993983943513553133122d32942552161d61971571180d8099059000071b)) (n (l 0x1835a55a4d649745841241141a3d43d13da39939239335430d3132d42952552161d61971571180d8099059000471b) (l 0x164913cf39635434e3563153103162d32d12ce29024a25220f2131d01d11921531140d40950550000697) (l 0x1a4d44554133d13d03d839239039a35935235a31531431a2d72d62d62912972522532141d51961571180d809905900007db) e)) (n (n (l 0x1a59a5574524544134183d33d939439a34f34e35a3113103152d22d62922932542161d51971571180d8099059000079b) (l 0x143d33d03d83963903983533523583153113182d72d42d029124a2522112151d21d31941551160d60970570000759) (l 0x1a51649345741141a3d83d03da39939239a3553533543113152d22d32942552161d61971571180d8099059000075b) (l 0x122930d20d30920930520530120164563d23d639339039635535434f3102cc2d02912512121d21931531140d409505500245d7)) (n (l 0x164d649438f39635534f3563113103102ce2d128f2902512121d21931531140d40950550000617) (l 0x134124193d23d13d93973933993563553593183143142d02d52912962512522131d41951561170d7098058000075a) (l 0x1a5534944514163d23d03da39739039a35835335a3193143132d12d52922942552161d61971571180d8099059000079b) (l 0x173163153143150d40d50940950540550140184584134124183d53d43d839739639135230d3112d22932532141d41951551160d60970570030659)) (n (l 0x1a49449a4554584193d339038f39a35634f35a3173103132d12d32922962542572152141d51961571180d809905900007db) (l 0x1a5534974524143d13d03da39939039a35435335a3183163152d12d62922932542151d61971571180d8099059000079b) (l 0x172952995124554114193d63d03d93973923993583533533113122d32942542151d51961561170d709805800086da) (l 0x1935835735635a4d449a45545245a41741641a3d93d83d339434e3523132d42952552161d61971571180d809905900106db)) (n (l 0x113d13913112d02cd2cc28c24d20920a1cd18e14e10f0cf0900500000492) (l 0x1755245138f39735634e3573133103172d42d22d028f29324f2542102111d21931541150d509605600006d8) (l 0x163162d74d73d43d03d73953913973563523503112cc2d22902912522131d31941541150d50960560008658) e)) (n (n (l 0x124123d22d12cc2d228e28d28d24c24e20c20d1ce18f14f1100d00910510000513) (l 0x172d745441341141a3d83d13da39339239a35935435a3163153152d22d62922932542161d51971571180d8099059000479b) (l 0x1549539039535334f35531431130e2cf28b29125024f2101d11921521130d309405400005d6) (l 0x124114193d53d13d93933923993563543593183173142d02d32912962552522131d41951561170d7098058000075a)) (n (l 0x175575184984163d13d139039735334e35831730f3132d22d02912522131d41941551150d609605800006d9) (l 0x1a5934974543d13d03d539239039a35835035a31531431a2d92d32d62912972522532141d51961571180d809905900007db) (l 0x1955345245a4143d33d03d939439239935735635a3193183152d02d62912972522532141d51961571180d809a05a00007db) (l 0x185114183d53d13d83933923983573563523103132d02d12922532141d41951551160d60970570000699)) (n (l 0x1a59a4934974584143d13d03da39539039a3593513543123152d32d32942552161d61971571180d8099059000075b) (l 0x1445438e35431030f3142d32d22cf28d29024d24e20f1d01911511120d20930530000595) (l 0x142d32ca21545538f3953523503553143133102cf2ce28f2502111d11921521130d3094054000c596) e) (n (l 0x133d03d83923903983543513583153133182d72d62d128f2952502522112141d21d31941551160d60970570000759) (l 0x1a61349445941a3d63d03da39539139a3573523523113152d02d62932972542532141d51961571180d8099059000079b) (l 0x162952985124554114183d63d23d83973933993583503533113192d22d32942542151d51961561170d7099059000871a) e)) (n (n (l 0x144d448e35430f30d3142d12d02ce28f24a25020d2111ce1cf1901511120d209305300005d5) (l 0x133d23d83923913983543503583153133182d72d62d028f2912502542112161d51d21931541150d60970570000759) (l 0x175103d739538f3973533523573163113112cf2d22902932502512121d31941541150d50960560000698) (l 0x1345245a41641241a3d43d33da39739539a3593583553113142d22d32942552161d61971571180d8099059000075b)) (n (l 0x1a6554d44524143d639038f39335235135a31531031a2d72cf2da2982962972512582122131d41951561170d8099059000081b) (l 0x195524533d13d03d63943903993573503593143133192d82d22d52912922532141d51961561170d7098058000075a) (l 0x1831a55449745241141a3d83d03da39939339a3563543533152cc2d32922962512542151d61971571180d8099059000479b) (l 0x1a51245541341141a3d63d33da39739239a3593583543113162d52d22932542151d61971571180d8099059000075b)) (n (l 0x1a59a4d34944574183d13d03da39539139a3593503543123152d22d32942552161d61971571180d8099059000075b) (l 0x195d24534153d239038f39435335135931430f3192d62d02d92982912962552522131d41951561170d7098058000079a) (l 0x194d24143d13d03d93953913993573523593183163132d02d62912952542522131d41951561170d7098058000075a) e) (n (l 0x134514183d23d03d83943933983573563593183153142d02d52922992512592122131d41951561160d7097059000079a) (l 0x1a6554974544163d43d539039a35634e35a31331231a2d82d12d329029325125820f2171d21d41951561170d8099059000081b) (l 0x1a55349645441341a3d73d13da39839239a3593543523113152d02d32942552161d61971571180d8099059000075b) e))) (n (n (n (l 0x175575113d03d239039635135730e30d3172d32cf2d32922902512121d31941541150d50960560000698) (l 0x164114153d23d03d439339139a35735135a31431231a2d82d52da2992932982522572162131d41951561170d8099059000081b) (l 0x163161d85564183d23d03d83973913983543533513122cc2d42902932512522131d41951551160d609705700086d9) (l 0x120d209205201545538f3953523503553143133102cf2ce28f2502111d11921521130d30940540010596)) (n (l 0x175575113d639039735234f3573133103102cf2d228e2932512512121d31941541150d50960560000698) (l 0x183d33d03d83923913983553543583173163112d02d22902952532562142111d21931541150d60970570000719) (l 0x195124534103d539138f39935634f3593173123192d82d32d22902942512562152131d41951561170d7098058000079a) (l 0x194524534124193d53d33d93963943993583573543103112d22932542151d51961561170d709805800006da)) (n (l 0x160560195534564123d13d03d93973903993583513593143123142d32d22932542151d51961561170d7098058000871a) (l 0x1955a4934124114163d43d13d939739139935435335a3193183152d22d32942552161d61971571180d809a05a000079b) (l 0x140d40940540194d24544114193d53d03d93963923993583573533113122d32942542151d51961561170d709805800106da) (l 0x195124594154114193d63d33d93983973933523513122d32942542151d51961561170d7098058000069a)) (n (l 0x130d30940540174974534143d739538f39735635035030f3112d12922522131d31941541150d50960560010618) (l 0x1545345a4124143d638f39935234e35a31830f31a2d72d32da2962952912502542132181d21d71941951561170d8099059000085b) (l 0x1a4d34544114173d23d03da39839239a35535435a3193163152d12d62922932542151d61971571180d8099059000079b) e)) (n (n (l 0x1931831a59a5574944534584134193d43da39038f39a3523513523152cc2d42932552161d61971571180d8099059000875b) (l 0x154514143d33d03da39839039a35335235a31931431a2d72d62d92912962522572122181d51d31941551160d7098059000081b) (l 0x1821a59749345841141a3d93d03da39439239a3553533543113152d22d32942552161d61971571180d8099059000475b) (l 0x172d62d84114183d43d33d83953923983573563503122cc2d32912942512522131d41951551160d609705700086d9)) (n (l 0x1345340e35330f3132d22cd2cc28d24a24f20e20e1cf1901501110d10920520000554) (l 0x182972994144114193d33d23d93963953993583573523113132d12d52942932522141d51961561170d7098058000871a) (l 0x163162d52974d73d43d03d73953913973563523503112cc2d22902912522131d31941541150d5096056000c658) (l 0x185514123d03d83933913983543523583173163132cf2d42902912522131d41951551160d609705700006d9)) (n (l 0x194d94544564173d239038f39935534f3593183103122d12d32922952542532141d51961561170d7098058000075a) (l 0x184933d13d03d83953903983543513583173163142d02d32922912522131d41951551160d609705700006d9) (l 0x1501951a4954534124114193d63d13d939739339a3593583543123132d42952552161d61971571180d809a05a000475b) (l 0x131d21d31921931521531121150940930920984584134124183d53d43d83973963913513122d22932532141d41951551160d60970570030619)) (n (l 0x103903502d028f28c28b24c20920b1cc18d14d10e0ce08f04f0000451) (l 0x185124533d03d539139835634e3583173103182d32d22d428f2952502512121d31941551160d60970570000719) (l 0x1955645245a4134114193d73d23d939439339a3593583543123132d42952552161d61971571180d809a05a000075b) e)) (n (n (l 0x1821a5da5544d24114183d23d939339139a35435035a31630f3152d22d62912932542151d61971571180d8099059000479b) (l 0x133d23d13d83913903983563523583173133182d52d42d42902952502512121d31951541160d60970570000719) (l 0x124114113d439338f39935534f3593163123192d72d32d92982942952502562112171d21d31941551160d709805800007da) (l 0x134924594144114193d63d33d939739539a3593583563113152d42da2922932542151d61971571180d809a05a000079b)) (n (l 0x171d85985534524573d239039835335035831430f3102cf2d428e2912522131d41951551160d609705700046d9) (l 0x195524533d13d03d63943903993573503593143133192d82d22d62952912522131d41951561170d7098058000075a) (l 0x195d44934934114193d43d13d939639539a3593583563103152d12da2922932542151d61971571180d809a05a000079b) (l 0x185124584154124183d73d63d93983933933513593113122d32942542151d51961561170d709905900006da)) (n (l 0x195594964574143d13d03d93933903993583513523132cc2d42922932542151d51961561170d7098058000071a) (l 0x161d61995524514163d33d03d93973903993533523593183143142d12d22932542151d51961561170d7098058000871a) (l 0x1329229441439435134f35431331230e2cf28b28e24f2101d01911511120d20930530008555) e) (n (l 0x144514153d03d739638f39a35335035a31931231a2d52d42da2982962922512532122191d31d81971941551160d7098059000085b) (l 0x172195924574193d53d03d93983913993543533543103132d12d52922922532141d51961561170d7098058000471a) (l 0x195974524133d03d93943923993583513593153133122d12d428f2952502532141d51961561170d7098058000075a) e)) (n (n (l 0x155154cf34e35531230e3152d12d02d028d29124e25220f20f1d01911521130d30940540000616) (l 0x154114143d33d03da39839139a35335235a31931431a2d72d62d92912962522572122181d51d31941551160d7098059000081b) (l 0x194d44d24554143d13d03d939639139935835035a3193173172d22d629529a2522532141d51961571180d809a05a00007db) (l 0x150d40d50940950540550140184514183d33d23d83953943983573563523103132d02d12922532141d41951551160d60970570020699)) (n (l 0x1a6144d34524524163d539038f39a35435035a31930f31a2d72d52d62912972522532141d51961571180d809905900007db) (l 0x182d719a5934944134114173d53d13da39839139a35935235a3153143122d628b2932542151d61971571180d8099059000879b) (l 0x1a59349745241141a3d83d03da39439339a3593553543113152d22d32942552161d61971571180d8099059000075b) (l 0x1935835a59345245a41541241a3d73d43da3993983943513553133122d32942552161d61971571180d8099059000871b)) (n (l 0x1a51a4d34944564173d839038f39535235135a31530f31a2d92d02d62912972522532141d51961571180d809905900007db) (l 0x195534564123d13d439239039935734f3593183103192d42d32d52912922532141d51961561170d7098058000075a) (l 0x1a6524524103d438f39535334f35631130e31a2d62d02da29429329a2582572552112151d41d71921981531561170d8099059000089b) e) (n (l 0x1a4d44134114193d23d13d939739439935635535a3193183172d12d52922962522532141d61951571180d809a05a00007db) (l 0x1a6194544124153d43da39539239a35635135a3173133132d02d329129624f2572122141d51961571180d809905900007db) (l 0x1a59349745441341a3d53d23da39839139a3593543523113152d02d32942552161d61971571180d8099059000075b) e))) (n (n (n (l 0x155154d038f34e35130f3152d02cc2d529228d29225124e20f1d01911521130d30940540000616) (l 0x123d03d43933913983533503583163113182d52d22d829729429124f2552102121d31941551160d60970570000759) (l 0x1a4d34944584163d13d539239039a35735035a31930f31a2d52d42d72912962522532141d51961571180d809905900007db) (l 0x110d109105101441439435134f35431331230e2cf28b28e24f2101d01911511120d20930530010555)) (n (l 0x185985574123d13d83943903983533513523132cc2d129029424f2522131d41951551160d609705700006d9) (l 0x163d03d635334e3563123113162d52d42d128e29224e2542102151d31cf1901521110d30940550000697) (l 0x183172d95924114193d53d13d93973933993583543533103142d12d52922922532141d51961561170d7098058000871a) (l 0x1601849349445345841541441a3d93d13d939839639a3583573523132d42952552161d61971571190d909a05a000475b)) (n (l 0x150550185184524534153d239038f39835634f3583173103112d328b2922532141d41951551160d609705700086d9) (l 0x195534924564144114193d73d13d939439339a35935835a3123132d42952552161d61971571180d809a05a000075b) (l 0x152995124554133d13d03d93963903993573523593183133142d12d22932542151d51961561170d7098058000471a) (l 0x1731630c24c2184d84144114183d53d23d839739639135230d3112d22932532141d41951551160d60970570010659)) (n (l 0x1205201545541239535334e35531430f30f2ce2cf2902502111d11921521130d30940540008596) (l 0x184d03d439238f39835734f3583153113182d62d22d12902952502562112141d31d21931541150d60970570000759) (l 0x1a51345641241141a3d73d23da39839339a3593553543113152d22d32942552161d61971571180d8099059000075b) e)) (n (n (l 0x172962971961985584d24114163d13d739239834f34e3583143103132d428b2912522131d41951551160d609705700106d9) (l 0x144133d23d03d93983903993523513593173133192d62d52d52912962512572142121d31941551160d7098058000079a) (l 0xb1871964d639038f3963543513563153123112cf2d229028f2502111d21931531140d40950550008617) (l 0x182d24114193d53d13d93933923993573543593183163142d02d32912962552522131d41951561170d7098058000475a)) (n (l 0x1205201445441235430f30d3142d32ce2ce28d28f24e24f2101d01911511120d20930530008595) (l 0x154d535134e35531030f3152d42d22cf28e29024e25221120f1d01911521130d30940540000616) (l 0x1a5534524143d13d639038f39a35435235a31931331a2d82d72d52912982502562132171d21d41951561170d8099059000081b) (l 0x185524534114183d43d23d83973963993583533543103192d12d22932542151d51961561170d7099059000071a)) (n (l 0x184d84554163d239038f39835434f3583173103112d428b2922512532122131d41951551160d60970570000719) (l 0x162d52d74913d03d739439039735335135731631530f2d228b2932502512121d31941541150d50960560008698) (l 0x150195134954524594164114193d73d33da39939839a3523533142d42952552161d61971571180d809a05a000471b) (l 0x80c80903503102d028f28e28b24b20c1cc18d14d10e0ce08f04f0008411)) (n (l 0x1449444e35431330d3142d02cf2cf28d29024e24e20f1d01911511120d20930530000595) (l 0x195d44954534113d03d339239935634e35931830f3192d52d42d62902912522131d41951561170d7098058000075a) (l 0x1a59345741241141a3d43d23da39539339a3593583543113152d22d32942552161d61971571180d8099059000075b) e)) (n (n (l 0x181d95d95944d84524133d03d939439239935535134f3122d12d529028c2532141d51961561170d7098058000471a) (l 0x133923973523503573133113172d42cf2d729629528f24e25020f2141d01d51911961511521130d40960550000758) (l 0x114143d33d03d93973903993553523593163133192d82d42d22912952512562122131d41951561170d7098058000079a) (l 0x160d60960560194144114193d33d23d93963953993583573523113132d12d52942932522141d51961561170d7098058001071a)) (n (l 0x140540164d64903d439635134e35631530f30f2ce2d12902902512121d21931531140d40950550008617) (l 0x174d14123d038f39735534e3573123113172d62d42cf29324a2542102111d21931541150d509605600006d8) (l 0x195924114193d53d13d93943933993583573533103142d12d52922922532141d51961561170d7098058000071a) (l 0x1a4924544134163d13d539338f39a35535435a31731631a2d92d82d82902972512522131d41951561170d809905900007db)) (n (l 0x195194954564133d13d03d93973903993583513533123122d32942542151d51961561170d709805800006da) (l 0x164d038f39635434f3563113103162d52d22d228e29124f2502111d21931531140d40950550000657) (l 0x194934143d239038f39535134f3593183113192d42d32d92972962962502572112181d51d21931541150d609705800007da) e) (n (l 0x134114153d43d03da39239139a35635335a31931431a2d82d72d62912972522582122191d51d31941551160d8097059000081b) (l 0xb15651639538f39635235035631331130f2d028b29124f2532122101d11921531140d40950550004657) (l 0x195524564193d73d03d93983913993543533513103132d22d42922932542151d51961561170d7098058000071a) e)) (n (n (l 0x154d549434e35531130e3152d02cf2cf28e29024d25120f2101d11921521130d30940540000616) (l 0x144114153d43d739638f39a35535135a31631331a2d82d22da2992972922502592112131d21d81931941551160d7098059000085b) (l 0x174d24113d03d739538f3973563523583173143132d02d42912982512522131d41951551160d60980580000719) (l 0x183173194524534124193d53d33d93963943993583573543103112d22932542151d51961561170d709805800086da)) (n (l 0x172995924574133d13d03d93943913993583503593153133122d428b2952522532141d51961561170d7098058000475a) (l 0x182971d719a5934944124114173d53d13da39839139a35535435a3193133122d32942552161d61971571180d8099059000c75b) (l 0x173163185114183d53d03d83933923983573563523103132d12d12922532141d41951551160d60970570008699) (l 0x1735635731630c24c2184d84144114183d53d23d839739639135230d3112d22932532141d41951551160d60970570018659)) (n (l 0x1a55a4d34944524564173d839038f39a35434f35a3193103152d12d62922932542151d61971571180d8099059000079b) (l 0x162d95524564133d23d03d93973903993583513593143133142d12d22932542151d51961561170d7098058000471a) (l 0x195d14133d03d439238f3993523513593163133192d82d52d62902942512552122131d41951561170d7098058000079a) e) (n (l 0x183d13d03d83933923983553543583173163122d02d32902942512552112121d31951541160d60970570000719) (l 0x1a5d845441241a3d53d23da39939139a3563533533103132d12d62922952542542151d61971571180d8099059000079b) (l 0x163563195154594164114193d73d23d939839339235330d3122d12d32942542151d51961561170d709805800086da) e))))

private def g6_s0 : List Nat := [0x3309243c30d0c28308d0891e246891920599c48d122cc0647a15a854787641190912f123448b322c840c06612487861a185061194422908a2220c09283d08d422ca0b524454184921e186861191060912f0c343092898146048814204641e106841661242248f0c3430a0c2324887895a25484824,0x99846612487861a1860614184288309242240f0c3430c0c3240871225e1868610e6030a084cc23309243c30d0c3030a0c21299846612107861a186061418439c30d0c21ce2568952a283180c488a490ccc3c30d0c30308490101984921e186861418439222a0c2490f0c34308710184897861a184244908903c30d0c2830871221e256895292821808,0x2eb0eaa89a282471e69859449030a206132c020000e69842218947a51a9447575544d61d141238f34c2ca0492180061440c2000c11c34c2110c4a3d28d4a23abaaa26b0e8a091c79a616500490c0230a206100068947a51a9447401c,0x151944d244e3cd3102ca2472051030810175800b4122b089223330f0c34308c96112446661e18686119,0x65855614944a88c2a90ab30ac43c4ac90a0c094118552156615887895921408028230a842b4c2b10f12b04287065046150856985621e2560850a08a08c28443c4ac10a4c49411854887895921488828,0x59046410904b9c42a10ab3084432cac92a0c09638854215661088659592540802c710b042b4c2110c32b24a870658e216085698422186564950a08b1c428c430cac92a4c4963885588659592548882c,0x96461918245091326986575954d431244f40e34b1ca246205101003080171cc1a6195d655350c4913d038d2c62891c81440400c2005c630,0x30b2e32a9a292881c79a61459240e288d3208018400d95a14686621948791164446585d654a19245340f39430d1cb2486991440c2040004dc42cb230c8c122848948e3056851a19886521e44591119,0x4b428d08c42c90cc42490832ca100249a07aa72269858221250a38cd32c2e18400d8808b284009a481ea9c89a61608e49430a234cb0b86100363822ca100269207aa72269858231250e288d32c2e18400d8c0896851a118859219884921014b428d0cc42490d102c40832c42890201e82671a8aa598288494d3238c184c2e009880896851a19884921a2058810514012d0a342310b243310924202b10a24aa67a071a89858801250a08e306130b803e2002c4289aa91e81c6a2616380494302288184c2e00f8e00b10a26aa47a071a89858c01250e08a206130b803e30020912446661e186861215944d254840f39134c2c12895c01c61440c2002c1204122488ccc3c30d0c242b289a4a9081e722698580512b8238c288184005a0919987861a18484020,0x2488c81e6904987145a6a0e288184b2a08001191a18487a11a84465240f44634824c38a2c14d41d50051030800f04608d0c243d08d422329207a231a41261c516026a0ea8228818400791a1e846a11190061d28d4a242e906a4125,0x6114845111a186611944488308a422888d0c3308ca22442103885a216611944488a20,0x25911954b993185955d44cb41244f38d0ca20708614404068900ac32c64c6165575132d04913ce3422881c318510101a2402b08b193185d55944cb41244f38d14a2071060c204068900ac52c64c6175565132d04913ce3442881c518308101a2402b10b04caa12a48af32b4cac12a621a456510947a21a886221914498630,0x5845544913ce4cd40c2c724a6081850c204065700bd5089423090f223488ca22221a068411887921a4861215e04c3090f40b5029110b81a068411887921a4861215d4b42a88f40b5028b20918445a0148061014407a01a805a99144123088b402900c202880f403500b53028a114481a104621e4869215d15704a8c8a2228b223ca8d2a23a18861211a06841e4869214205790908d03c90d242bccae2121e816a05220c43090f243490af34401886121e4869215e648085c0d028a0f4435108c43220b09141e886a21188644161147061012a322888a2c88f2a34a88eaa118487911a44651111,0x144d24113ca24d38c2c72155861050c204000cc848f48b5229492252644911e64699125,0x2aa268a091e41c6985944ac38830a18408001992252585921e58696121,0xa8ca2692041469c7a26164acb8e288184080cb000390a14886421e846a1184446554d240650828d38f44c2c90565c06071440c2000c1182142910c843d08d4230888caa9a480ca1051a71e89859202cb82c0e28818400190a14886421e846a111900610d0c2c3c88d22242e916a4529,0x34c30a88c22888f0c3430811561d1964652a2a8ba30c8c2344140c0069861511845111e18686101,0x498541191856112e3122308c8c3210a9223c4915891184646190854911e207092c,0xac28308a4201090c341089044515845210084861a084487102d0a4228ac28308a42430d042243082eb10aa6a245948a079c698212d0e28c184cb00800239420b90b2a92899649c7a089868853430a386102032c008e4880b42b0a0c229080434a8aaa2428a8a214196056141845210086941550484151043822c0ac28308a42010d2a2aa890a2a28890a5815850611484021a50554121054411610b0130d243d28d4a3128909511e6169851e250aa22f2c34b08302384a15445e5869610200704c0c902a409283090f3034c0b088814807a21a886221940599030c40bcb0d2c20c0b208814807a21a886221940594440ca03d10d442cc8186205e5869610101906601303240a9024a0c243cc0d302c23900261a487a51a94625121,0x65850612487961a586061222242ac08303d10d443110c902d431019614184921e5869618184840c8c223d20d482d20b321116907a41a905980640323d20d482cc4415521e856a15060590882aa43d0ad42a040320cc85957a41a90598a642d0acb09243cb0d2c3030908e4065956910247965a59606531,0x19614184921e586961818438b42b2c2490f2c34b0c0c21c08616856584921e58696181843800c244acb09243cb0d2c3030872e1865850612487961a5860610914428908303d10d443110ab03240b3141065850612487961a5860610961551349759140f38d08130b0c02892071851004f042185544d25d64503ce34200c2c304a2481c6144013c00820c24908483030f483520870901e886a2188855819205a8a0c20c24908483030f4835208692256584921e586961818425708,0x165542134903d138c34a2c91c61446170c2040014d0d0c243c88d22242b289a4aa041e89c61a5160ae48038c28818402582408686121e446911215944d255020f44e30d28b0172411c61440c2012d0d0c243c88d2224201014a14886421e8c6a3184c418a50a443210f46351883040852852219087a31a8c6131015564d241400a20e3d130d2c3617642247185101010c3002942910c843d18d46309880aab26920a0051071e898696130bb219238c2880808652852219087a31a8c4042004343090f22348890ba45a914a5520,0x9a43a281479a71661048cb0a20612aa02000ae2094a531d14123ca34e2cc2480460051030955003f04a131d14123ca34e2cc2480060451030955003f00a1d28d4a23a9a282451e39a716610482a0ca8028818401d88912094a411c74a35288ea68a079491c69660e012402a0c28818401b88251244a401c,0x51349140f28938d30b595207185103081000234343c88d2224ae916a4529,0x52c2310c4a3d28d4a24c8947a51a94498024,0x1761601551349140f38d30b289207185103699081018d0a8d4c3c30d0c202a6845618947a51a94488460d3022a0f4435108242cc11029a11586251e946a5121444209089834c08a83d10d442cc0900e008546a61e18686101,0x30bacaa89a281e72469841653248e30a2061020005e25450512447951a54605121,0xb2a4a89a489e72069859440e30a206130b82000a61987a51a946251255944d24552413ce40c34b2985c02071851030806b330ab10f30b4c2c0420a0920661e946a51894495651349154900f39030d2ca5d80481c61440c201ac330f4a3528c4a24a6615621e616985808404024,0x1861a0878219a46191454468b22b0c28a8f0430c88d0e309184461e90624129,0x4ca2928f0c243093066128868218645451e086691454448224,0x122524478512a6985d955459348a40f39134c2c12481471801030807704a1a6176555164d22903ce44d30b0092051c60440c201dc028,0x348b2488923d22ad225ccb0b2aba6a149168a079c698192d0e40430a202000f619632c2caae9a85245a281e71a6044b439018c28808003d845848948912446191e2458912965759561351229140f38d30b0491c80061440c201cc12865759561351229140f38d30b0091c80461440c201cc028,0x6186591e1848614644a8d309442c10c522a2888a3c10c2a23428862911145a85e0861511a0060528,0x9129242b12f0c254d32bb0b26aa89148a079c69819640e48c10a2020010619434caec2c9aaa2452281e71a60459039230628808004184504a466510587a91494489928,0xa210886a516887a51266585d55162524d140f38d30b14a6842071830810008714905108443528b443d2892b2c2eaa8b129268a079c69858853429038c1840800438221a945a21e944944246575955184934503cd38c2412ca0081c61440c201fc1246575955184934503cd38c2402ca0481c61440c201fc024,0x30bacaa85a692079c698894490c8e30a20610200116109515541561912d,0x62048418646091e10588420c323048f082c413018815a161918247841620580c40ad0b0c8c123c20b100c091854214845111295d559348a50b38f40c3511581192481c60400c2022c52848c2a10a42288894aeaac9a4a1689c7a061a508c0a49038c0801840478850bacaa89265a279c81a6143b031240a2061020011e3942eb2aa2499689e72069850cc0e4902881840800478c5058852112d,0x13a1468592124861a1e945a51894468f42a342490f4a2142c3431288d0a3046849210a161a1894468918,0x15a151844219846211444489959755850849344f40e30d2ca0496870060c2144025c1202b42a308843308c42288890b2b2eab0a1092689e81c61a594012d0e08c18428804b95a151844219846211444484020,0xc2eb2aa169a48a079c69849050ec8c28818408004d8425524664589152912d,0xa308843308c42220893146110866118844411260890a308842b42cc2310888224c09214611085685984621110449802428c2210cc2310890b0baaa2c4248a681e71a6145864b210e30a202001361901461108661188448585d55164914d03ce34c20228b2431c6144040027c2206165155d24533d038c34804a2c90051071830809f048185945574914cf40e30d20028b2411441c60c2027c020,0x2142c909243050f4a2528c4a25492150a164849218287a518944a8128490a850b242490c143d28c4a2540141205e944a8f28,0x32c2eb2a9a86248a079c6945b441238c28818408005384255246645891529131]
private theorem g6_ok0 : verifyRange 27 312 g6_gt 0 g6_s0 = true := by decide +kernel
private def g6_s1 : List Nat := [0x28c2210cca31289732c2caa8ba65a48a079c6981b450449038c2880800538658518442199462512d6585955135d24503ce34b08c0ca2481c614404002ac22c6575565136124113cd38b04c00a2481441c60c202ac12c6575565136124113cd38b00c04a2481441c60c202ac02c,0x30bacaa89989207a271a594c9240e30a2061020015e5895215316175955124cc40f44e3492c8287185103081000a324c185d65544933103d138d20b24a1c61440c2040028c830,0x894a4148960a1e904c8b4290c30caa50bc108706605a148618655285e08428230,0x1e860a1e644a11489498b42f042410cb2a9428706485a1782120865954a1428224,0x11a564464611a452912e6996175944d52d240f39134c2851c9206103081000bb14b1a6585d651354b4903ce44d30a1072481850c204002ec42c,0x52542861a199452512e69961751655348b4503ce34730a206245103081000bf1cb1a6585d45954d22d140f38d18c2881c91440c204002fc62c,0x10952910a46491366996175545933524503ce1cc2c6289205103081000c31cd1a6585d55164cd49140f38630b1ca2481440c2040030c6346996165545d33514903ce14c2c4289207183081000b714d1a6585955174cd45240f38430b14a2481c60c204002dc434,0x41840218084a8830c04254214002182160212a1ca0010c10b010950c50bacc289a4aa281e61c69419611240e30a234c820018e1942eb30a2692a8a079871a50458649038c288d320800638450baac26a24b227a061a71409601240a20e334c861018e0942eab09a892c89e81869c50058249028838cd3218406380505945241615d65544d161240f30e3492192ca1c61440c204002bc9602ca2920b0aeb2aa268a462079c6b041259438c28818408005990c0bacaa89a489881e71ac1651240e30a206102001665b02eb2aa2692262079c6b051649038c28818408005994c0315d65544d148c40f38d2482ca1c61440c2040024c9305d65544d148c40f38d2092ca1c61440c2040024c8305d65544d244c40f38d2ca2481c61440c2040024cb305d65544d244c40f38d28b2481c61440c2040024ca30,0x2a9a85248a071e61a59240e30a22eb02006101968687911a444a555124504ca3ce34c2c35822481c614404001bc3284343c88d22252aa892282651e71a61612c19240e30a202000de8687911a444a42282143210f463518c2621caa69048a0a0659471e61a0aeb3401240e332c0a200c608610a19087a31a8c61310d5534824505032ca38f30d01759a049207199605100632143d18d4630988680184286421e8c6a3184c42535524505022ca38f30d057598009207185103019c1082143210f463518c262129aa92282811651c798680bacc0249038c288180ce4287a31a8c61310900210d0f22348894ba45a914b5328,0x1241120f38a34b3095471851144c1003080cf14a481079c89469661208038c288a2618402f825092041e72251a59848008e30a228986100be0143911a44485244f39020d30b2890d30871851010005b0c81c88d2224292279c81069859448498638c28808002db911a44484220,0x45028f38d30b2481851030921c1000d3320a528a079c51269661032438a2061020004e625494628,0x81e71a61650e49088c28818408006b99111d,0x51321244f40d38c2c92861c51030965410005704c3d28d4a242a248a67a041a718592502a8c38028818401d82400987a51a94485449140f4ce34c2c800a2411c61440c200dc020,0x9a291081e69c59851238c288aa8080184067ba11a8448534903d134838b30a0d42421c6144040037c320742350890a69207a269071661412848638c28808006fba11a84484220,0x3d22b48a222ca0a5221489282cc5944a45494425129,0x28a2b0884224b0a4224c889696165869214484441650468224,0x222548959a126855212a69765551359260a4503ce2cd3022091c3185100040eb08a1a6195544d649729140f38b34c0492070c614400203ac128,0xd48f3034a0ad22348b282ccc2eb2a9b2a248a079471a598490382308d0a184001de0b21a91e6069415a4469165059585d655365449140f28e34b30920700611a14308103bcd48f3034a0ad22348b282ca03217a51e95a51594465129,0xce8a8a34a0aba22e8b282d46945a15594465125,0x3343cc8d222ad08b42c889119a1e64691156845a1644488220,0xb40b502540a502140b32ec2caa49a8ca089279a7184145b420e30a18408007daec85a05a812a052810a059566175524d46504493cd38c20a2da1071850400c203ecb40b502540b2acc8930bac9aaa204a279a61c414c9620a30610200e07ba4c89b0bac92aa204a279a61c416c9420a38610200c07ba6c8a904a41256164935d55104493cd38c04828b105007183080f3049185924d755441124f34e30020a2c41411c60c203cc0246174935955104493cd38c0c828b105087181000f30c9185d24d655441124f34e30220a2c41431c604003cc2246175954d44124493ce34c1c82ca106143081000e71c9185d65525104d124f38d30620a2c41c50c2040039c624,0x50101148f40e34c2ca4c82461c51030965585c0ff2b428d0a9428508ac22308a422108291a152850a115844611484421052b428d0a9428508ac22308a422108091a152850a11584461148442101,0x3cc2228ac224b0b42244a18522194855218e4549148451214a4438220,0x222554842512685121266995d655351825148f40e30d2ca0480861c5103001070491a6575954d46094523d038c34b2802021871440c1041c024,0xf28aca2128b2824a0a4a2ccc2eaacca49a882249e71869651018a30ed04202002161b21e515944251650494149459585d55994935104493ce30d2ca2021461da0c4040042cf28aca2128b2824a0a4a2ca1320965594525125,0x502b422108a422542a5429560550156485295584438328,0xd2884a2520ac82220aca2928b330baab32a268a452079c69859240e18c2b410808008986c869442512905641110565149459585d55995134522903ce34c2c920708615a0c4040044cd2884a2520ac82220aca2928b284c82594a91444529129,0x12a50a9562568452110844a8c4aa52a14ad08a42283109185452850a14821161410128,0x1a211886a51488422129445995d85951534915103ce34c2c828904719a103002046c1143442310d4a291084425288ab2bb0b2a2a6922a2079c69859051200e33420608408d9a211886a514884221294454014,0x26a56495a6159469514944a8ca2928ad10ac42110a4421c19419452515a215884221488428228,0x44c3d20b4825c6a5528526166a10885e8588841812c352a942930b3508442f42c442040161285e585e858e448882c6995d66144d548b4503ce30d0ca1892021c5101001230cb1a6575985135522d140f38c3422862480c7144040048c22c,0x30b2e32aa248a099e61c69651240e288d32080184093a9214244921196175945464914133cc38d2c9283207645102040047c3185242848924232c2eb28a8c92282679871a59250440ec8a20608008f90912484642186165d44914154cf30e2cd18524a20710100308117146185975524505133cc38b34610a2481c50400c2045c4186165d44915534093ce30b3462852071010030810f246185975524544d028f38c2cd1891081c50400c2043ca18,0x10a1291461122104a8d09423088c4c2448d4223c09008254684a1184462616246a111e0080448d42313089225088f1e9591167a146841811c3d2b222cf428d08100381900e9144469414a44291250584888d28294885224a0b08a45494425125,0x13a2a28f302ae88ba2ca0b31a1559446511d,0x1d22b48a222ca0a5221489282cc5944a45494425129,0x8895225a5859615884961148478d4a8d2b0b0ad2ad088706386a54695848569568442821c,0x34a292892224a893029106460914945451648488424,0x1cc0d282d48a5221489282cc8485121e84450528440985944914d94155c028f30e2cd0c720968418508104fc30061655245365051700a3cc38b3421c921a1061430413f080006473034a0b52294885224a0b293a50e95a51494425129,0xce8a8a34a0aba22e8b282d46945a15594465125,0x6816a04a814a04281667482d00b5425508d43500b52ec81a05a812a052810a0594348f482d489523500b50691e905a912a46a016a01a0d409502cab3222c2e92ca2a9a049e69871443258a18810c0803828e8b224c2e8aca2a9a049e69871643250a18810e0803028e9322525468652190849585944525d54d024f34c38128b2050c01c6102050c1246165114975534093cd30e00a2c8143047184081430091d288d03508b502540b330a2e922caa9a0b0449879a71059408a1b438c00809d82c8e944681a845a812a059585174916554d058224c3cd3882ca0050da1c604404edd288d03508b502540b280c86a14a85a844242246175944954d04493ce34c1cb288143184081001371c9185d651155341224f38d30628b2050c710204004dc624,0x161905544d148e34c2cf24a1c8103081005617052ca50a1422b088c2290b2a2324687a116844088a2a342d08810a007a14e85e844084003d0a742a08bd088106007a14e851a17a11022400f429d0ab42f422045001e813a056811a04281610942110d482b108c42d00b30cc07a04e815a046810a0585058645255350e1cd2cc3c92816080801035c504cd06049645019354e5072cd3cc04829824009714310133498115924064d53941cb34f30120960a0025c510304cd1602142050ca432108eac922826a9ca0c39669e62e0905120042881825eb8e2c922326a9ca2039669e60a402512004b881825e28e2c3208aa9a872439a5987884944021001ae2825e20e2c32092a9a872239a59878651240210022e2825e18e023052850a11584461148595119,0x888b282b48a5221489282d4291565149442512d,0x3981a505a915a446916505a9cc0d282d48ad22348b282d403413a50e95a5159446512d,0x1a812a056814a042816a3502540ad02d4bb40a155a052810a05a9368142ab40a502140b524d09486421296575924d855444a40e3cd04b3071802481440c2055c1286575924d855444a40e3cd00b3071812481440c2055c0286585924d755444a40e3cd0cb307182248144040055c3286585924d755444a40e3cd08b307183248144040055c2286585d64955114ca40f38d24b3071881440c2040054c9286585d64d551148a40f38d20c2c71891440c2040054c828]
private theorem g6_ok1 : verifyRange 27 312 g6_gt 43 g6_s1 = true := by decide +kernel
private def g6_s2 : List Nat := [0x150c251244f40e34c2d324a2071851010175996015b2b42a50a1422b088c221086aa1069288a079c6985a651240238c280230bac0a5821856854a1428456111844210d5420d251140f38d30b4ca2480071850446175814b2b42210ad0a342868018aa811e8241a27106a65984942b020e32eb02002565a146854a143480c2b42a50a1422b088c221084aa92889e80499c698592502406b0e30a0080a7821056854a142845611184421095525113d009338d30b24a0080d61c61411014f2b42210ad0a342848010aa819e8241227106a65984942ac20e330b820025656854a1428442165048410d29428508842ca090821a5a146854a1424808,0x289a479482271a61639048a22a306102002be5a44691295124114cf38a34b3090472001851030810304a144904533ce28d2cc2401c80461440c2040c028,0x661a647811698499cc2d30b422c543310a08a0c0923985a6168458a86621411408024,0x52c2c108c22410b422908842224cb0b88aa6a248ac81c79a61651240c38ad06102002ce488296160846112085a11484421111,0x5d654a4d245420e40f34c2c96041c61590c204005ad24a8c2a10ab4ca432a42a5225850515845a6121,0x30baca26922a947a071a6164b221038c286102002d61945611698696129,0x5242b30c8c2830a5224ca2854a121850614446961584469450a0c2888ad0b4b0ac223410c1048a48566191850614a4495450a222d22ac8b4b0ac22345986591a5954456984a4624,0x599646541952912e2942490b042410c423490aa223424858218845285a4855111a086082c,0x598646141852912a6996175955124d140f38c34a1cb2481851030810017b1ca1a6585d65544934503ce30d2862c92071440c204005ec628,0x32c2eb2a9a4a1682279c698d1051238c2881840800bf961169869612d6585d65534942d044f38d30720a2461440c204005dc72c6585d65534942d044f38d30620a2471440c204005dc62c,0x2caa8ba692281c79269859440e30a232c0610200306224648119042416a452415d5955125d345038f24d30b285207118183081001731570448c9023208482d48a482bab2aa249a281c49e6985ae21440e28c1840800b788b848949a1e68592125,0x5262b38c8e2838a4c2045686591a5948456684b8800,0x16116986961326996175955133114903ce3492ca2071851030810018b24c1a6585d65544cc45240f38d20b2891c61440c2040062c830,0x2eb2aa309a48a079671a61449038cd322881840800c78891d2046416a46241090584310d482c80b4421109203110b30ec022474811905a918904241610c23520b202d0884229009202d4d2046416a448918904241614ac2b288c22d30948cc02685225e684d212d,0x454561169859612a69865755351629140f48e34c2c51882471010030816714a1a6195d54d458a4503d238d30b1062091c50400c2059c428,0x396128949612e6155875d24542d340f38d30a04624801a6430851019704b185561d749150b4d03ce34c2801892016990c2144065c02c6155c75924542d340f38d30a0c624809a641005101970cb185571d649150b4d03ce34c282189203699040144065c22c52c2c90ac22490b42290884223a64856112485a1148442111d,0xbacaa899692281e71a6125103b030a206102003365955a6549542552d,0x1905a91a2452410905a8320b523448a482120b510d0c32bacaa892662281e71ad1459240e30a2061020031ec342ecb0b2aa249988a079c6b451649038c2880801840c7aed0e58496131,0x289a442e89e81a49c61650c38a232c2ca8610200346a2442e8a681e51a49c61608e300288cb0b2a1840c18250a2442e8a681e51a49c61600e302288cb0b2a1840c18050a2642e8a481e51a49c61618e304288cb0b2a0800c18650a2642e8a481e51a49c61610e306288cb0b2a0800c184501a04a914a042815d5134883d745034938c2ca1461181d65430810019b157034095229408502baa269107a281a49c616b8850c28eb2a1840800cf88b89a891089e81269c61652e30e288b2a1840800c9a6b892899089e81269c61652e30e288b2a0801840c9a4b8e944a51255122114cf40d24e30b04a18700511654308187049144884533d034938c2c02861c11445950c2061c02451321148f40d24e30b0ca187085116541001870c9144c84523d034938c2c22861c3144595040061c22432a248890a892299081e69c61651208e32a00a206102be090195124448544913d04cd38c2c80092811c61440c2058c02051344f41234e30b20324a087185101001630c8144d13d048d38c2c80892831c6144040058c220,0x6585d65534942d044f38d31a20a2471851030810017f5142a5092c2c3090c34b0a0423421856851a16961408468018514294aad0b4b08d1030b90161169869612d6585d65534942d044f38d30720a2461440c204005dc72c6585d65534942d044f38d30620a2471440c204005dc62c,0x2caa8ba692281c79269859440e30a232c0610200356224648119042416a452415d5955125d345038f24d30b285207118183081001731570448c9023208482d48a482bab2aa249a281c49e6985ae21440e28c1840800b788b848949a1e68592125,0x2caa89ae92089e51c69859048e332c0a20610200346b289ae92a8a059e51c69809240038ccb02881840d58258b289ae92a8a059e51c69801240238ccb02881840d58058b2a9ae9288a059e51c69819240438ccb02880800d58658b2a9ae9288a059e51c69811240638ccb02880800d584581a05a914a042815d5955134174913ca38d30b1c81982451030810019b1d70340b5229408502bab2aa2682489e51c698b8c5903922881840800cf8cb8aaca2692089479c6985ae41238c2881840800c9aab8a2caa692089479c6985ae41238c2880801840c9a8b8e944a51295944d255044f28e34c04b209007185103081af04a165134954113ca38d3002c82411c61440c206bc0285954d251044f28e34c0cb209087185101001af0ca165534944113ca38d3022c82431c614404006bc228,0x991184522186478111e430b328b022822ac43c0891103826446114886191e0447524293230c8a443c088f08851886611484788541144441c,0xcc2308a4c3c10c3223c1984611498782186447801c0cc2308a4c3c10c3223cc0e06114845a61864561129,0x3228a8acc3c10c5224c064515159878218a449822403228a8acc3c10c5224cb92022541862912d6576165535122d044f34e3072882461440400c206ec72c6576165535122d044f34e3062882471440400c206ec62c,0x472ab4a9ca2128911525668692188455451e0c80b10c322928aa8a3445155215915961161460220,0x5142290b043290ac22a888b28a1148582194856115444580143d03220a882b48b502140b091216904a0168856210886a01665142c10aa222cb28ab28a640a7203b07a461a59252e0883340061038608a2ca2aca299029c80ec1e918696494b8020cd021840e18028bb211216904a0168856210886a01651580f40c882a20ad22d408502c2e69569162748af2884a2ac292b9a54a45835293980b12a44b0509222a888e9a61594525121,0x9128c22488a74b1508f18215e4569106466514945451114682189445841c,0x44b050944b308a42244418452161047981175525904472133ce50d30b14a0490860c0699072c11c6045d54964111c84cf39434c2c528024218305a641cb007052052c24108c22c10b422b08a4222220846116085a11584521111,0x28612485821a4856115444594309242c10d242b08aa222c00a19115986961694525125,0xb034209082b489122d408502d421060855a448916a042816a09a0312c142508a42242bac3a6aa4a1e81072269859419220c10acb00800e98640bac3a6aa4a1e81072269859411220c18acb00800e9844095464515845a6148447575944c755240f39134c2ca2480c6098144040073c31c4aa3228ac22d30a4223abaca263aa92079c89a616512404306c0a2020039e95464515845a6148447421c,0x21914645e116985611484488890d302420b442b10a442c20b5188578852210887911244510558844846814810c8a322f08b4c2b08a42242e695a6122044bcd0a2624a81010656445661694425129,0x26911a4451169856114844892c09482420a882d10ac42910b082d419026911a4451169856114844852c09482420a882d08ac22908b082d41a464856985611484484220,0x15229488b221209223d20c482c44a442412447a416265808b0a322a48c2a24c16850a11586461148442165448515144081240b432308a42d4aa48a450810048230066109845610945921e945251154542b08c422a88a2c3c88b2222888709456445111e614985193142cc0f3032409282cc2a4529189042415104911e9044416225221209083d20b1212144451a15087a11a8459110a340b090d422b08f4221413434c0c3208c84585611e4459110d0c606140cc21308ac2128b243d28a4a22a8a942a5e9142912d,0x16a5589542506460918644b82d08a42010b52a922848a1c19605a114840216a5524509142822c,0x2c230d0c2c3c88d22244caeb30aa84248a681e69c5985024b438c00a206103ce09016118686161e4469112165759855421245340f34e2cc28025a1c6045103081e72c230d0c2c3c88d2224201009615247a458a44b8530c442128b242890f4a3128930c5858461a18587911a44485820,0xb2a2a88268967a469c610494b8c20e184cb00800f592a10a85121e946a511542428909502940f442d408902c46216a052814861e8159111e1d80888b50a950f422325a4564164461114447a415e108abb0f50a4aa8c21214484a814a07a216a044816118509508542890f4a35288aaca268a05aa91e71a60a09241402e38c206103c608a2ca268a05aa91e71a60a0124140ae38c206103c600a15a5e9152912d,0x18952252186191445498a42f20a890a522f08a4225421210650844511698521121,0x34cacb0f0c3348c2a23c9615a454a84611e6542821c,0x165125461a5e414b88c29243ca2c3223459146458486021e44591112106062c,0x1225258592104861a5e585961266985d66555134914093ce34c2c12881c0185103081fb0491a6175995544d245024f38d30b00a2070461440c207ec024,0x185c45944d245054f38c34b24a2071850c269904007fd15085428d0a223d08d4230888895a5489596144840a5e584961226165c44ca4915153c840e34c2c90451da199003081f70481859711329245454f21038d30b2401476866410c207dc020484ac2294b0ba6224b22a2a51e81c69859218a4043b2302003e619430ba6224b22a2a51e81c69859210a4063b2302003e61140a208a842a14685111e846a11844444052f48a9289716a18d97a91265cb0150a343088ad0bd0888922565849616485845e58484610,0x11054297a054944a8a8af52b1b09130508a942a54697a455a4689131]
private theorem g6_ok2 : verifyRange 27 312 g6_gt 87 g6_s2 = true := by decide +kernel
private def g6_s3 : List Nat := [0x30bacaa4a2662281e71a5125b238c40a206102003d60a962a5e91529131,0x54c3c108f228c8cc22908b0431488d2a61e0847919845a858a4468018,0x2625089446182462912a6995d855459344a4123ce34c0cb2462070851010020f0ca1a6576155164d129048f38d3022c91881c3144040083c228,0x1845a615845211326996175564d448c4113ce3472c9286205103081002131cc1a6585d559351231044f38d18b24a1c81440c2040084c630,0x4a852218686621e446911222d0b0d0cc43c88910040e8d61356984c9420,0x12a594845212a5951874cf51044a48c34e0cb20224511a6585c10021b0ca165461d33d441129230d3822c80c9144699617040086c2285945461cf4d044a48c34e14b20425a6585c10030821714a165151873d341129230d3842c81496996170400c2085c4282142050f4225088e8a810a07a2128845214a059965464cf51941148734c38828b0da08914461704007fc3641502140f4425108a42940b2aca8c99ea3282290e698710516134192288c2e0800ff8a810a07a2128845214a059426420708508143d0894223ab2832681eaa291869c38251601240a230b861041608e2ca0c9a07aa8a461a70e014582490288c2e1841058038b28a8c99e80e8a451869c5b2412288c2e0801840df9285e84474a1c2343d08b4223242840a11047a1128454111e4a42c2095068546856854a150211614a0342a342b42a50a81089085040e10a10284411e844a1150447565174d054f45218c38d1c124a2c020511960308207047165174d054f45218c38d1c024a2c1205119603082070070d408d03d10b442b40aeaca268a0aae7a431871a494582c0040e28818410182b86a04681e885a215a057565134505573d218c38d24a2c06012071440c2080cd408d03d10b442b40ae80b848c11a1e845a11195954cf45051230d3860ca2c2207245101001ef0c6165533d141448c34e18228b0c81c914404007bc218,0x2caa89a48a079c69859449038c28818408010fa1114444a915a052815e030b088a222548ad02940af0ab806161114444a915a052815e1171d0aa502bc8ae1a85e84475651354f40628b1d148c34e0595d8209005103081df0471651354f40628b1d148c34e0195d8209045103081df0070850cac2c2296aca2a3267a05225a461a70a3ae4122300801840ed8a58b28a8c99e81489691869c20eb9048ac02006103b62160a85e8446565533d440a44648c34e1c32d7202245101001d70c6165533d440a44648c34e1c22d7203245101001d70861290b08a52b28a9e9a089491869c30e2964084820061038e2942ca2a7a682252461a70c3885902920801840e3885038c2caa83a681e324896698714b9240a232c061020037e42844912845891e84474d40c483d088c22b40af2a0568141a150844216517a0504841815c540ad028342a108842ca2f40a0908100b89245a516247a51215944d520f18745240a2ce30d0585c96401440c206dc1204922d28b123d2890aca26a9078c3a2920516718680c2e4b208a2061036e9245a516247a51210080308c483d08ad02820af0a816514105e885281626170308c483d08ad02820aea4916945891e9448552028708508922508b123d088e9685e84464b18,0xaa89a489e81671a6144ac39030a206102004460a452912d55449140f4cb38d3032890881c6144040057c32c55449140f4cb38d3022890c81c6144040057c22c,0x912b3424d0ac22308842290891122559842612485851498485125,0x5a4429124458817a452912205a8b108c42110b4a2528b24a910932ed018842212905221296585955d44d244a40f38d30b0c920718214404008ac3286585955d44d244a40f38d30b08920718314404008ac228,0x7884621e945a513885621223d2a34aac4274aad2bc42b10a1c1901e951a556213a55695e2158850a0881250b0c22908842b08a22232baca8ca2252681c79a5a461240ac0e2321840801178a30928586114844215845111195d65464d129440e3cd2d23082446071590c204008bca22c942290ac228888c88304844211698561129,0x161148462a1e445911222c22908c543c88b22244110161148462a1e4459112254812c0c902b208c82d48a482c2a904901688562118852216405985604b03240ac82320b522920b0aa412405a1158446114845901664b03240ac82320b522920b088c065849212d5d65534944502cf38c3452892041c60c204008cc52c5d65534944502cf38c3442892051c60c204008cc42c,0xf108c43ba0ae830b2ac425c0486611e21522148445852c,0x2cc3c30d24293092431489130baca2a4169a27a481c69850a48ecb420c18408011d8a405987861a4852612486291216175945482d344f49038d30a1091d96851830810023b70c214292431429088400845a6158462112d,0x12c0e902120b522b20c482cc6405a21588422124062216a1d912c0e902120b522b20c482ca6405a11584421124062116a4b03a408482d48ac83120b28cc83486961316175954d44913103ce3472ca2462051030810023f1cc185d655351244c40f38d18b2891c81440c204008fc630,0x3c22308ac22547a5469568852215a566111674aad2a910b090ad0a342c5420c08a3a55695488584856851a162a10200505285142888ac223ccaec2aa2c5a439e81489c998682490d0830a0061021608e32bb0aa8b1690e7a052272661a01243420c282184085803839402111445a6158452112d,0xd3084c29309308916504541e1048415105a514945a83241122ca08a83c209082a20b4a2928b504484544511698521129,0x248119045416a456414905a92408c822a0b522b20a482d4234143509459113250634489122888b262a88910a60a0c6891224511164c55112210c136832425a6a442914445291e5049416a3522148a222948f2824a0b504d051142516444c596175525944cc2d140f38d2052871091830810024b14c196175525944cc2d140f38d2042871491830810024b10c082c6576135525942d044f34e14c2871091880400c2091c52c6576135525942d044f34e10c2871491880400c2091c42c,0x9145a614844a94c2f0c2430b4aa92aac422c2942985e1848616955255588448428,0x26169852612a69765661455329140f48e34c2c3209087181005102530ca1a5d95985154ca4503d238d30b0882431c6040144094c228,0xc8895029161159112e5d65546134912ca40c3ce3491c819a645103081002571cb175955184d244b29030f38d2462076991440c2040095c62c24a0342b52ab42a50b2508f0e501a15a955a152859284686280522520ad22c88f482c2bacaa6a248b081879c69650ac9240838c1840801278ac00a44a415a45911e9058575954d449161030f38d2ca1192481471830810024f0522520ad22c88f482c22302abaca268a462079a7145b041238c288080184121aac0e915291315d651345548c40f38d2832c80891c614404008dc3305d651345548c40f38d2822c80c91c614404008dc230,0xb32a4ca892c8c24909121916445111598499cc2b30b308acc234458564598479116444383181890220,0x246164849910647991644488430c422b30972445218646109452512544a832c488a430c8c2128a4a24a895045831024616484991064799164448433090c3248acc25ccb0a2a42e9ac89681e91c61a194212384d0a302004be19632c28a90ba6b225a07a471868450848e1b428c08012f84581a159210647991644484420,0x2861418625109449512a728a4a2c30a5108f21218914245e444911121070728,0x598486191446612a6996155975134502923ce34530b2481061c30810026714a1a6585565d44d140a48f38d10c2c92051870c2040099c428,0x69122464815a452910a45a83489123240ad229488522d423430caeb26a2a9148a079c6985b448c390288184080135b0d0bb2c2c9a8aa452281e71a616d1230e40a202006104d6bb412256585921e5849612965759851355245028f38d04c2c91881c01440c2098c12865759851355245028f38d00c2c91881c11440c2098c02865859751355245028f38d0cc2c91881c2144040098c32865859751355245028f38d08c2c91881c3144040098c228,0xc2eb2a926a1882279c692516c8c3902881840801379091e914a454a4429131,0xb028a0aa48ca0a882a5226410552916915921854488830,0x950ab42288ac23288a22244d32c2ea2c9aa92281e69c40e59850c48a206102004ee39034cb0ba8b26aa48a079a71031661439228818408013b8c402185291024786164851218544a9820,0xc985952945d348c4503ce34b0492001c66991440c209ec13061654a5174d231140f38d2c024804719a6451030827b00c185d529459348c4503ce34b0c92021c669914404009ec33061754a5164d231140f38d2c22480c719a6451010027b08c0b22b52a922848a4508f0e605915a9549142452284686300cc293084c3d2894a252c2eb28aa499482279c69660ac9048838c1840801378a5019852610987a512944a585d65134954503ce34a10c2c52481c60c204009cc428,0x34423108442d08ac4291094223c68846210885a11588522128447841c,0x2a446916a456913269961755651331140f48e3472ca246205103081002831cc1a6585d55944cc4503d238d18b2891c81440c20400a0c6306985d665551331140f48e34b04a2402071851030812704c1a6175995544cc4503d238d2c02890481c61440c2049c030,0x24a161856114444a9250ac22888951050caeb2aa309189a089e71a502d1601240e30a2061050e09432bacaa8c2462682279c69403458249038c2881841438050cb0b2aa2e9189a089e71a506d1611240e30a2020050e19432c2caa8ba462682279c69413458649038c28808014384506985611484421131,0x2921248566141862912a030bc10b48ab30c5224c49429212485661418629129488b4909242b30a0c31489524a12085a454915611844484828,0xb32a0cb14899019569156618a4498930,0x22a158451112a65761655448c4d044f34e28968b2071851010030829324a195d85955123134113cd38a21a2c91c61440400c20a4c82810c2048f0c2c90a243148972c5069856113165761655449331044f34e24a2c81c61440400c20a3c93065761655449331044f34e20a2c91c61440400c20a3c830,0x1498b262b38a0e31308124a121859855614a118444a8a00,0x6985611366996175955133514903ce2cc2892071851030810029b2cd1a6585d65544cd45240f38a30b2481c61440c20400a6ca34]
private theorem g6_ok3 : verifyRange 27 312 g6_gt 130 g6_s3 = true := by decide +kernel
private def g6_s4 : List Nat := [0x3522b40a502140b51a915a052810a05a886859755350a49031138f35a2c92196051071830810029f59a155d64d429240c44e3cd68b2486581441c60400c20a7d56818aeaa6a1492c81889c79a096012432c0a20e3061052e0982eaa6a1492c81889c79a016092432c0a20e3061052e0182eb26a1492a81889c79a196112432c0a20e3020052e1982eb26a1492a81889c79a116192432c0a20e3020052e1182eb2a9a852481889c79a496432c0a20e306102005164982eb2a9a852481889c79a4164b2c0a20e306102005164183a112844a575955124d029138f34c1d82c62481440c204009fc728742250894aeb2aa249a052271e69833058e49028818408013fba112844a46285d355449059138d3ca04c00b2481440c21c6096c1285d355449059138d3ca00c04b2481440c21c6096c0285d359449055138d3ca0cc08b2481440401c6096c3285d359449055138d3ca08c0cb2481440401c6096c228,0x1551348a4503ce34c2c9207197585103081002a332a252aa49a28287947186825ac48040e30610a204460941951295524d140f50e30d2802c12481c60c2144089c02855251140f4ce30d2832c22481c6040144089c32855251140f4ce30d2822c32481c6040144089c228,0x51349140f2ce34c2895481c61440c20400a9d44d24502c93cd38c20a5951c61440c204006cc942850ac889290484a442912d5134903d138b34c14a244207183081001a714b144d240f44e2cd3042891481c60c2040069c42c,0x54c2890af22848cc2290894c2a9089054542466110915521122040b48a8224b0b5224aa9851215e4509198452112985521122a432c0a902f20b4821209082d44082a61448579142466114844a61548444324,0xd02a208882448b5029408502d41a054412245a816a54c2890e9230a894c2a90b2a2342b430d08895225a6451112645511296555d851359244a3d038d30b0492070c61400840abc1286555d851359244a3d038d30b0092070c61410840abc028,0x222508979616584961588498f4a8d2ac42a10ab4a912a0c0921e951a5588542156952254080244422108ad2bc88b222242121a6109852612d65859755449344b40f38d3032891c81850840400acc32c65859755449344b40f38d3022891c81850c40400acc22c,0x90aa4c3148f2ca4b28f1a458847911a4442821c,0x9488522448f3024c0b512910a44891e6049816a2cc2890f48a5228f32baac2ca2290ed267a071461a58c48240800a18415d8238caeab0b288a43b499e81c5186963120102022861057600e0cd03b429614984261e64499129,0xd488522948f2824a0b51a910a45291e5049416a09a0148a523ca09282d484852950a57a45291438368424294a852bd22948a141342ad00945911315103d2894a2b40a502140b502954a5794525146596165d449345518c40f38d0ca2c8247085101002bf0c6196165d449345518c40f38d08a2c82470c5101002bf08606306585d455259344c40f38d14b2881091870c20400adc5306585d455259344c40f38d10b2881491870c20400adc430,0x5e44621264c22122aa423452179611485a4509146210e0c60a42f2c2290b48a1228c421410c0c4809156511845a95a28488824,0x4896991444622526455112e6985d665455348b4113ce34c04a247200185103082c704b1a6175995154d22d044f38d3002891c80461440c20b1c02c,0x2616985261326995d65584d448c4503ce3432c9282207185101002cb0cc1a65759561351231140f38d08b24a0c81c61440400b2c230,0x26149879512544c894a852bcc2930b3108706604a54295e614985988428230,0xa459112e5d65584d251140b30f38d14a24420719a643081002d314b175956134944502cc3ce3442891481c66990c20400b4c42c5d65546124d140b30f38d1ca24621a645103081002cf1cb175955184934502cc3ce3462891c86991440c20400b3c62c0522520ad22c88f482c2bacaa6a248b081879c69650ac9240838c1840801618ac00a44a415a45911e9058575954d449161030f38d2ca119248147183081002c30522520ad22c88f482c22302abaca268a462079a7145b041238c288080184121aac0e915291315d651345548c40f38d2832c80891c614404008dc3305d651345548c40f38d2822c80c91c614404008dc230,0xa5c5131098797154c4094b8a262130b083cb8aa620c3001131e5c6841510418c00,0x93084c3ca892a2644a542959887911244488830,0x12610984b985d62944954d02d13ce3453081091c66990c20400b7c52c61758a51255340b44f38d10c20524719a643081002df10b0850b52a94a852a3c39610a16a552950a546862c5d85952944934112cf38d30824719a645103081002db5cb1661754a5124d044b3ce34c2091c66991440400c20b6d62c0cc293084c3d2894a252c2eb28aa499482279c69660ac9048838c1840801378a5019852610987a512944a585d65134954503ce34a10c2c52481c60c204009cc428,0x2a182856118444a8150c142b08c222544141135518746164860912d,0x9128cc2b30f322cc8c12254489466166461a5508799125,0xa916a45691e6069818205a8530d483152b2caa10f4825cc340a61a9462a55087a51296575954d851141228e3cd3012c80091c61440c20bac1286575954d851141228e3cd3002c80491c61440c20bac028,0x262566442518a869915944a8130b4423c892a30a8acc3510c5223c1940261688479125461515986a218a4478228,0x2985a6159860912e6985d66544d54912d03ce34c048289007185103082f304b1a61759951355244b40f38d30020a2411c61440c20bcc02c,0x1985661e6459918244b8b4a8d2bcc2b30b0d08302585a54695e61598586840802c,0x548c54aa089932c2caa8ba66a48987a07161b450449038c28808017d8660cb0b2aa2e99a92261e81c584d1419240e30a202005f611832c2eb2aa266a489881e7164b451038c28818408017b9260cb0bacaa899a92262079c590d1448e30a206102005ee41822a5e415a913565759551360d49140f38b04c00a2481c61440c20bbc13465759551360d49140f38b00c04a2481c61440c20bbc034,0x14c293084c3d2894a3128970a614984261e944a518944b842c,0x687a512944b975954ca4942d044e3cd3056842486581c60c20400c0c52c0343d2894a25abacaa6524a1682271e698234292432c0e306102006060687a512944b442c5d54d429259044e3cd2c13002486581441c60c20bfc12c5d54d429259044e3cd2c03012486581441c60c20bfc02c5d64d429255044e3cd2c33022486581441c60400bfc32c5d64d429255044e3cd2c23032486581441c60400bfc22c3522b40a502140b51a915a052810a05a886814a2c9283424c8f4a25cb340a5164941a16647a512e55a1d20948262a2eaa6524b2062279a702580490cb038c1842881738260a2eaa6524b2062279a700582490cb038c1842881738060a2eb26524aa062279a706584490cb038c0802881738660a2eb26524aa062279a704586490cb038c0802881738460a163a112844a575955124d029138f34c1d82c62481440c20400b8c728742250894aeb2aa249a052271e69833058e490288184080171ba112844a46285d355449059138d3ca04c00b2481440c21c60b5c1285d355449059138d3ca00c04b2481440c21c60b5c0285d359449055138d3ca0cc08b2481440401c60b5c3285d359449055138d3ca08c0cb2481440401c60b5c228,0x1551348a4503ce34c2c92071975851030810030732a252aa89a489e52069c6105ac48e30a206102003664141951295524d140f50e30d2812c02481c60c2144089c1285524d140f50e30d2802c12481c60c2144089c02855251140f4ce30d2832c22481c6040144089c32855251140f4ce30d2822c32481c6040144089c228,0x289a48a079671a6144aa40e30a206102006164a442912d5134903d138b34c14a244207183081001a714b144d240f44e2cd3042891481c60c2040069c42c,0x2caa89a48a061e71a5ae51240e30a206102005464a44291315955124504cc3ce3452c4289207183081001b314c1655449141330f38d10b14a2481c60c204006cc430,0x2caa89a48a061e71a5ae51240e30a2061020060e4a44291315955124504cc3ce3452c4289207183081001b314c1655449141330f38d10b14a2481c60c204006cc430,0x30bacaa4626a2281e71a49458e33240a206102002b66a44a914a442913161759351255131038f3452c9284207183081000ff14c185d64d449544c40e3cd10b24a1481c60c204003fc430,0x1e916a47981a5052910a449416a3d22d48f3034a0a5221489282d413417a57985a5149442512d,0x1440a9025208c82448ac831208482d448959a126855218894a2129,0x3523cc0d282f48a5221489282d47985a5149442512d6195d65535124502cf38d30a2481871440c20400c8d82c5d96165535124502cf38d30a2481871440400c20c8d72c,0xbbabcc2d28aca23289519a12684a2188952253484c9728,0xf48b502b408d029408502d46a052810a05a95686195d64d551231140f38d2ca6881c62451030810032b61a1765859355448c4503ce34b29a2071891440400c20cad768348252098b2c2eaa8b2692262079c68a59441220e3061020064e29832c2eaa8b2692262079c68859441228e3061020064e2182a117a05a8128452810a05a9508bd02d4094229408502d42341a854a142852844646306565d55184d244c40f34e04b2882401c60c21440c7c1306565d55184d244c40f34e00b2882411c60c21440c7c0306566155174d244c40f34e0cb2882421c60401440c7c3306566155174d244c40f34e08b2882431c60401440c7c230,0x30bacaa4626a2281e71a49458e33240a2061020065e6a44a914a442913161759351255131038f3452c9284207183081000ff14c185d64d449544c40e3cd10b24a1481c60c204003fc430,0x1a5179852510944c8912b3424d0c44a510b2425cc98122566849a18895a216484b9830,0x6944a512e61759429549340b44f38d14c20911a6471830810033714b185d650a5524d02d13ce3443082456991c60c20400cdc42c61759529449340b44f38d1cc20919a645103081003371cb185d654a5124d02d13ce3463082476991440c20400cdc62c150a74aad0a3428302582a14e955a146850200b05429d2ab428d0a1c1960a853a556851a142822c32a248894b0baca2a5249a089e71a59829243220e3061020065e29419512444a585d65134954113ce34a10c2c52481c60c20400ccc4286175954d251044f38d28730b189205103081003331ca185d65534944113ce34a18c2c72481440c20400ccc6286155164d25d044f34e28130b0092030871851031b04a185545934974113cd38a00c2c12480c21c61440c6c0286155174d259044f34e28330b0892010071851031b0ca185545d34964113cd38a08c2c32480401c61440c6c228,0x3981a905a914a442912905a9cc0d482d48a5221489482d42341a914a4429131]
private theorem g6_ok4 : verifyRange 27 312 g6_gt 168 g6_s4 = true := by decide +kernel
private def g6_s5 : List Nat := [0x1cbaa922f28aa6ab28951aa5a34459128955912d,0x6984a61288552126510af22ed42122ac42444121a612984a21548495961759551245340f38d30904b2881c61440c2003430491961759551245340f38d30900b2881c61440c20434300908a2b4c2530c28a510aa424c788564509168615944b4b24,0x1961759551349140f38d30b2892071851030810033f6195d65544d245030f38d2ca2481c61440c20400d1d8305d96165544d245030f38d2ca2481c61440400c20d1d730,0x1b38cce2b18811d85d9c667158c4087003b0bb38cce2b18810c009315a619614a212484a8a00,0x1a915a446913669765859551349140d3ce30b2892071830851010034f5cd1a5996175544d245034f38c2ca2481440c21c60400d3d634,0xd20ac82320a482120b51a4149042416a51a176165544d23513103ce68b64a2481c61440c20400d4d7685985d551348d44c40f39a2d92892071851010030835359a062c2eb289aa91a89881e70a5b250849038c1840801a58a60c2eb289aa91a89881e7085b250a49038c1840801a58860c2eb2a9a891a89881e70e5b250c4902881840801a58e60c2eb2a9a891a89881e70c5b250e4902881840801a58c60c2aa2c9ae91a89881c7825b250049018438c28819f8260c2aa2c9ae91a89881c7805b250249018438c28819f8060c2aa2e9ac91a89881c7865b250449008038c28819f8660c2aa2e9ac91a89881c7845b250649008038c28819f84605a446914a44291356175955124d13503ce24c2c82871851030810033b24d185d655449344d40f38830b24a1c61440c20400cec834,0x1a914a442912247981260598912a4c2130f3224c89692254984261e64499129,0x91aacc2330eb22ac89712255584561e64599131,0x126109879512544c9310ac4294a852bcc2930a2c298262158852950a57985261448430,0x6a452910a4798126059985d655465345240b38f34c24a21a1c61440c20400d8c96435229488523cc09302caab0baca248a65a071a798c9051238c1840802881afaac84984261e944a512d6175945524532d038f34c1482891071830810035b14b185d65154914cb40e3cd30420a2451c60c20400d6c42c,0x2cc2330eca2b2899162157545d5e6159851e1cc0b10abaa2eaf30acc28d0c605984661dd05741356585d65154d244d40f38730b2862481440c20400d7c7346585d65154d244d40f38630b2872481440c20400d7c634,0xcc322888a2b3092c254488799166449915245921584478528,0x2225e58696125856212a6986564d45d54912903cd38c04b2461072050030836f04a1a61959351755244a40f34e3002c91841c81410c20dbc0286996164d45d54912903cd38c0cb2461072050810036f0ca1a65859351755244a40f34e3022c91841c81430400dbc228,0x1a614984261326996165d54d250c45038f3452c82891c41830810037314c1a65859755349431140e3cd10b20a2471460c20400dcc430,0x12510944d9a6585d64d251535140f3883092ca1c61440c20400d8c83469961755359250d4503ce1cc24b18a205103081003771cd1a6585d54d649435140f3863092c72881440c20400ddc634,0xd48a522148f482520b330baca26aa2ca461e81c68a53458849038c1840801bd8ac86a452910a47a4129059585d651355165230f40e34429a2c52481c60c20400decd48a522148f482520b288c8a30bacaa68a461e7206b251649028818408038c1b5a8c84a44291316175954d151230f40e1cd2862c9205103081003671cc185d655345448c3d038634a1cb2481440c20400d9c630,0x19912645921e6459112a0d0acc8b243cc8b222543140a9a28,0x122565879612585921326985d66544954cc4503ce3412882c90071851030838304c1a61759951255331140f38d00a20b2411c61440c20e0c0306995d66144954cc4503ce3432882c9087185101003830cc1a65759851255331140f38d08a20b2431c61440400e0c230,0x59852610987a512944b996175945532d14903ce34731a2862481440c20400e1c72c2cc293084c3d2894a25acb0baca2a9968a481e71a318d1439240a2061020070e59852610987a512944b462c5996175544d149038f34b30a2481c60c20401440dad62c,0x30baca2a9a26247a071a53259240a20e306102007164a44291316175954d151230f40e1cd2862c9205103081003671cc185d655345448c3d038634a1cb2481440c20400d9c630,0x598466109877515d44c8b308cc2130eea2ba89910605984661d9056413a2baa2eaf30acc2a4424c49c15d5175798566152212220e1830,0x166519952650994d8cca932ab228c8a922848a4c49a199526556451915245091488834,0x3502540ad02340b31a812a056811a059806461551349709158e40f3590cc68100b28920718510397359185544d25c24563903cc64335a0402ca2481c61440e5cc644d849551744258e3d064368d30100718510b289203934d9126135545d109638f4190da34c0401c61442482ca0e4d26455851349744258e40f64368d30100b28920718510393559146154d25d10963903d90da34c0402ca2481441c60e4d46404b0aa892e8a612c7207921b241a60201650e30a2071648402585545d24564d038f20224334c2ca0401c61440e3c8086155174d159240e3cb08a0cd3092010071851038f2c2185545d345649038f2822c334c2480401c61440e3ca086134975115953ce4050840cd30718100b2892037f142184d25d445654f39010214334c1c60402ca2480dfc4086134975515943ce4070860cd30510100b2892037f1c2184d25d545650f3901821c334c1440402ca2480dfc6086155134975913903cd08c0c100b28920718510357342185544d25d644e40f3023430402ca2481c61440d5cc08,0x40f38920718d30b2851165585d24544c30810039b0ea079c40c692398594a2e98a22caa48861020060ea0e07503ce20634930b2874d41445954910c20400c5d31c40f38918d20c2ca1d24451165544c308100317487103ce24634830b2874521445955130c20400c5d11c40920e18d3cc28b1c10051165430924544c3130471024838634f30a2c70011445950c24915130c4c01c40920f18d38c28b1c30851165410124544c3130c7102483c634e30a2c70831445950404915130c4c21c0ca079c41a48c6165283aa98a22488610200616a0c06503ce20d24c2ca1931d41444910c20400c3d31840f38934830b2864874451144c30810030f486103ce24d20c2ca1911d21445130c20400c3d11840920e34f30a2c60470051030924544c2ab0461024838d3cc28b1801c11440c24915130aac01840920f34e30a2c60c70851010124544c2ab0c6102483cd38c28b1821c31440404915130aac21812a07106987925940a600e30a224886101c6092095038834c3cb2890011c61444910c2034c02440f20d30e2ca243087185112441000d30c9103c834c38b2890831c6144491040034c22410a07126987905940a200e30a226906101c6220495038d30824f28b0014911c61440c2009c02411024a090085038d30f2ca2002411c61440c2036c020,0x61440c20481ca24c2ce3503c39f00610314204738834a24c2d03c0db387001840c50811cd20e28930b40f036cd1c0c8642a15]
private theorem g6_ok5 : verifyRange 27 312 g6_gt 208 g6_s5 = true := by decide +kernel

private theorem g6_all {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 312) (hN : Fintype.card V ≤ 27) :
    ∀ eid < 233, ∀ gb, g6_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False := by
  have h0 : ∀ eid < 0, ∀ gb, g6_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False :=
    fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := verifyRange_sound ctx hN 0 g6_s0 h0 g6_ok0
  have h2 := verifyRange_sound ctx hN 43 g6_s1 h1 g6_ok1
  have h3 := verifyRange_sound ctx hN 87 g6_s2 h2 g6_ok2
  have h4 := verifyRange_sound ctx hN 130 g6_s3 h3 g6_ok3
  have h5 := verifyRange_sound ctx hN 168 g6_s4 h4 g6_ok4
  have h6 := verifyRange_sound ctx hN 208 g6_s5 h5 g6_ok5
  exact h6

private def g7_gt : RT := open RT in
(n (n (n (n (l 0x1c6da66061a61d5db5d85e159c5995a255e55956752451a5274df4de4e74a349d4a746646545b41f3d03e339c3a236036432131d2de29f2602211e21a31641250e50a60660000ba8) (l 0x1d72069c65a66261b6235db5d95de59d5985a755f55a56752451b5274e64de4e74a54a149c45f4114213e03dd39e35f3202e12a22622231e31a41641250e50a60660000b28) (l 0x2671e69b69f65c65b66761d61a6255e05db5e55a25a15a656556456752552351d4dc4dd49e45e41f3df3a03603212e12a22622231e31a41641260e60a70670000aa8) e) (n (l 0x1c6da66161e5da5d85dd59b5985a255d55956051f51951f4de4dc4e84a749a4a84664604684254214283e43e33e639b3a335c36531d3242e22de29f2602211e21a31641250e60a70670000c69) (l 0x1a61c5d85dd5995975a355e55856351f5195234e04db4e34a24a149b45a45941a3db39c35c31d2dd29e25e21f1df1a01601210e10a20620000964) (l 0x1a65c61b6196235dd5d95e359f59e5a35615605645235225244da4da49b45b41c3dc39d35d31e2de29f25f2201e01a11611220e20a40640000965) e) (n (l 0x1d71c6dd65a66261a61f5db5d85e359e5995a756455a56752151f5274e64de4e74a54a049b4604114213dc3dd39e35f3202e12a22622231e31a41641250e50a60660000b28) (l 0x1c69a65e61961d5db5d85e45a15995a456255b56452051f5254e44e34dd49c4a545a45b41c3dd39e35e31f2df2a02602211e11a21621230e30a50650000a26) e e) (n (l 0x1f79d71c65a66261e5db5e059a5975a355b55856051d5185214df4d94e84a649a4a846545b4684224214283e73e43e339c3a435d35e31f2e02a12622231e41a51651260e60a70670000c29) (l 0x2069b69e65c65a66161f61b6275e25db5e75a359c5a756455d56752652551c4dd49349f45e45d41e3df3a03603212e12a22622231e31a41641250e50a60660000aa8) e e)) (n (n (l 0x1c6da66061a61d5db5d85e159c5995a255e55956752551a5274df4de4e74a349d4a746646445b41f3d03e339c3a236036432131d2de29f2602211e21a31641250e50a60660000ba8) (l 0x206db6a465c66561c61a61e5dd5d95e159e59a5a855f55b56852651c5284e74dd4e84a34a249d45f4114233e03e23a139e35f3202e12a22632241e41a51651260e60a70670000ba9) (l 0x1c6db69e65a66661d6196255df5da5e55a35a25a556156056652552451d4dc4db49c45d41e3de39f35f3202e02a12612221e21a31631240e40a60660000a27) e) (n (l 0x1e71d71f6db69a61961d5d95e159f5975a055e5585675245195274e34e14e74a64a04a746546245a4223d03e339b39c35d31e2df2a02612221e31a41641250e50a60660000b68) (l 0x1d71c6e165a65b61a6205de5d85e759d5995a656555a56652451e5264e34df4e74a64a249b45f4114223dc3e13a039d35e31f2e02a12622231e31a41641250e50a70670000b68) (l 0x1d71e6e065f61b6196215dc5d95df59d59a5a255e55a56852451a5284e54e04e84a64a14a846746346241c4233db3dd39e35f3202e12a22632241e41a51651260e60a70670000ba9) e) (n (l 0x1d6dc6dc65a66161a61e5dd5d85e259f5995a756455a56752551e5274e64df4e74a34a04a045b45c41d3de39f3603212e12a22622231e31a41641250e50a60660000ae8) (l 0x1f76071e71e6a265b65d61a6215db5d85e859f5995a756555a56752651b5274e44e34e84a74a04a145c45d41e3df3a03613222e22a32632241e41a51651260e60a80680000b69) e e) (n (l 0x2079f75c69d65a65e61b6196235db5e159f5975a256055c56852651a5284e74db4e84a24a14a846546445c4233d03dd39e35f3202e12a22632241e41a51651260e60a70670000ba9) (l 0x1a5d85db5995975a255c55856251d5195224df4de4e24a14a049845941a3da39b35b31c2dc29d25d21e1de19f15f1200e00a106100008e3) e e)) (n (n (l 0x1c69b69b61961f5d95de59c5975a055d5585665235195264e14de4e64a249d4a646546446141a4203df3db39c35d31e2df2a02612221e21a31631240e40a50650000ae7) (l 0x1c6df65a66061a61d5db5d85de59c5995a656155a56652351d5264e24de4e64a54a449b45c41d3de39f35f3202e02a12612221e21a31631240e40a50650000a67) (l 0x1655d51751551d4d94d84dd49b49a49e45d45c45e4164153d63973573182d829925921a1da19b15b11c0dc09e05e00007df) e) (n (l 0x1e71d71f6da65d61a6225db5d95e159f5985a055e55956852551a5284e44e14e84a74a04a846646346341b4243e23dc39d35e31f2e02a12622231e41a51651260e60a70670000ba9) (l 0x1d6dc6df65a65c61a6205de5d85e759d5995a656255a56652451e5264e34e14e74a64a54a145b46041f41c3dd39e35f3202e12a22622231e31a41641250e50a70670000b28) (l 0x1d72069e69b6a266165b66862361b6285e45dd5e85a559f5a856756655e51c51f4dc4dd49e45f4203e03a13613222e22a32632241e41a51651260e60a70670000aa9) e) (n (l 0x1b69f61961d5dc5d85de59a5995a556055956552151b5254e24dc4e54a44a349e45d45a41b3dc39d35e31f2df2a02602211e11a21621230e30a40640000a26) (l 0x1d71f69b6a065b65e61c6196275dd5da5e65a459b5a656155e5665235225274e64e54dc49d45e41f3df3a03603212e12a22622231e31a41641250e50a70670000aa8) e e) (n (l 0x2076872065a65e61b61f5da5e159c5975a255d55856851b5195274e34da4e74a449b4a746246146742642541e3dc3df39d39f35e3603212e22a32632241e41a51651260e60a80680000c29) (l 0x1c6de65a65f61b61a6265dd5d95e55a359a5a556055c5655225215264e54e44dd49b49c45d41e3de39f35f3202e02a12612221e21a31631240e40a60660000a67) e e)) (n (n (l 0x1b69d65f61b6196205dc5d95e159c59a5a255e55a56852751b5284e34dd4e84a449e4a846646546541c4223df3e43a03a336135d31e2df2a02612221e31a41651260e60a70670000be9) (l 0x2776069b6a165b65e61d6196275dc5da5e65a359b5a656255c56651f51e5264e54e44dc49f45245d41e3df3a03603212e12a22622231e31a41641250e50a70670000ae8) (l 0x1b5da5d85e259c5985a255d55956251f51e5224e14e04d849945245941a3da39b35b31c2dc29d25d21e1de19f15f1200e00a106100008e3) e) (n (l 0x111d119e65a65d61a61f5db5d85e059c5995a656155a56652251b5264e34dc4e64a54a449f45e46041d41b3dc39d35e31f2e02a12612221e21a31631240e40a50650008aa7) (l 0x1e71d71d69b6a165b65f61e6196275e55db5e85a459a5a756055f5675235225284e74e64e049c49d45e41f3e03a13613222e22a32632241e41a51651260e60a80680000b29) e e) (n (l 0x1d71f6dc61961e5da5e159759f55a5605195155204dd4d64e249b4984a746645946742541a4273e23e13e73a43a339e35b35e31c3232dd2df2a02612221e31a41641250e50a60660000c28) (l 0x206dc6de69c6a165d65a66861f61b6275e55dc5e75a259d5a756456356852752651f4de4dd49e45f4203e03a13613222e22a32632241e41a51651260e60a80680000ae9) e e) (n (l 0x1e75f71b65c61e5da5df59b5a25565615185175204da4d94e34994984a045d45546842441b4283e73da3e83a63a13a836536235f31e3262dc2e529d2a42632602211e21a31641250e60a70670000ce9) (l 0x1e71d71d69b69f65b66861e6196275e05da5e65a259b5a65635615675265245284e64e54e149c4a045f45d41e3df3a03613222e22a32632241e41a51651270e70a80680000b69) e e))) (n (n (n (l 0x1b69e65f61b6196215dc5d95e059c59a5a255d55a56852351b5284e54de4e84a649d4a846746446541c4223df3e33a03a436135d31e2df2a02612221e31a41651260e60a70670000be9) (l 0x2076172465961f5d85df59a5a255b55656351b51851e4dc4d74de49d49a4a846045946842541b4283e73da3e83a63a13a235d36531c3232de2e62a429f2602211e21a31641250e60a70670000ca9) (l 0x1d71c6de69b6a565f65b66662061a6255e25e15e65a55a45a756556356751c51d4dd49e45e41f3df3a03603212e12a22622231e31a41641260e60a70670000a68) e) (n (l 0x1f75e75c6da65e61a6205db5d85e359c5995a155f55956852751a5284e24e14e84a44a04a846646545b4223d03e439c3a536335d31e2df2a02612221e31a41651260e60a70670000be9) (l 0x1b5d85dc5995975a255d55856251e5195224df4da4e24a14a049845a4114193da39b35b31c2dc29d25d21e1de19f15f1200e00a10610000923) (l 0x1c6db69e65d65a66561f61a6255e15e05e55a35a25a656556456651b51c4dc49d45d41e3de39f35f3202e02a12612221e21a31631240e40a606600009e7) e) (n (l 0x1d6dc6dc65a66161a61f5dd5d85e259e5995a756455a56752051f5274e34de4e74a64a54a045b45c41d3de39f3603212e12a22622231e31a41641250e50a60660000ae8) (l 0x207a271d65a65f61b6215e059b5a155a55656351851751d4dc4d74e849e4994a746445b46742541a4273e63e23e83a73a339f35d35f31e3242dc2e02a12622231e41a51651260e60a80680000ca9) e e) (n (l 0x1f7a071d65a65f61b6205da5d85e359b5a155c55656251e5195284e64da4e84a749b4a846246146842542441d3dc3e339d39e35f3202e12a22632241e41a51651260e60a70670000be9) (l 0x1f69b69d65c65a66061e61b6275e15db5e75a259c5a756656556752452351e4dd4dc49d45e41f3df3a03603212e12a22622231e31a41641250e50a60660000a68) e e)) (n (n (l 0x1b69e65f61b6196205dc5d95e159c59a5a255d55a56852751b5284e54de4e84a649d4a846446346541c4223df3e43a03a336135d31e2df2a02612221e31a41651260e60a70670000be9) (l 0x1f6db6a465c66361c61a61e5dd5d95e059d59a5a856655b56852551c5284e74de4e84a24a14a145f46242041d3de39f3603212e22a32632241e41a51651260e60a70670000b69) (l 0x1a6196235db5d85e259c5995a255e55d56252051f5234e24e14d949a45a41b3db39c35c31d2dd29e25e21f1df1a01601210e10a30630000924) e) (n (l 0x1d6dc6df69e69c61961e5d95e059d5975a155f5585675235195274e24e14e74a64a04a746546446241a41b3dc39d35e31f2e02a12622231e31a41641250e50a60660000b28) (l 0x1d6dc6df65a65c61a6205de5d85e759d5995a656255a56652351e5264e54e44e74a64a14a145b46041f41c3dd39e35f3202e12a22622231e31a41641250e50a70670000b28) (l 0x1d71e6df65b66061c61961e5dd5da5e25a159a5a856355a56852451f5284e54e04e84a74a64a145c46241b41d3de39f3603212e22a32632241e41a51651260e60a70670000b69) e) (n (l 0x1f75e75e69b6a265b66361c61a6205df5d95e85a759b5a856655c5685215205284e54e44dc4a145245d41e3df3a03613222e22a32632241e41a51651260e60a70670000b29) (l 0x1e76069b6a165b65d61c6196275de5da5e65a559b5a656255c5665245235274e64df4dc49f45245d41e3df3a03603212e12a22622231e31a41641250e50a70670000ae8) e e) (n (l 0x1d71f6de6de65c6196215da5d85e259a5a055d5565675235195274e44da4e74a049f4a746646546141b41c3dd39e35f3202e12a22622231e31a41641250e50a60660000b28) (l 0x1551d4d74d44dd49849649d45a45945d41c41b4163d53d43953563172d72982582191d919a15a11b0db09c05c000079e) e e)) (n (n (l 0x1c6da66161a61e5db5d85e259c5995a055d55956752451a5274df4dd4e74a549e4a746646345b41f3d03e339c3a136036432231d2de29f2602211e21a31641250e50a60660000ba8) (l 0x1b69e61961f5da5d95dd59c5985a556055956552151b5254e24dc4e54a44a349d45a45b41c3dd39e35e31f2df2a02602211e11a21621230e30a40640000a26) (l 0x1859759f55955755f51b51a51f4dd4dc4e049f49e4a04564574183d839935931a2da29b25b21c1dc19d15d11e0de0a00600000861) e) (n (l 0x1d6dc6df69e69c61961e5d95e159d5975a055f5585675235195274e44e04e74a54a14a746646246241a41b3dc39d35e31f2e02a12622231e31a41641250e50a60660000b28) (l 0x2071d71f6de6df65a65d61a6215de5d85e85a05995a756555a5675225215274e44e34e84a74a64a245b45c41d3de39f3603212e22a32632241e41a51651260e60a80680000b69) (l 0x206df6dc6e26a169c6a866365c66862461d6285e55de5e85a75a659d55e51551d4de49f45f4203e03a13613222e22a32632241e41a51651260e60a70670000a69) e) (n (l 0x2275c65e61e5db5df59c5a55585605185244d64d44e649a4974a145a45946041b41941f3dd3da3e33a13953a836335c36832731b3282e52e22e82a62a429f25e26721d2201e11a21631240e50a60670000d69) (l 0x266de65a65f61b61a61d5dc5d95e55a359a5a556055c5655225215264e54e44dd49b49c45d41e3de39f35f3202e02a12612221e21a31631240e40a60660000a67) e e) (n (l 0x1f7a075d71c69e65a66261b6235db5d95e159f5985a856555a56852451b5284e14e04e84a74a649c46241141d3de39f3603212e22a32632241e41a51651260e60a70670000b69) (l 0x1a65c6196235dd5d95e459e5985a355f55b5635215205244e34e24db49a49a45b41c3dc39d35d31e2de29f25f2201e01a11611220e20a406400009a5) e e)) (n (n (l 0x1c6da65f61a6205db5d95de59c5985a155d55956752651a5274e34de4e74a549d4a746446246241b4213df3e33a039c35d31e2df2a02612221e31a41641250e50a60660000b68) (l 0x2875f72169b6a265b65e61d6196285dc5da5e75a559b5a756455c56752651e5274e34e04e049f49d45e41f3e03a13613222e22a32632241e41a51651260e60a80680000b29) (l 0x2771e69c69b69f65d65b66662061b6265e25e15e65a45a35a756656555c51d4d44dd49e45e41f3df3a03603212e12a22622231e31a41641250e50a70670000a68) e) (n (l 0x1e65a65d61a61f5db5d85e059c5995a656155a56652251b5264e34dc4e64a54a449f45e46041d41b3dc39d35e31f2e02a12612221e21a31631240e40a50650000aa7) (l 0x1e71d71d69b6a165b65f61e6196275e55db5e85a359a5a756455f5675225205284e74e64e049c49d45e41f3e03a13613222e22a32632241e41a51651260e60a80680000b29) e e) (n (l 0x2275f71c65a65e61b6245d85e05a355955656051b5214da4d44de49d4964a145f45746842541a4283e63db3e83a43a33a836736235e31c3252dd2df2a02612221e31a41651260e60a70670000ca9) (l 0x1d6db69e65a65f61c6196255e05da5e55a159c5a55635625665255245264db4dc49d45d41e3de39f35f3202e02a12612221e21a31631240e40a60660000a27) e e) (n (l 0x1d71b65c61a61f5db5e25975a055a55956051d5165214de4d84e349e4994a846445b46842641a4283e53e23e83a73a139f35c35f31e3252dd2e42a32a02612221e31a41651260e60a70670000ca9) (l 0x1d6dc6de69c6a765f65a66862061b6265e15dc5e65a35a25a756656456852652551f4dd4e049e49d45e4203df3a13613222e22a32632241e41a51651270e70a80680000b29) e e))) (n (n (n (l 0x1c6da66161a61e5db5d85e259c5995a055d55956752451a5274e34de4e74a549d4a746645f45b41f3d03e339c3a136036432231d2de29f2602211e21a31641250e50a60660000ba8) (l 0x1e76072365961f5da5e259b5975a155b55855e51c51a51f4dd4d84e84a04994a846745a46842641b4283e53e43e239c3a135e36431d3252e32df2a02612221e31a41651260e60a70670000c69) (l 0x1b69c65a66361d61a6245de5d95e35a059f5a45635615655235225254db4db49c45c41d3dd39e35e31f2df2a02602211e11a21621240e40a506500009e6) e) (n (l 0x1f75e75c6da65e61a6205db5d85e359c5995a155f55956852751a5284e44e04e84a64a14a846546245b4223d03e439c3a536335d31e2df2a02612221e31a41651260e60a70670000be9) (l 0x1d71c6e165a65b61a6205de5d85e759d5995a655f55a56652551e5264e44e34e74a64a249b45f4114223dc3e13a039d35e31f2e02a12622231e31a41641250e50a70670000b68) (l 0x1e71d6e065f61c6196215db5d95df59d59a5a255e55a56852551a5284e34e04e84a44a14a846746646241b4233dc3dd39e35f3202e12a22632241e41a51651260e60a70670000ba9) e) (n (l 0x1d71c6dd65a66261a61f5db5d85e359e5995a756455a56752051f5274e64de4e74a54a149b4604114213dc3dd39e35f3202e12a22622231e31a41641250e50a60660000b28) (l 0x2079d71d65a65f61b6205db5e159a5975a255856151c5155284de4d94e74a649a4a746545b4674244234283e73e23df39d39f35e36331c3202e12a22632241e41a51651260e60a80680000c69) e e) (n (l 0x1e75f72165e61a61f5db5e059a5975a355b55956051d5195224dc4d84e84a749a4a846645b4684224214283e53e43e339c3a435d35e31f2e02a12622231e41a51651260e60a70670000c29) (l 0x1c69a65e61961d5db5d85e559f5995a556055b5655225215254e44e34dd49c49a45b41c3dd39e35e31f2df2a02602211e11a21621230e30a406400009e6) e e)) (n (n (l 0x1c6da65f61a6205db5d95de59c5985a155d55956752651a5274e24de4e74a549d4a746446346241b4213df3e33a039c35d31e2df2a02612221e31a41641250e50a60660000b68) (l 0x1d71f69c65a66161b6225db5d95de59d5985a756555a56752451b5274e64de4e74a34a04a045f45c41d3de39f3603212e12a22622231e31a41641250e50a60660000ae8) (l 0x215d95985975a055a55856051c51b5204de4dd4e14a049f4974584193d939a35a31b2db29c25c21d1dd19e15e11f0df0a106100008a2) e) (n (l 0x1e71d71f6db69a61961d5d95e059f5975a155e5585675225195274e44e04e74a54a14a746646345a4223d03e339b39c35d31e2df2a02612221e31a41641250e50a60660000b68) (l 0x1d71c6e165a65b61a6205de5d85e759d5995a655f55a56652351e5264e44e24e74a64a549b45f4114223dc3e13a039d35e31f2e02a12622231e31a41641250e50a70670000b68) (l 0x1d71e6e065d65a66262161a61f5dc5db5e85a559a5a856655e56852751f5284e44e34e049b4a145c45d41e3df3a03613222e22a32632241e41a51651260e60a70670000b29) e) (n (l 0x1f75e75e69b6a265b66361c61a6205df5d95e85a759b5a856555c5685265205284e44e14dc4a145245d41e3df3a03613222e22a32632241e41a51651260e60a70670000b29) (l 0x1e75f6e169c69d65b66261c6196285de5da5e75a559b5a756455c5675235205284e74e64e049f49d45e41f3e03a13613222e22a32632241e41a51651260e60a80680000b29) e e) (n (l 0x2176072366061a61e5dd5de59b59f55a55956251c5165284d94d74e849b4984a746445a46742641b4273e33e23e73a53a139f35c35f31e3242dd2e02a12622231e41a51651260e60a80680000ca9) (l 0x1c4d64d44dc49749549c45945845c41b41a4143d538f3943553162d62972572181d819915911a0da09b05b000075d) e e)) (n (n (l 0x1b69e65f61b6196215dc5d95e059c59a5a255d55a56852351b5284e44de4e84a649d4a846746546541c4223df3e33a03a436135d31e2df2a02612221e31a41651260e60a70670000be9) (l 0x2875e71f6de65a66261a6215dd5d85e059f59c5a855b55956752551a5274e64db4e74a14a04a746446346241c41d3de39f3603212e22a32632241e41a51651260e60a80680000ba9) (l 0x1c6de65b65a65f61d61a6265e05da5e65a159c5a656356256652552451b4dd49349c45d41e3de39f35f3202e02a12612221e21a31631240e40a50650000a27) e) (n (l 0x2075e76171f71e65a65f61a6205db5d85e25a15995a856455a56852751b5284e34e24e84a64a549b46341141c3dd39e35f3202e12a22632241e41a51651260e60a70670000b69) (l 0x2071d71f6de6df65a65d61a6215de5d85e85a05995a756555a5675235215274e44e24e84a74a64a245b45c41d3de39f3603212e22a32632241e41a51651260e60a80680000b69) (l 0x121d21921521120d709209205201a5d95d85e259b5985a255d55c56251f51e5224e14e04d849945941a3da39b35b31c2dc29d25d21e1de19f15f1200e00a106100248a3) e) (n (l 0x1e75b69d65f61e5db5df59c5a55585605185224d74d44e34994964a145a45946041c41a4243e13d53e83a439b3a836735c3683233223282e62e52df29e2a625d2602211e21a31641250e60a70670000d29) (l 0x1e71d72169b69d65b66261f6196285de5da5e75a559b5a756655f5675245235284e74e04e049c49d45e41f3e03a13613222e22a32632241e41a51651260e60a80680000b29) e e) (n (l 0x1d72065a66161a61c5db5d85de59d5995a656255a56652551b5264df4de4e64a44a349b45f41141c3dd39e35f3202e02a12612221e21a31631240e40a50650000aa7) (l 0x1b6196235dc5d85e259d5995a255e55a56252051f5234e24e14d949a45245a41b3db39c35c31d2dd29e25e21f1df1a01601210e10a30630000964) e e)) (n (n (l 0x1c69b69b61961f5d95dd59c5975a055e5585665255195264e24dd4e64a349e4a646446146141a4203df3db39c35d31e2df2a02612221e21a31631240e40a50650000ae7) (l 0x2776069b6a165b65e61d6196275dc5da5e65a459b5a656255c56652351e5264e54df4dc49f45245d41e3df3a03603212e12a22622231e31a41641250e50a70670000ae8) (l 0x2771d69c69b69f65e65b66662061b6265e25e15e65a45a35a756656555c51d4dd49e45e41f3df3a03603212e12a22622231e31a41641250e50a70670000a28) e) (n (l 0x1d71c6dd65a66261a61e5db5d85e359f5995a756455a56752051f5274e14de4e74a64a549b4604114213dc3dd39e35f3202e12a22622231e31a41641250e50a60660000b28) (l 0x1e6dc6e069c69f65d65a66762261c6285e55db5e75a159d5a756456356852752651f4de4dd49e45f4203e03a13613222e22a32632241e41a51651260e60a80680000ae9) e e) (n (l 0x1e75f71c65a65e61b6225d85e35995a055b56151a5155204dd4d64e149f4974a846745a46842641b4283e33e23e83a53a439e35c36431d31f2e02a12622231e41a51651260e60a70670000c69) (l 0x1b65c61961d5da5d85e359e5995a355f55a5635215205244e34e24e449b49a45b41c3dc39d35d31e2de29f25f2201e01a11611220e20a406400009a5) e e) (n (l 0x1f71a66261b6215db5d95de59c59a5a055d55856351d5195284e44da4e84a549b4a846745f46842642041e3dd3e139c3a235e36432331f2e02a12622231e41a51651260e60a70670000c29) (l 0x2671f69b69d65c65b66761e61a6255e05db5e55a25a15a656556356752552451e4dd4dc49d45e41f3df3a03603212e12a22622231e31a41641260e60a70670000aa8) e e))) (n (n (n (l 0x1c6db69a6196215d95de59c5975a055d55856651f5195264e24de4e64a349d4a646546445a41f3d03e239b3a136035c31d2de29f2602211e21a31631240e40a50650000b27) (l 0x2071d71d6a165961f5da5e259b5975a555b55855f51e5185284e04d94e84a749a4a846645b46842442341e3dd3e239c3a335e36432131f2e02a12622231e41a51651260e60a70670000c29) (l 0x1f6dc6e069d69c6a865e65b66762161c6275e35e25e75a55a45a856756655e51d51d4de49f45f4203e03a13613222e22a32632241e41a51651260e60a80680000aa9) e) (n (l 0x1e71d71f6da65d61a6225db5d95e159f5985a055e55956852551a5284e34e14e84a74a04a846646446341b4243e23dc39d35e31f2e02a12622231e41a51651260e60a70670000ba9) (l 0x1d71f69b69b66061c6196215de5d95e859d59a5a756455b56752651e5274e54e24e84a74a34a345c46141f4223e03dd39e35f3202e12a22632241e41a51651260e60a80680000ba9) (l 0x1d7206de66161961f5db5d95e259c59859e55d55a56351f51a5284e54da4e84a44a24a84674604684264214233dc3e439b39d35e31f2e02a12622231e41a51651260e60a70670000be9) e) (n (l 0x1d71d69b69e66361b6196205dc5d95e459f59a5a856755b56852251f5284e64de4e84a54a14a145c46242041d3de39f3603212e22a32632241e41a51651260e60a70670000b69) (l 0x2075e71f6a265b65d61a61e5db5d85e159f59c5a856055956752551a5274e64db4e74a44a34a846746146241c41d3de39f3603212e22a32632241e41a51651260e60a80680000ba9) e e) (n (l 0x1d71e6df65c61961e5da5d85e259a5a155d55656051f51b5274e34d94e74a449a4a74614604674264254223db3dc39d35e31f2e02a12622231e31a41641250e50a60660000b68) (l 0x1e6dc6df69d69b6a166065c66862261c6285e35dd5e85a55a45a856756655d51e4de49f45f4203e03a13613222e22a32632241e41a51651260e60a70670000a69) e e)) (n (n (l 0x1c6db69a6196215d95de59c5975a055d5585665245195264e24de4e64a349d4a646545f45a41f3d03e239b3a136035c31d2de29f2602211e21a31631240e40a50650000b27) (l 0x1d72165a66061a61c5db5d85de59d5995a656355a56652551b5264e24de4e64a449f49b45f41141c3dd39e35f3202e02a12612221e21a31631240e40a50650000aa7) (l 0x1759f55655e51851751e4da4d94de49c49b49f45e45d4554163d73983583192d929a25a21b1db19c15c11d0dd09f05f0000820) e) (n (l 0x1f75e75c6da65e61a6205db5d85e359c5995a155f55956852751a5284e24e14e84a44a04a846646545b4223d03e539c3a436335d31e2df2a02612221e31a41651260e60a70670000be9) (l 0x1d71f69b69b66061c6196215de5d95e859d59a5a756455b56752651e5274e54e24e84a74a34a245c46141f4233e03dd39e35f3202e12a22632241e41a51651260e60a80680000ba9) (l 0x1d71e6dc6e165d65a66261f61a6285e35da5e85a659e5a856756056852552451f4dc4e049b49d45e41f3e03a13613222e22a32632241e41a51651260e60a70670000ae9) e) (n (l 0x1e69b6a065b65f61c6196215dd5da5e75a259b5a756355c56752451d5274e64e54df49e49c45d41e3df3a03603212e12a22622231e31a41641250e50a60660000aa8) (l 0x1e76069b6a165b65d61c6196275de5da5e65a259b5a656355c56652451f5274e64e54dc49f45245d41e3df3a03603212e12a22622231e31a41641250e50a70670000ae8) e e) (n (l 0x1e76072065a66161d5db5df59a5985a255c55756851b5195284de4d84e74a549a4a746445b4674224214273e63e33df39c39f35d36331e3202e12a22632241e41a51651260e60a80680000c69) (l 0x1c6df65a65d61b61a6265de5d95e55a359a5a556055c5655225215264e54e44de49d49b45c41d3de39f35f3202e02a12612221e21a31631240e40a60660000a67) e e)) (n (n (l 0x1c6db69a6196205d95dd59c5975a155e55856651f5195264e34dd4e64a449e4a646546245a41f3d03e239b3a136035c31d2de29f2602211e21a31631240e40a50650000b27) (l 0x2875f71e71e6e165a66261a6205dd5d85e859b5995a756555a56752651b5274e04df4e74a44a34a145c45d41e3df3a03613222e22a32632241e41a51651260e60a80680000b69) (l 0x1961c5db5d85e359d5985a355e55a56352051f5234e24e14da49949945a41b3db39c35c31d2dd29e25e21f1df1a01601210e10a20620000924) e) (n (l 0x2075e76171f71e65a65f61a6205db5d85e25a15995a856555a56852751b5284e44e24e84a64a349b46341141c3dd39e35f3202e12a22632241e41a51651260e60a70670000b69) (l 0x1d69b69e65b65f61c6196275e05da5e65a459b5a656155c5665235225274e64e54df49d4a045e45c41d3de39f3603212e12a22622231e31a41641250e50a70670000ae8) (l 0x1c31b31a2d92d82972962552542132121d11d018f18e14d14c10b10a0c90c8087086045044003002001000071d) e) (n (l 0x2171f6dd61a61e5d95e25975a055655f5195204da4d44dd49c4954a345b4584674244194273e63da3e73a33a23a736536135e31b31e2dd2e429c29f2602211e21a31641250e50a60660000c68) (l 0x1e71d72169b69d65b66261f6196285de5da5e75a359b5a756555f5675245205284e74e64e049c49d45e41f3e03a13613222e22a32632241e41a51651260e60a80680000b29) e e) (n (l 0x1b69c65b61d5e259a5a155955756051c5185234d84d74de49d49a49f45e45946041f4164283e53db3e83a439c3a83673613683263223272dd2e429e2a625f2652232201e11a21631240e50a60670000d29) (l 0x1e71d71d69b69f65b66761e6196285e05da5e65a259b5a65645635675265215284e64e54e149c4a045f45d41e3df3a03613222e22a32632241e41a51651270e70a80680000b69) e e)) (n (n (l 0x1e71d71f6db69a61961d5d95e159f5975a055e5585675225195274e34e14e74a64a04a746546445a4223d03e339b39c35d31e2df2a02612221e31a41641250e50a60660000b68) (l 0x206dc6e169c6a265d65a66361e61b6285e45dc5e85a559d5a856655e56852751f51d4df49349e45f4203e03a13613222e22a32632241e41a51651260e60a70670000ae9) (l 0x2569b69b65d61c6196245de5d95e45a059f5a456256156552452351a4db49c45c41d3dd39e35e31f2df2a02602211e11a21621230e30a506500009a6) e) (n (l 0x1d71d69b69f66361b6196205dc5d95e459e59a5a856755b56852151f5284e64de4e84a54a24a145c46242041d3de39f3603212e22a32632241e41a51651260e60a70670000b69) (l 0x266df65a65d61b61a61e5dc5d95e55a259a5a556355c5655215205264e54e44de49d49b45c41d3de39f35f3202e02a12612221e21a31631240e40a60660000a67) e e) (n (l 0x1f7a171d65b6626205d85de59a5a055b55656451a51851d4dc4d74e349f4994a846545a46842741b4283e33e23e83a63a13a535c36431d31e2df2a02612221e31a41651260e60a70670000c69) (l 0x1d6de69b6a165c65a66261f61c6285e45db5e85a359c5a856556056852752651f4de4e049d49d45e41f3e03a13613222e22a32632241e41a51651260e60a70670000ae9) e e) (n (l 0x1d6db6a065c66461c61a61f5de5d95e159e59a5a856355b56852551c5284e64df4e84a74a249d4604114223dd3e33a139e35f3202e12a22632241e41a51651260e60a70670000ba9) (l 0x1c6db69e65a66561d6196245e15da5e45a059f5a556456256652452351d4dc4e649b49c45d41e3de39f35f3202e02a12612221e21a31631250e50a60660000a67) e e))))

private def g7_s0 : List Nat := [0x4cc2830ac43148f234486391454461c43a4648cb9330a0c2b10c523c8d1218e4515118710e9197005899850615886291e46890c7228a8b0b18710e9197065899850615886291e46890c7228a8b0b18710e919704589985151a16a2e61f234914245448461c432465c51639952455e91a24525932a948852332e1592341,0x2cc28b0ac430c8f239486391454661c4364648cb8b30a2c30c890be47290c7228a8cc3886c8cb802c2cc28b0ac430c8f234a165218e4515198710c9197065859851615886191e46942ca431c8a2a330e219232e08b08b0ac428a8d0b487c8d245948545cc388648cb8c2c,0x4f34b1bf2408450bceb8d32bb0dacaa89a489c69879650e35040848a184080003b99566546157a4525922ab488d2332e15b2341,0x22c2cc8a22290c5612644611244461c23329a48e295f80c42179d6d96165dc69551349138d3c12ca1e7a082401851030800704c08b0b322888a431584991184491118708cc669237e242182579d6dc6585d669551349130038d3cb2812079c62451030800b00c269637e242182479d6dc6585d669551349130338d3cb2822079c62451010000b0cc269637e242182479d6dc6585d669551349130238d3cb2832079c62451010000b08c269647e281086375e6dc6585d66955124d130538d3ca2c41e72062430810000314c269647e281086375e6dc6585d66955124d130438d3ca2c51e72062430810000310c0c2a9523248b4b496aad1590aab48a522148c2b41,0x41856218a4791ccc2890c7228a88c388748c919710615886291e47330a2431c8a2a230e21d232e00b0830f2358851218a458588b18710e919708580915151a16a2e61f234916661448461c432465c51639952454291a24525932af48a52332e1592341,0xb30ac430c8f2345865218e4515198710d919232e050ab30ac430c8f2345865218e4515198710c919706580a156615886191e468b0ca431c8a2a330e219232e08b0122ac428a8d0b487c8d161948545cc388648cb8c2c,0x598506166452190c24c8ac22488a22330e119b4f34b1491c301afbceb6d32b30e2eaa89a48a078a71859541240c20e18408000b8a68598506166452190c24c8ac22488a22330e119acf34b1491c301afbceb6d32b30e2eaa89a48a078871859541240c28e18408000b9061e64599121690d611244511198708cd44349e49a38a181f95d79b71a65859755449344d0d03ce2cc08a2481c6040144004c3349e49a38a181f95d79b71a65859755449344d0903ce2cc0ca2481c6040144004c234,0x2692395f8a042179d71b6585da59551349138d3cc2ca1e72062410051030801b30aab0a9522d2d25aab1568ade915a4615b2341,0x22c2cc8a4315849915844911444461c233622c3cc8b32290d611244511118708cd803422c3cc8b32290d611244511161630e119b06684587991664521ac22488a222c2c61c233608d1cc8ac22488a434a14285264511121630e119b0e68e645611244521a50a142932288890b18708cd863442a2c288c22d0d21aa3446428aa2228e119ccd1c524b0c073ef3ae34cb0bb6b2aa2692281e09a61654e49000610e30a2003609c2151614461168690d51a23214551114708ce669238a17e095e75c69b6585d65544d244e0103cd30b0492881c61440c2007c0389a58e285f82479d71a6d961759551349138340f34c2c224a2071851010001f0ce269638a17e091e75c69b6585d65544d244e0903cd30b0c92881c6144040007c2389a592285f82379d71a6d961759551349138540f34c2c424a2071830810000f14e269648a17e08de75c69b6585d65544d244e1103cd30b1492881c60c2040003c438,0x1330a4c2830af23c8c621448629198630e21d232465499850615e4485f2318851218a46618c388748ca80284cc2930af2342d45f23491512198630e219232a2ca1cca932a48abd23448a4b656b48a52332e1592341,0x2c42908b4b68710d21b23984411a116854884611884561ad2b4b0b2ba1722c78740152ab42c90ab22b44242e21c08acae85c8be8750c38340152ab42c90ab22b44242e21c08acae85c8be8750c28240152ab42cc42910b43887c8d95d0b91748cc8c40,0x45879916644991444521b242b08922230d91c23329a59228df84c42075e6d96165dc69551349138d3c528b227a072441830810002b14c08b0f322cc89322888a436485611244461b238466334b2451bf098840ebcdb2c2cbb8d2aa2692271a78851644f40e48a3061020005645879916644991444521b242b08922230e1198886134b1bf12104323af36e32c2eb34aa892689819c69e51610e44e312288080013866134b1bf12104323af36e32c2eb34aa892689811c69e51618e44e312288080013846061548552a46491496aad15d0aad48ad22948c2b41,0x16219485121e46a8d661458619198710d21b23246645886521217c8d51acc28b0c32330e21a43646641182521448685a8be46a8d245458661c4348648cc8b30,0x2cc2830f322cc8932290d9215844911444661b238466d3cd2452c70c06beebcdb4cacc38baaa2692281e19c59855049030438a2020006619a166141879916644991486c90ac22488a22330d91c23359e692296386035f75e6da65661c5d551349140f08e2cc2a82481831c5101000332cc3cc89322b08922290d91b24288890b98708cd4234,0x8b0f322cc8932290d9215844911444461b238466c45879916644991486c90ac22488a22230e119b0c68e6449915844911486c8da85648511121630e119b0a68e6449915844911486c8da85648511121630e119b086885458512144611486a8d11b243428aa2228e119ccd2c72450c073eebce34cb0bb6b2aa2692281e39a59854e49030610a2020006e39c21516144851184521aa3446c90d0a2a888a38467334b1c914301cfbaf38d32c2edacaa89a48a078c69661539240e18428808001b9851214461121690d518a3446c90aa2308ce46389a48e28607e579d71a6d961759551349138140f34c2c02892071851030802f04e269238a181f95e75c69b6585d65544d244e0103cd30b04a2481c61440c200bc038,0x1128b222488ca3846528b0a2428ac2228d11992251644491194628e1194a2c28ac2288cc823044a2c88922328c51c232945851584585a233214c1128b222488ca314708ca51614561161688cc8430322248890b94628e11a50a14294a2428ac2288cc8130322248890b94628e11a50a14294a2428ac2288cc803044a2488c235a152850a15851214561111688cc873052aac2a9523248b4b496aae1590aab48a522148a2b41,0x26614984921894565a43e96d2e61d2336352aa50cc43110c24322d45ad2acad85d4368710c18134352aa50cc43110c24322d45ad2acad85d4368710c08034,0x732a48a8522c48a4b2655e914a4665c2b2468459548616572ae61948b230a2a2c2899513c524b347042fbce18834caec36b2aea89a489e19c69651048c10828e080021866144f1492cd1c10bef38620d32bb0dacabaa2692278471a59441230620a3820008611804a15944a594388690c91ca36287a5b233e428a850a44309092b5a55295988485b4328710c1813c428a850a44309092b5a55295988485b4328710c0803c10c0c40,0x732accad42b32d25922af48ad22348c2b646845955a4521859592b95730d6619185151916644186a212886191e47330a2431c8a2a230e21b232464c4186a212886191e47330a2431c8a2a230e2192326089083094428a8b0b987c8e6614485458c388648c9882410c0c40,0xb30c0c2cc8a432184991a844911444661c232ea259e48e29a085e75c6df6996165d55134912c340f38d3092822071810051004b0cb289679238a682179d71b7da6585975544d244b0903ce34c24a0c81c6040144012c22ca259a48e29e085e75c6df6996165d55124d12c140f38d3092802071830851004704b289669238a782179d71b7da65859755449344b0103ce34c24a0481c60c2144011c02c,0x279a59228d08607de75c6d96176965544d244e3cd30b2892281871440c2040013d4aab0aac8a9522d2d25aab1570ade915a4515b2341,0x54a3128b0a2c88b4348728e1190a2b088a3446653cd2472c464303eeb8db4caec3caaca2692280679c69651341010e30a2020009e1982a5189458516445a1a4394708c851584451a23319e69238a58607dd71b69e6576155944d244c0903ce34b2890c81c6144040014c2309e69638a48607dd71b69e6576155944d244c1503ce34b2891081c60c2040014c5309e69638a48607dd71b69e6576155944d244c1103ce34b2891481c60c2040014c4309e69648a38607dd71b69e6576155944d244c1d03ce34b2891881440c204000fc7309e69648a38607dd71b69e6576155944d244c1903ce34b2891c81440c204000fc630,0x8a8d4b69730c11acc32a8c8a228ce90b08422888b236a55695a6459588b2e2ce054ac30a822b0b886d4aa28b310b2b117d0ea18706702a56185411585c436a5514598859588be8750c28238152b290a24290f91b52acac45cc3a464441c295561548552a46491496aae15d0aad48ad22948a2b41,0x399526549155a45891496cade914a4665c2b246845986221e9730c61843647308a42208ce8b22ca22f4a910a822a422cae45f436863c39c06955916621887c8d22165722e61b232220e0c40,0x166181879916644991486c90d422488a22330d91c232ea259a39229e085e75c6df6996165d55124d12c140f38d3092802061c30851005f04b289668e48a782179d71b7da65859755449344b0103ce34c24a0481870c2144017c02c,0x2a518945851214591148728e11b243428ac2228d11994f2cd1c9119042fbae36d32bb0f2ab289a48a029e71a59255040838c0801840318a60a9462516144851644521ca3846c90d0a2b088a3446633cb3472446410beeb8db4caec3caaca2692280879c69649541028e302006100c6a945851214591121690e518a3846c90ac2288cc44309e69648a38607dd71b69e6576155944d244c1d03ce34b2891881440c2040016c7309e69648a38607dd71b69e6576155944d244c1903ce34b2891c81440c2040016c630,0x1492b123cae1957a452910a46a5c4b25648d18230d2a330d2550954a454546851a56aacf8f44,0xa896925e570cabd22b488d2352e25b2b6468c6914461a54645cc349556614546851a56aacf8f44]
private theorem g7_ok0 : verifyRange 41 376 g7_gt 0 g7_s0 = true := by decide +kernel
private def g7_s1 : List Nat := [0x2521e46b10a243148b4388748c919d4d1c90c52b6fc0f3a822e34c32b2eaa6a247033d069851678038c490184288037827134724314adbf03cea08b8d30cacbaa9a891c04f41a61459e08e31240610a200de01c4d1cb0c5236fc0f3a822e34c32b2eaa6a247073d069851678438c49008028803786713472c3148dbf03cea08b8d30cacbaa9a891c14f41a61459e18e31240200a200de11c4d1cb243136fc0f3a822e34c32b2eaa6a2470f3d069851678c4901840802880358e713472c90c4dbf03cea08b8d30cacbaa9a891c34f41a61459e39240610200a200d631c2521a17c8d2450915121516d0e219233a09232c0a2b245524509155914605881a16a2e7a7383ce0d30d0c2b2e25a434494861548461c43419a48a38656dc81d7de4506996175954d44819cc2cd28e3c02481441c60c2019c1409a48a38656dc81d7de4506996175954d44809cc2cd28e3c12481441c60c2019c0409a58a38646dc81d7de4506996175954d44839cc2cd28e3c22481441c6040019c3409a58a38646dc81d7de4506996175954d44829cc2cd28e3c32481441c6040019c2409a296486371b81d7de4506996175954d44859cc2cd28f3842480c20401c6015c5409a296486371b81d7de4506996175954d44849cc2cd28f3852480c20401c6015c44030c2b2e25a434494861548461c43459a19238a581d71b7de45a6585d65544d205030b3ce34a0071851030892003b051268648e296075c6df79169961759551348040c2cf38d2811c61440c224800ec0449a19638a481d71b7de45a6585d65544d20d030b3ce34a0871851010092003b0d1268658e292075c6df79169961759551348240c2cf38d2831c614404024800ec244,0x9a59238a181f79d71b69961759551349140f38d30b289207185103081000739a59218e281d6dc7de45a6585d65544d21d030b38f34a185109203081000231d1269648638a075b71f79169961759551348640c2ce3cd2871442480c2040008c644,0x42a3428aa22b0d21aa34470b090a230c51c233a42a3428aa22b0d21aa314688e16118708ce803842a3428aa22b0d21aa314688e16161630e119d06708546851544561a4354628d11c2c2c2c61c233a08e10a8d0a2a88ac3486a8d11a50a142c2c24288c38467429c2151a14551158690d51a234a14285858485118708ce8438732a48aa4b2655e914a44291a2461592345,0x1661854585118690d51a2391848515446618a38467c854585121630d21aa314688e461544661c233e10f0b30c2a2c288c3486a8d11a50b23090a2a88cc38467c09e1661854585118690d51a234a16461214551198708cf803c,0x9e49a58e282145f79d71a65761b59551348f40e34ca0a2c92071830810051007f732accaa4b86949157a456911a4615b2345,0x8b0b322b0d218ac30b09322488a22308cfa792396286680f7de71b6995d87565544d244140e3683002ca2480c21c614401fc13c22c2cc8ac34862b0c2c24c89222888c233d9e39648a18267de71b75a6585d65544d23c045038d04c2ca2481440c21c6020c03c9e39a48a18257de71b75a6585d65544d23c345038d08c2ca2481440401c6020c33c9e39a48a18257de71b75a6585d65544d23c245038d0cc2ca2481440401c6020c23c9e69648a182379f71b75a6585d65535123c745034e18c2ca2481440c204001ec73c9e69648a182379f71b75a6585d65535123c645034e1cc2ca2481440c204001ec63c,0x830c2a2c2890a290d51a238585921a14551118628e119d10618545851214521aa34470b0b243428aa2230e119d0870e655995265525c34a48abd22b488d22948c2b45,0x2151a144851544521aa3447230b242c28cc314708cf942890a2a8890b486a8c51a23918592198708cf823c42a342890a2a88a4354688d6859185921614661c233e04f10a8d0a2428aa2290d51a235a16461648585198708cf803c,0x1161e645991264561a438585921244511164708cfa79258e286680f7de71b6995d875655351244140e3683002ca2481c60c2144023c13c22c3cc8b3224c8ac34870b0b242488a222c8e119ecf24b1c50cd01efbce36d32bb0eacaa6a2488081c6d060259449038c184288047b9912644911486c8e161648511121708cf403c9e68e48a182579f71b75a6585d65544d23c345034e08c2ca2481441c6040022c33c9e68e48a182579f71b75a6585d65544d23c245034e0cc2ca2481441c6040022c23c,0x6244891e57292c32af48a522148c4b25648d28a48c4b88690e22579452510947a594ba46a8d19048,0xa895395e57292c32af48ad22348c4b656c8d28d2288c322e618c349556619545151a56aad09048,0x2c43c8e52144853918a4621d23246853c51c92c304ce3ef24eb6d32bb0b28aa680341e72201a61650610a20e312401360a04f14724b0c1338fbc93adb4caec2ca2a9a005079c88269859418428838c49004d80813c51c934304ae3ef24eb6d32bb0b28aa680741e72211a61650200a20e312401361a04f14724d0c12b8fbc93adb4caec2ca2a9a015079c88669859408028838c49004d84813c524d2c3046e3ef24eb6d32bb0b28aa680f41e72231a61650610200a2124012e3a04f14934b0c11b8fbc93adb4caec2ca2a9a035079c88e69859418408028849004b8c80a48791a48a122a24342d45b4388648d1914030c2b2d21a24a430aa4312c61c43499e48e296182675c7de49b69961759551304f39140034c2ca0c22481c6144024c1489e48e296182675c7de49b69961759551300f39140134c2ca0c22481c6144024c0489e48e29a182575c7de49b6996175955130cf39140234c2ca0402481c6144024c3489e48e29a182575c7de49b69961759551308f39140334c2ca0402481c6144024c2489e696292182371d7de49b6996175955131cf39044634c2ca1442480c2040021c7489e696292182371d7de49b69961759551318f39044734c2ca1442480c2040021c648,0x259238628107dd79b7195985da55351244e3cc34b2a79892051071830810009f4422908b23046f30acc293084c2c089022b0e11a0cb24714303a83ef38db2c2cd2eaa89a45a279c61531a49038c28818408003b9680884521164608de6159852610985811204561c23419648e28607507de71b65859a5d551348a44f38c2e6349207185103081000774422908b02208de6159852610984811216b0d04a40,0x40c29c8c922308a42310c6212486618c348748c91c230a3c8a94888b88748d1218845618c3e4708c194c88c23088a2b8615a4511630c21a231a1810108,0x6515146611e9690e51c0c352c61c2326a278e58a49a181e7c96dc65a6165d551349141d3ce34b30a0481c21060c5000a7049289e396292686079f25b7196985975544d245074f38d2cc280207084183141029c024,0x4922cc0b482920c882a20b036a456914a46981290491c8310744a6059819970ad81c836a446914a4689fa00cc3148a92352c91b4c2948b4b58748e11949161848651189630c4612645111486653cd2c324711303af18d32a3692ec38aac8be99481e71a58645030a20e102001561984f34b0c91c44c0ebc634ca8da4bb0e2ab22fa652079c69611140c2883860800558460a145a1161730d21c234a54661444494928,0xd222c0c302a40b083220a88240de916a44a41646c0e41883a20d230c0a903d2c81bd228c0b4b646c0e41d13851184645cc348708d29519851112a2a825a02c22a88f4b48708d1619186a58c32d9e69258a18e07de70b6d96985d64d551d49044f38d3032891881c214404002bc32c9e69258a18e07de70b6d96985d64d551d49044f38d3022891881c314404002bc22c,0x330c52352c91b4c2148c122d2d61d238465c194451161710e51c234a5512118448882c,0x308d222a88d4b08708d1618187a58c332a259a78a392181f78c71b6996174d65547524503ce3412ca2461c8003085100b704c289669e28e48607de31c6da6585d359551d49140f38d00b2891872010c214402dc030,0x12d28cc3148c22352c91b4c2948b4b58748e119b2151a145a1161730e11a52b24aa222a8cb8b34,0x6119447a5a438468b0c8c352c619b1695e646991484485c8b458511165622cb8b34a269e58e18a481f79c35a6d96145d655d4d14903c538c2ca188247101003080bf14d289a79638629207de70d69b65851759575345240f10e30b2862091c50400c202fc434,0x5323488c4b4584991444465a4b3ea249a796386281e7cf75b6995585d67144d245038530d2c9288101003087180c314f289269e58e18a079f3dd6da65561759c51349140e10c34b24a2050400c21c6030c43ca259a792386281e7cf75b6995585d67144d245038730d2c9288181003085100c31cf289669e48e18a079f3dd6da65561759c51349140e18c34b24a2070400c2144030c63c,0x890c523128d23458665198710d21f2324728c99148c4a242e91a2c3328cc388690f91ca3261090890c523128d234a15161994661c4348648e519302484486291894691a50a8b0cca330e21a4324728c98024,0x1621a646118236985a214884221264641198690cb9cc8cca312c61a2c24c8a4a232c519f4f2472cc5c303ce447bacb4a2cc2efb6aa49a281a09071851340018438c28806582793c91cb3170c0f3911eeb2d28b30bbedaa9268a068041c6144d008610e30a2019601e4f24734a5c303ce447bacb4a2cc2efb6aa49a281a19071851340408038c28806586793c91cd2970c0f3911eeb2d28b30bbedaa9268a068441c6144d018200e30a2019611e1a58588699184608da6168852210884991904661a432d9e392694b86079c7626d96966177d45524d140f20d38c289a03081005107180c72c434c8b23846d10a442110932330d2196a991a44515c8b1868b0932288890b369e48e59a181e70f2cd8996967d45585dd6d24d140806838c289003087185100bb04d2792396686079c3cb36265a59f51561775b493450200a0e30a2410c21c614402ec0349e48e696181e70f2cd8996967d45585dd6d24d14080e838c289081007185100bb0cd279239a586079c3cb36265a59f51561775b493450202a0e30a2430401c614402ec2347323328c4b1868b093229288cb3d9e48e59a181e70b3e27596967d46176d549345034804e30a2400c21c614402cc13c9e48e59a181e70b3e27596967d46176d549345034800e30a2410c21c614402cc03c9e48e696181e70b3e27596967d46176d54934503480ce30a2420401c614402cc33c9e48e696181e70b3e27596967d46176d549345034808e30a2430401c614402cc23c34b082c,0x625a65665cab4894225265519149648d0a89e69648e285d7a041f6da71865759551349130f2cd38a2481c61440c2040031cc40]
private theorem g7_ok1 : verifyRange 41 376 g7_gt 28 g7_s1 = true := by decide +kernel
private def g7_s2 : List Nat := [0xa28a43a6849a16945a115845211084651a23369e48e69627e041d85c79a6585d655b5134913493ca3a82cc203081007185100d324d279239a589f81076171e6996175956d44d244d20f28ea0b3090c20401c6144034c83452a2b2c658a37985a614984261214625ac3419e69648e281f7a175c41a6585d655b51349124f38a34c2c81c61440c2040033c9409e69648e281f7a175c41a6585d655b51349120f38a34c2c91c61440c2040033c840,0xb30c322a48d4b246d30a322d2d61b238465ca145e1161730d21a52ab30a22308ca8a2c,0x2c23288d4b48708d1619187a58c332a279269618a381f74c71b69865e5d65535124503ce3452c824a103087181000db14c289e49a58628e07dd31c6da6197975954d449140f38d10b2092850c21c6040036c430,0x7323488c4b2868d093228888cb3ea279639268a181f3de75b6995985d551c4d245038d0cc2ca087189205101000df0cf289e58e49a28607cf79d6da65661755471349140e34230b2831c6248144040037c23ca279a39258a181f3de75b6995985d551c4d245038d14c2ca107189203081000df14f289e68e49628607cf79d6da65661755471349140e34430b2851c62480c2040037c43c,0x11556159562ac9a54854215964519145648d19108a42228e118237985a6149842618546851214561aa33e0cb14608de6169852610984851896b0cfa3a279a496181e4627cf6da65871d5975544d228d40e30b1441c60c2040248038ca3c8cf0d44,0x2491e905a91794465149442512906919235473d3491cb14303cfbae208b4daecb0b28aa694e5d079c61a51240e30200a206101ce5ce4d2472c50c0f3eeb8822d36bb2c2ca2a9a539541e71869649038c0802881840739538a216491e9069856a45e5119452510944a41a46a8e7899c510b248f4834c2b522f288ca292884a2520d235473c44e2491e9712e22579452510944a5d23246a8d04240f48348da9179446514944251290491aa39e4903d20d2324720de514944251290551cf15381207a41a474c2b522f288ca292884a2520aa39e2670240f48348e9856a45e5119452510944a415473c44e399151630d2950a5556126465114446119c9c813491c52c10bcfa2eb8834daec32b28aa691279d39869059408038c28818406b92813491c52c10bcfa2eb8834daec32b28aa691079d39869259408038c28818406b90802246a5a4be57492bd22948852312c9592345,0x4cc3130c3233088223d2e61a442d2ca5a4b2a230abd0a742f4a8d2a950c442c2fa1b43060d0b222b4a222e61ad0a42d61a431210101283d2b322a48a950852a9d08443108c8be8650c08028,0xcb4962ae15cc348708e11114664965612161750e0554515a1943122d0ad428d0a950c4432ac45d436861c18812859855a850a152a185622ea19430a0840430a269649e38a181d31c69b5976585544d27de4503ce34b04a2481c6140103080ef04c289a59278e286074c71a6d65d961551349f79140f38d2c02892071850440c203bc030,0x28865214844511896c8d11ac4a890b4332a269e59238a181f71d31b6997985d64d549445038f3412ca2481c6144003080f304c289a79648e28607dc74c6da65e61759355251140e3cd00b2892071851010c203cc030,0x798426119608da61498621120466584b586744114861084511161710d21a32ab10ca4230c8a89a59e48df82179d22269b65859c5ce5544d245034f04c24a2c71801440c203dc120a269679237e085e74889a6d961671739551349140d3c030928b1c6045103080f70080838,0x1894525a91589159632e45ac4a912cb228c8a4b2468c9246a58c368856211885a5ac348688cfa89e696386091f89178f71b69961d5d655449334740e24c18b2881440c204003ec73ca279a58e18247e245e3dc6da6587575955124cd1903893072ca205103081000fb18f0d44,0x12309442290d4a328da2158846214885a5198630d21974f2cd246fc28c4f3b036d32c2eb38aa89a45927a071a45051838c28808018407f92593cb3491bf0a313cec0db4cb0bace2aa2691641e81c69341460e30a202006101fe41628859184521a94585ca3a615a2158846214885a5198690cb872c510b2308a43528b0b9474c2b442b108c42910b4a330d21970c58a1558550a46658cb21569156a456914a4655c2b45,0x9e94e6196469118445a5c4b246b30f4b586c8e11991a21184411161710e11a52b24aa242b0c6908acb0ad28c2b45630d21c2c2b1090b121060630,0x11d2a423288d4b48708d1614185a5ac332a279668e18a481f79c31b6996135d655d5124113ce0cd2ca2451c8182101001070cc289e59a38629207de70c6da6584d759575449044f38234b2891472060c4040041c230,0x4342228c4b91690d611484525a233ea279a48e18a581f3de71b6996175957544d245038534c2ca1082471830810010b14f289e69238629607cf79c6da6585d655d51349140e10d30b2852091c60c2040042c43c,0x8e5549169692e95ca4ad48a522148c4b25648d18a48a4a2128d4b49748e5256944a5c4b246a8d0a89e69638a481f7a145071d6da5d961655351228738f34c2c62481440c2040043c740a279a58e29207de85141c75b6976585954d448a18e3cd30b1c92051030810010f1900a44,0x1291424521d2394851218e4561c43e4648ce884888b48748e52144863914a4621f233a28e02c2a522c2c45a43a47290a242b0e21f233a2ce289e58e486281f99d79c6da6585d65544d23834503c234c28b1c6248144040044c338a279639218a07e675e71b69961759551348e09140f0cd30a2c71892051010011308e11c8a522848a43a46f4aca4289092b887c8ce9038,0x59468516146618c35984851a44511194628e11a14f34b243147020fbceb6d32c2eb38aa89a488e79c6d060c49059428818408008b8e8059468516146618c35984851a44511194628e11a0cf34b243147020fbceb6d32c2eb38aa89a488c79c6d060e49059428818408008ba851614485cc318628d661a44511194708d046409e68e48a181f95e75c6da6585d65544d240344f38234c2ca2481441c6040040c3409e68e48a181f95e75c6da6585d65544d240244f38334c2ca2481441c6040040c240,0x4d14b1c9042fa2f3ae34daecb0b28aa692079c6ce61241650610a20200e302368e54691497cae9257a45691a9712d95b2345,0x9986391487c8e921448419198710d919233e4cc31c8a43e47490a2420c8cc3886c8cf803c4cc31c8a43e47490a2420c8b0b98710d919f06789986391487c8e921448419161730e21b233e08f11c890b487c8d2850a16921448419198710c919f0e788e4485a43e46942850b490a2420c8cc388648cf863c4cc29c8a43e47290a24330e21d232467334714323f04a73adb8d3cb30cae9aaa240a089f38059469818449038c28808d82709985391487c8e521448661c43a4648ce668a486381f95d6dc79a6195975535123804113c134c2ca1442480c21c6047c0389a29618e07e475b71e6986565d54d448e0d044f08d30b2851092010071811f0ce268a586381f91d6dc79a6195975535123824113c334c2ca1442480401c6047c2389a296485f82375b71e6986565d54d448e15044f10b28d309203081007180eb14e268a59217e08dd6dc79a6195975535123844113c52ca34c2480c20401c603ac438,0x4b2470c503ef38dba8b2c2ed2caa89a531c81e69859449028838c18408009196582379856614984261204625ac345,0xb10f32308c11bcc2f10a4421109323208cc34866c588799164708de214884221264661a4336a279239a58217a235c75b6997d85d65544d244f40a38b305103089207181000e33cd0a34,0x72a2b2c658a37985a614984261214625ac346a279a59238a07de85d45b6996177165544d22d030f38d2892071851030810012b2d1289e69648e281f7a17516da6585dc59551348a40c3ce34b2481c61440c204004aca44,0x2923d2e25c44af28a4a212894ba4648d51a3399151650d2950a555a12646911444611a120893cd1472c90c0f3e93a8b8db4cb0bacaa899a85071e61650a20610e3124020025e6a24f3451cb24303cfa4ea2e36d32c2eb2aa2662141c79a59428818438c49008009798882247a5a4be57292bd22948852312c9592349,0x1661e1858619c638d67121865214486618c388604e18586121738c718c359c6521448661c43022000b30f0c2c30ce31c6942ace2430ca42890cc3886043801661e1858619c638d28559c4861948512198710c08600,0x13cd1c914b0c0fa4f3ae36d32c2eb2aa268a07d071a61650611240a20e3020026e4e54691497cae5257a45691e9712d95b2349,0x2395e57492c32af48ad22348c4b656c8d39cb092b916b0d6554956521448695aab8864c4a6396125722d61acaa92aca42890d2b55710c8884c]
private theorem g7_ok2 : verifyRange 41 376 g7_gt 53 g7_s2 = true := by decide +kernel
private def g7_s3 : List Nat := [0xe46490a2431c8a32310d9192342748242e41ac8a922848a520cc02900d0b51600e7a7408e181f7a675c3e26d961a5d645551349004e02590d30b2a89c92071851030813f050238607de99d70f89b6586975915544d240038196434c2caa272481c61440c204fc0408e281f7a675c3e16d961a5d64555134900ce0a590d30b2a89c92071851010013f0d0238a07de99d70f85b6586975915544d240238396434c2caa272481c614404004fc2407234a1428592149214486391464621923421501c8d2850a1648524851218e4519188648d0844008be46942850a490a242c2e45c43246847201181206f48b52294885230c0d102440b23607331c50bf03ce9f338cb6c2ed22b2a9a891a72064f2c859449028838c18408004f9b30460481bd22d48a522148c3034409102c8d81ccc7142fc0f3a7cce32db0bb48acaa6a2461c81b3cb21651240a20e3061020013e460481bd22d48a522148c3034409102c8e64c9827431c8a43e46490a243d0e21b2324684ec703cfc27b9120dcccb0bb48acaa89a40ce75001a64b20610e31240a2165026e0a013a18e4521f232485121e8710d919234176385e81f3dc89b99961769159551349002738134c9641c61442480c22ca04ec04076389e81f3dc85b9996176915955134900e738234c9641c61442480402ca04ec34076389e81f3dc85b9996176915955134900a738334c9641c61442480402ca04ec2407638a179f3dc81b99961769159551349016738434c9641c62480c20402ca04cc5407638a179f3dc81b99961769159551349012738534c9641c62480c20402ca04cc4402cb206f48b5229488522440c4b64732ecc0a21a96d10a44211094b98630d21a2c7142fc0f1ee3acb68b0bb4b2a9a891672051a64b21240a20e3061020024e5a247142fc0f1ee3acb68b0bb4b2a9a891472059a64b21240a20e3061020024e5220a21a94651b442b10a44211094a330c61a433d8e285f81e70f7596d161759a5535122e53902a434c2481441c60c2040028cc4090368852210886a594b98690d14b3c1443528ca3688562148842212946618c34867b1c50bf03ce1eeb2da2c2eb34aa6a245487205ca69849028838c184080051aa5161728da2158852210884a5198690cf4c2088368852210886a594b98690d14a3c,0x8a181f79d71b6916585d65544d240f8ce34c2ca2481c61440c2040050c92e95b522948852312c95b2345,0x8b0cd22888a431585691184451118708cd88b0ed23348a22290c611144461c233610d08b0ed23348a22290c6111445858c38466c39a1161da466914445218c22288b0b18708cd86346d223088a22888a435a146855a44858c38466c19a36911844511444521ad0a342ad2242c61c233608d142ad122d2d25cab456c2ab522b488d23148c2b45,0x16614186691486430ad22b088a22888cc38467441876919a4485a435844511444661c233a10e0b30ed22b088a2290d6855a4511121730e119d067059876915844511486b42ad2288890b98708ce8238,0x9e69239627e046179d71a6586d759551348f39034c26828b2030871851010014f50aab0ab4b4972ac55a2b7a45a918a4615b2345,0x50a2308b4348728d11c4a2c28aa2228e119f4f3472450cb01efbceb6d32c38bacaa89a48a019c69941611449028838c0800a78678a14461168690e51a238945851544451c233d9e68a39217e095e75b71a6585d65544d23c245038d0cb30a1441c6248040054c23c9e68a39617e091e75b71a6585d65544d23c545038d10b30a0c21c6248040054c53c9e68a39617e091e75b71a6585d65544d23c445038d14b30a0c21c6248040054c43c9e68e59217e089e75b71a6585d65544d23c945038d20b30a1440c21c6040052c93c9e68e59217e089e75b71a6585d65544d23c845038d24b30a1440c21c6040052c83c,0x8b0ed23348ad22888a436484611144461d238466c45876919a45691444521b2423088a2230e119b0468da456911844511444521d230a1592121630e119b0e68da456911844511444521d230a1592121630e119b0c68a155855a24525cab45642ab522b48c522148c2b45,0x166141876919a45691486c90ac22288a22330e91c233a2cc3b48ad22b088a2290e91b24288890b98708ce8238,0xa145851184521ca3446c90c4a2428aa2228e119f4f3491c52c301efbceb6d32c38bacaa89a48a019c69941650449038c2880800af8678a145851184521ca3446c90c4a2428aa2228e119ecf3491c52c301efbceb6d32c38bacaa89a48a011c69941650649038c2880800afa851614461148728c51a236485511a1708cf423c9e69639217e089e75b71a6585d65544d23c945038d20b30a1441c60c2040056c93c9e69639217e089e75b71a6585d65544d23c845038d24b30a1441c60c2040056c83c,0x14a8c2a2428b222b0d21aa36144a1114708d119b29518544851644561a4354628ca1184688cd863452a30a890a2c88ac3486a8c519422c2e11a233624d14a8c2a2428b222b0d21aa3146508b0b84688cd883452a30a890a2c88ac3486a8d6851a15851284611a233614d14a8c2a2428b222b0d21aa35a146856144a1184688cd8434,0x295185458512145911486a8d921a144a1114708d119b29516144851644485a4354628d921284611a233620d14a8c2a2c2890a2c88a43546d42b243428942308d119b0a68a5461516144851644521aa36a15921a144a1184688cd8434,0xcb090c2b2e25a24ac30944230e21a434a9e69648a18dc81d7de4526da6585d65544c7a0e34f31018b2892051030810016b1d2279a592286372075f79149b6996175955131a838d3cc4072ca2481440c204005ac6489e69648e189c81d7de4526da6585d65544c9a0e34f31020b2871851030810016b252279a592386272075f79149b69961759551322838d3cc4092ca1c61440c204005ac8489e69648e285c81d7de4526da6585d65544cba0e34f310289207185103081001672d2279a59238a172075f79149b6996175955132a838d3cc40b2481c61440c2040059ca4850c352e25a434495861548461c43459e69618a48df75c81e45b6996175955131d238c40f3461442482ca0c2040058c7449e69618a48df75c81e45b69961759551319238c40f3471442482ca0c2040058c6449e69618e489f75c81e45b69961759551325238c40f3481441c62ca0c2040058c9449e69618e489f75c81e45b69961759551321238c40f3491441c62ca0c2040058c8449e68e286495f75c81e45b6996175955130d238c40f3421442ca2481c6040055c3449e68e286495f75c81e45b69961759551309238c40f3431442ca2481c6040055c244,0x4c8a4315861614585991244511184684e6449914870b0a2c2488a22308d0884073224c8a438585161244511161708d08b4073224c8a438585161244511161708d08a407322488a4356145854585991444685c23420d01cc8922290d58516151616645111a1708d08240,0x399166449914870b0a2c2c909222888b2384684e645991244521b234585921444685c23420901cc8b3224c8a430a1616145859212445111846843a039916644991486142c2c28b0b242488a22308d08640,0x10c2b2d1256184a2189630e21a434ea279a28658e091d7de4dc6da6585d65541d141218f38920510d30b283081001771d3289e68a196382475f79371b6996175955064504873ce24814434c2ca0c204005dc64ca279a28659208dd7de4dc6da6585d655425141220f38718510d30b28308100177253289e68a196482375f79371b6996175955084504893ce1c614434c2ca0c204005dc84ca279a29648e085d7de4dc6da6585d655435141230f38920718510b28308100173353289e68a592382175f79371b69961759550c45048d3ce2481c61442ca0c204005ccc4c,0x9a59118608a37de75c69865759b5544d240f38d30510718b2892289c30810017b4422908b23046ed0b342ad08b43408b02250e11a2cd2c91430468bcfbae34c32bb6b2aa2691a81e61d38a21651240e306102002de6a2221148459182376859a156845a1a04581128708d1669648a182345e7dd71a6195db59551348c40f34e9c510b2892071830810016f4422908d02208dda166855a1168581121650d14c44,0x9648e28607de75c6d16586975955134a640f38d30b2892071851030810017f1422b0da1158446119d6bae51a2345,0x261124491b4c3148a52352ca5ac38465ca145a1161690e11ad2a530a22330ca8a2c,0x2a23d2d21c2345864619846a58c332a279269628e181f79d31b6996145d655c4d14903ce3452ca2091030871810018714c289e49a58a38607de74c6da65851759571345240f38d10b2882450c21c6040061c430,0x423046d30b442b108c43110cb22ac8cc34866c964591c2368856211886221564661a43366b233288c34585591494465c4b42a279a58e485e74d82241a6d97d85d67154d449128c1cf38b1892051030810018b1d0289e696392179d36089069b65f61759c55351244a3063ce2c72481440c2040062c640a279a592385e74d82241a6d97d85d67154d449128c24f38b2071851030810018b250289e69648e179d36089069b65f61759c55351244a3083ce2c91c61440c2040062c84030d0a34,0x52a332c658a375859615584561614625cc346a279a59238a07de85d45b6996177165544d22d030f38d2892071851030810018f2d1289e69648e281f7a17516da6585dc59551348a40c3ce34b2481c61440c2040063ca44,0x4923d2f65c74af28aca2328acba4648d51a3369151630d59516555615a465114446119f1e893cd2c5247042fbc93a8b6e34c32baab2899685079c51a60e30a212406102003265a24f34b1491c10bef24ea2db8d30caeaaca2652141e71669838c2884901840800c994883a46a5a4be57492bb22ac88b2312d95d2349,0x1651a144851186530b0a3488a22330e518a38468ca14485121630c5194c3488a22330e51c23462110b28d0a24288c35a14a616146911444661ca38468c2a21651a144851186b4294c2c28d222888cc394708d18444,0x13cd2c71490c0fa4f3adb8d30caeaaca268a07d071a61650a21240e306102003368e56a5a4be57492bd23148852312c95b2349,0x472330d21f239986921448621b23246853cd2c324503f1a0eb8dbcd30caeaaca263a48d031e71a61240a216506102003363a0239198690f91ccc3490a24310d91923419e696286481f8dd71e6da6585d65544d01924473ce34c1442ca2480c2040067c6409e696386481f89d71e6da6585d65544d02524483ce34c1442ca1c60c2040067c9409e696386481f89d71e6da6585d65544d02124493ce34c1442ca1c60c2040067c8409e69238a181f95d71e6da6585d65544d00d24423ce34c2ca2481c6144040065c3409e69238a181f95d71e6da6585d65544d00924433ce34c2ca2481c6144040065c240,0x134b24714303cfb893ad30caedacaa89a13a269879c59449038c2881840800d196582376859a156845a160462594349]
private theorem g7_ok3 : verifyRange 41 376 g7_gt 80 g7_s3 = true := by decide +kernel
private def g7_s4 : List Nat := [0x1428b4348728d11c343128b0a2a888a38468ca145a1a4394628d11c343128aa2308d1864450a2d0d21ca314688e1a1894551161708d1894450a2d0d21ca314688e1a1894551161708d1884450a2d0d21ca3446b428d0b0d0c4a2c28aa2308d1854450a2d0d21ca3446b428d0b0d0c4a2c28aa2308d18444,0x2851614521ca34470d0b24312890a2a888a38468ca14585148728c51a238685921544685c23460911428b0a290e51a230a161a1648625121455118468c4a22851614521ca3446142c342c90c4a2428aa2308d18844,0x50c352d21a24ac30aa4312c61c434ea279a28e586091d7de4dc6da6585d65541d141218f38d30510920b283081001af1d3289e68a396182475f79371b6996175955064504873ce34c1442482ca0c204006bc64ca279a29258608dd7de4dc6da6585d655425141220f38d30510718b283081001af253289e68a496182375f79371b6996175955084504893ce34c1441c62ca0c204006bc84ca278a592386099d7de4dc6da6585d65540d141208f38d30920718510b281001ab0d3289e29648e182675f79371b6996175955024504833ce34c2481c61442ca04006ac24c,0x450441bba2ce8aba22e8c283420b08268d41cf4d2c9047142fbb3bce34db2c26bacaa87a47508a069849038c2885941840800d99f38450441bba2ce8aba22e8c283420b08268d41cecd2c9047142fbb3bce34db2c26bacaa87247d08a069849038c2885941840800d99141106ee8b3a2ae88ba30a0d082c209a39d3a711c8f43487c8d3a1a485121886c8c91a52391e8690f91a743490a24310c91a508908e47a1a43e469d0d242890b0b88648d287484723d0d21f234e86921448585c43246943242391e8690f91ab0a2c2d242890d0b886c8d283484723d0d21f235614585a485121a1710d91a5049059620ddd167455d1174584189668e75f9c14233ada1158446115d728c51a234d9a59208e285d79f7136996d85d655435230f39140920718510b283081001a7353269648238a175e7dc4da65b61759550c48d3ce4502481c61442ca0c2040069cc4c,0x124714303ef3ae20d36cb0bacaa89a48cd29e71a61651240e30a2061020036e2886751d46d10ac423108442ba8cc318690d0648e27de86071d41a6d961759551335246530f38718510b289203081001833500510cea3a8da215884621088575198630d21a0c91c4fbd0c0e3a834932c36bacaa89992a331a79c38c2885944901840800bfa751617a8da215884621088575198690d04c208836885621188675aeb98690d24c40,0x2a51946b30a8c2d10ac429108442528cc318690d19528b0b18728da2158852210884a5198690d18a4454a328e585598546168856214884221294661a43463511528ca396156615185a2158852210884a5198690d18c44,0x9e69648e286075f7936dc65a6165d55114a83ce40d30b289207185103081001bf2a4a92f95ca4a9cabd22948852312c95b234d,0xa90a43e47290a2429c8c4364648d2a79239628607e679d49b7196985975544c1a114003ce34c2ca2480c21c614406fc1482a4290f91ca42890a72310d91923499e48e58a181f79d99c6da6585d65544804c14503ce34c2ca2480c21c6144070c0489e48e68a181f79d95c6da6585d65544834c24503ce34c2ca2480401c6144070c3489e48e68a181f79d95c6da6585d65544824c34503ce34c2ca2480401c6144070c2489e69638a181f79d91c6da6585d65154854c44503ce34c2ca2481c60c2040070c5489e69638a181f79d91c6da6585d65154844c54503ce34c2ca2481c60c2040070c4489e69648a181f79d8dc6da6585d65154874c64503ce34c2ca2481440c2040070c7489e69648a181f79d8dc6da6585d65154864c74503ce34c2ca2481440c2040070c648,0x258a192381f45e71d6d96176965544d240e3cd32798b289203081007185101c728a2508ac3146d08ac22308a422108ca34468b14b0c0fc91bceb8da2cb0d2eb2a9a894c81e71a60610201651240e30a202ff12214512845618a368456111845211084651a23458658a07e48de75c6da6585d65535124503ce34c0c20402ca2481441c6060e1449258e07e285e75c6da6585d65544d24503ce34c1c61442ca2480c2040060e4448e59207e285e75c6da6585d65544d24503ce34c1c61442ca2480400c2060e344,0x487c8e52154851214e4621b23246a4487c8e52154851214e462192352114090f91ca42a90a2429c8b0b88648d48750243e47290aa42890a722c2e2192352194090f91ad0a342ca42a90a2429c8c43646a40a8121f235a1468594855214485391886c8d48050243e46b428d0b290aa42890a722c2e21b23520d4090f91ad0a342ca42a90a2429c8b0b886c8d48250,0x228607de71d92369b61959741455349134c3ce9a5a272482ca1c61440c2040073ca409c82f20ac82320a482120d03206a0e4627de86071d8db91a61959741455348f44e9cd32694920b283081007185101c73e40a409c82f20ac82320a482120d03206a0e4627de86071d8db91a61959741455348e44f9cd32694920b283081007185101c72902c2de4159046414904241a06a0e44e907e27a181c75a6e36106565d45524e446694d30f38920b283081007185101b77e41e89f86071d69b8d84195975154939119a534c3ce2482ca0c20401441c606dde9086281f79c75a6e36106565d45534a446694d30f38920b287185103081001b7864208a17de71d69b8d84195975154d29119a534c3ce2482ca1c61440400c206de0902902720bc82b208c82920848340c81a838d8a181f79c75b6a36106565d455348f91194e34c2482ca1c61440c2040072cf8c2902720bc82b208c82920848340c81a838d8a181f79c75b6a36106565d455348e91194f34c2482ca1c61440c2040072ca40b0b79056411905241090681a838d3a31f89e86071d69b4186565d45524e346434c3ce2482ca0c20401c614406edf8c7a27e181c75a6d06195975154938d190d30f38920b283081005107181bb7a3218a07de71d69b4186565d45534a346434c3ce2482ca1c61440c204006ee18c82285f79c75a6d06195975154d28d190d30f38920b287185101003081bb823090f91aa4310d91923418a181e71d69b7d06195975154d21518c434c3ce2482ca1c60c2040050c540243e46a90c4364648d06286079c75a6df6195975154d240444534c3ce2482ca1c60c2040051c4408a181f71d69b7986565d45534901d118d30f38920b285103081001471d0228607dc75a6de6195975154d240644734c3ce2482ca1440c2040051c64089f7a071d69b8586565d45524d005100d30f38920b28308718510147050227de81c75a6e161959751549340044134c3ce2482ca0c21c6144051c04089f7a171d69b8186565d45524d00d108d30f38920b281007185101470d0227de85c75a6e061959751549340244334c3ce2482ca0401c6144051c240,0x75c6da65760d79458f5524d140c3a28607c920b287185103081001d33037a456911a452910a45981260591bc9e915a446914a442916604981646f2946d30acc2330a4c2130b4a2528ac33534c2b308cc293084c2d2894a2b0cd4b308cc293084c2d2ca5ac33d,0x71b6996165d43954934503cc74d2482ca1c61440c2040075cb488d229488522d2ca5b2339,0x9a59238a18117de75c69961b5d65544d240f38d3289cb289207185103081001b32422c8e11823798566119842618845811204561a2cd2c91c50c0f22ebee34cb0daeb2aa266a48187ce71651240e30a206102002de6a2121164708c11bcc2b308cc2130c422c089022b0d1669648e286079175f71a6586d759551331240d3e738b2892071851030810016f2422408823798566119842618845811216b0d14c44,0x134b24714303ef38ea4d32c36bacaa89ce82279c69859449038c2881840800d1aa582379856611984261604625ac349,0x303206f48ad2234885230c0a302c409102c8e7a48e27a181d7d19dc6d961a4975955133d03a89a524834c1c61442ca0c204005ecf9c303206f48ad2234885230c0a302c409102c8e7648e27a181d7d19dc6d961a4975955133903e89a524834c1c61442ca0c204005ec40de915a446910a461814605881220591ce9d384dc63614c7b0c93144c771c63986b0c089b8c6c298f619262898ee38c730c0840026e31b0a63d86498a262c2f71c639860438013718d8531ec324c5131617b8e31cc30218011b090b4c7b0d6851a1493144c771c6358604480236121698f61ad0a3429262898ee38c6b0c0880054b206f48ad223488522c40c4b6473af4e0a5ac42310c442110b4b98630d21a4c91c4ec303e8b8f36932c34b2eaa899681479d34a49038c2886981840800f1969124713b0c0fa2e3cda4cb0d2cbaaa2652059e74d29240e30a21a606102003c65240a51946d10ac42310c442110b4a330c61a434592389d8607dc7916d26586965d55132e642528f38920718510d303081001df1035884621088688169652e61a43492d10528ca3688562118862210885a5198630d21a2c91c4ec303ee3c8b6932c34b2eaa89952a131679c49038c2886981840800ef8a51946d10ac423108442d28d0b98690d1420d6211884221a105a594b98690d24a44,0x238a181f79c75b6926585975544d19103ce2ca34c2481c61440c2040079c4ad6911a4429189692d95b2349,0x4288a22d0d21aa38546851284451c2344684214451168690d518a38544a1184688d0864010a2288b43486a8c51c2a2508b0b84688d0894010a2288b43486a8c51c2a2508b0b84688d0884010a2288b43486a8da852a16151a144a1184688d08b4010a2288b43486a8da852a16151a144a1184688d08a40,0x28516144511486a8d9218544851284451c2344684a145851144521aa3146c90942342e11a23421101428b0a2288a43546142b2430a890a2508c23446845a028516144511486a8c28564861512144a1184688d08a40,0x30c352e25a24b430944230e21a434aa279a59228637dd81e49c69b6195d655425340f44e20d30b287185103081001f3252289e69648a18df76079271a6d86575955084d03d138934c2ca1c61440c204007cc848a279a59238627dd81e49c69b6195d65542d340f44e28d309207185103081001f32d2289e69648e189f76079271a6d865759550a4d03d138b34c2481c61440c204007cca489e89a48e28657dd81e49c69b6195d651515340f44e10d30b289207181003081ef15227a269238a195f76079271a6d86575945444d03d138534c2ca2481c60400c207bc448,0x2422c8e1182376859a126841a188468112044a1a54d3cb1c9143024f3eeb6cb4c38baca2a99e89d42069859449028838c0801840fb9e90484591c23046ed0b3424d08343108d022408943499a796392286049e7dd6d96987175945533913e840d30b289205107181003081f7242240882376859a126841a1884681121650d24e48,0x259a48a381f85e75c49a65b6175945539d140f38920d30b285107181003081fb2c36844a1198446119d6bae51a2349]
private theorem g7_ok4 : verifyRange 41 376 g7_gt 106 g7_s4 = true := by decide +kernel
private def g7_s5 : List Nat := [0x26c2b8d31ec385c653144c631cc3586044d8571a63d870b8ca62898c635860440013615c698f61c2e3298a262c2e31ac3022c009b0ae34c7b0e17194c513161718d618114004d8571a63d86cc2930b298a26342e31cc30214009b0ae34c7b0d985261653144c685c63986042002a582376859a126841a1a046259434d,0x283106ee8b3a24e88ba30a0a283420b08268e8820ddd167449d1174614145068416104d1d12140a9620ddd167449d1174684189668e8a0a02eb6844a1198446119d728c51a23519a796392285f75e8146da71865755634c4504d23ce2ca2481441c60400c2080cd509a796392285f75e8146da71865755630d4504d23ce2ca2481441c60400c2080cc50,0x4b2470c503ef3ae24db4cb0bacaa89cf32281e71a61651240a20e3061020040e5d4751b442510cc4231084433a8cc318690d2659238a17607dc7926da65761655435398c4502ca2483ce1c61440c204007fcd482ea3a8da21288662118842219d46618c34869324b1c3140fbae3c926d32daec2ca2a64d39a8a079c59449028838c0801840fd9751d46d10944231084433a8d0b98690d2420da212884621a10675aeb98690d34c48,0x54c531ec394c51314d8631cc35860454c531ec394c51314d8631ac3022000a98a63d87298a2629b0b0b8c6b0c08b002a6298f61ca62898a6c2c2e31ac3022800a98a63d86d42950b298a2629b0c639860428015314c7b0da852a1653144c53618c730c084002a6298f61b50a542ca62898a6c2c2e31cc3021c00a98a63d86d42950b298a2629b0b0b8c730c08600,0x9a592182389f49e75c6996d85d65544d140f3a89cd30718510b2892030810020f50a2b0c51b422508ac22308c422108ca3446933472c914303ef3ae24d32db0baab289ce8a079c69859449038c1842880800fdc690a145618a36844a115844611884421194688d2629a58e47e181e75c6da6585d55164d24503ce2ca24834c0c21440401c607fe24886696091f8e279d71b69961759455349140f38718510d30308b281009201ff852209a58647e389e75c6da6585d65154d24503ce1c614434c0c22480402ca07fe048,0x1440b482520ac82320c482120d03206a0e5a38a181f79d72469b9596125d65544cfa0e4509e634c2ca2481c61440c2040083cf945102d209482b208c83120848340c81a83958e28607de75c91a6e56584975955133a83d142798d30b2892071851030810020f5102d209482b208c82120d0ba06a0e54e947a38a17607db71a9126585975135659e645034c3ce1c61442ca0c2040248081de947638a17a07db71a9126585975135659e645034c3ce1c61442480c20402ca081dd948238a17de75b71a9126585975535259e645034c3ce2ca2481c60c2040144081e0947e38a181e75b71a9126585975535259e645034c3ce2ca2481440c20401c6081df945102d209482b208c83120848340c81a83918e285e7607dc69b9126585d65544cf96639140d30718510b289203081002133e41440b482520ac82320c482120d03206a0e4638a179d81f71a6e44996175955133a598f45034c1c61442ca2480c2040084d440b482520ac82320848342e81a83913a41e8e276181f6dc69265859751356495140d30f38718510308b2810092020b7a41d8e27a181f6dc69265859751356495140d30f38718510308920100b2820b764208e27e179d6dc69265859755352495140d30f38b2892030871810051020b8241f8e282179d6dc69265859755352495140d30f38b2892030851010071820b7e4048ca2188690e91b23498e28607dd6dc69e4996165d551326421140d30f38b287185103081001e7252048ca2188690e91b23498e28607dd71b69e6585d65544d22094503ce34c2ca1c61440c204007ac8488e28607de71b69d6585d65544d22ca4503ce34c2481c61440c204007acb488e28607de71b69d6585d65544d228b4503ce34c2481c61440c204007aca488e285e75f71b6a06585d65154d21444503ce34c1c62ca2480c204007ac5488e285e75f71b6a06585d65154d21054503ce34c1c62ca2480c204007ac4488e285e76071b69f6585d65154d21c64503ce34c1442ca2480c204007ac7488e285e76071b69f6585d65154d21874503ce34c1442ca2480c204007ac648,0x10c0fbceb8db48b2c2cbaaa2692079d1c469859449038c28818408010b951bb42cd09342ad08b434a8b2a250d14ed0b3424d0ab422d0d2a2ca894345,0xfbceb8db4cb07aeaaca2692281d0c069859449038c28818408010da91b4c2530acc233084c3348ad22b0cf4d3094c2b308cc2130cd22b48ac33d,0x79d71b6996175564144d245f38f34c2ca2481c61440c2040087cd3094c2b308cc33ad75ac341,0x81f79d71b6996174565544d28503ce34c2ca2481c61440c2040086cd2894a2b288ca33ad75aa345,0x268e29648607de75371a65b61759551246740f38d30b289203081007185101c702b599466549942656054815424565d234d,0x11c50c0fbceb8dc88b4c3292eb2aa2684d2d139e71a61651240e30a2061020039e206f48ad22348a522148b102440b23607231c0fc50bceb68b9234c3292eb2aa266a139934a79c59449018408038c2880e39b20206f48ad22348a522148b102440b23607231c50c0fbceb68b8d24c32bacaa89c86206cd29e71651240e30a206102004566484714303ef3ae22db4930caeb2aa2721e81d34a69859449038c2881840801159f211c50c0fbceb88b6d24c32bacaa89c87207cd29a61651240e30a20610200456748251b442b108c429108442d2894a330d61a43453442b108c429108442d2894a330d61a43452c42310a442110b4b29730d61a4349,0x8a181f79d71b6994985d65544d18d03ce34c2ca2481c61440c204008bcb488d229488522cac95b2349,0x9e69648e28607de51d6da65c6175954d2a1140f38d30b2892071851030810020f02b66949a556945a5a0558154244a5d2351,0x8dda166849a156845a1a04581128688d4a79a59238a181e7547db6997185d654f3a84d245034c2ca2481c61440c2040083cf5002376859a126855a116868116044a1a23519e69648e286079d7dc6da6585d655438f4d245034c2ca2481c61440c204008dce509e69648e28607dd79c6da6585d65544504d23ce34c2ca2481c61440c204008dd1509e69648e28607dd79c6da6585d65544114d23ce34c2ca2481c61440c204008dd050,0x12c91c50c0fbceb8934cb6c2eb2aa273cc8a079c69859449038c28818408011daa1cd42b50b422508ac22308842328d51a23494d42b50b422508ac22308842328d51a2349,0x248e28607de75c6da4d961759552549140f38d30b2892071851030810023f3442510ac42310ceb5d730d61a434d,0x269648e28607de75c51a6d96175959d349140f38d30b2892071851030810023b3422508ac22308ceb5d728d51a2351,0x1661448621b235885391854661a43e4648cb8b30a24310d91ac429c8c2a330d21f232e00b0b30a24310d91ac429c8c2a2c2e61a43e465c1961661448621b235885391854585cc3487c8cb822c2cc2890c43646942850ab10a7230a8cc348648cb852c2cc2890c43646942850ab10a7230a8cc348648cb842c,0x4c3d2de6149856114444a5ac364708ce9308c2224ad85843846f4aad2a94a904222c78738,0x1208f4ba96d2d91c23418561198608cfa89e59268a182379f75c3da6196d759551245340338c3482ca2421c6144040093c33ca279649a28608de7dd70f69865b5d65544914d008e30d20b2890c71851010024f08f122c61c43a46f4aac42cae61f232a4c23088cab88610e11bc8ad22a48b410a8b2624a0a3c,0x664425ac38468309322b08b2342a269648e78607de89d7106996d85d65544d24413ca38d30b00920718510308253050289a59239e181f7a275c41a65b61759551349100f28e34c2c12481c61440c2094c040a279648e68607de89d7106996d85d65544d24433ca38d30b089207185101002530d0289e59239a181f7a275c41a65b61759551349108f28e34c2c32481c6144040094c240a279a39648607de89d41c6996d85d65544d24473ca38d30b1851092030810024b1d0289e68e592181f7a275071a65b61759551349118f28e34c2c71442480c2040092c640,0x499425b2379856614984261264525ac34aa248e69e586279f76049c6976d96165154cb44d40e3ca305101003089207182572d2289239a796189e7dd81271a5db65859455329135038f2cc1440400c22481c6095ca48,0x8c8f4b79852610986911296b0d91a234aa269e396489f85e81d71269961b5d559435344e40c3cb2871851092010030825b352289a78e59227e17a075c49a6586d755650c4d139034f2ca1c61442480400c2096cc48,0x25c8379856614984261290525ac352a259279a38607e275e51c6da6585d654b4d148a40f38d3092030810071851025f2d4289649e68e181f89d79471b6996175952934522d03ce34c2480c20401c6144097ca50a259279a38a07e175e51c6da6585d654d4d148c40f38b2892030810071851025f354289649e68e281f85d79471b6996175953134523503ce2ca2480c20401c6144097cc50,0x11d2a74af489d229488523d2ca5b2352a279a49638a17dd81e51c6da6576163d548e4d140d30b289205107183081002633d4289e69258e285f76079471b6995d858e5523d345034c2ca2481441c60c2040098ce50a279a49638a181d7de51c6da6576164554904cf38d30b28920510718308100263454289e69258e286075f79471b6995d85905524533ce34c2ca2481441c60c2040098d050a279a496381f85d89e51c69b6576162d548a4cd31140f389205107183081002632d4289e69258e07e176279471a6d95d858a5522d334c4503ce2481441c60c2040098ca50a279a496381f89d85e51c69b65761635548c4cb29140f38920510718308100263354289e69258e07e276179471a6d95d858c5523532ca4503ce2481441c60c2040098cc50]
private theorem g7_ok5 : verifyRange 41 376 g7_gt 128 g7_s5 = true := by decide +kernel
private def g7_s6 : List Nat := [0x47421d0f43a86d0c29d0e3a1a86d0c2a7087438e8605d43686153043a1c74302ea1b430a9421d0e08542143a1a86d0c28f0874382150850e86a1b430a3821d0e08542143a1a1750da1852210e87042a10a1d0d0ba86d0c2900889f7a171b69992381d6125d65535090880e69689d140f38d30b28100718510267242227de85c6da6648e07584975954d42022439a5a274503ce34c2ca0401c6144099c80889f7a175b69992381c6125d655350b08a0e69689d140f38d309201007185102672c2227de85d6da6648e07184975954d42822c39a5a274503ce34c2480401c6144099ca0889d72179b69992381f6125d65135450840e69689d140f38d30718100b289202671422275c85e6da6648e07d84975944d51021439a5a274503ce34c1c60402ca248099c40889d7217db69992381e6125d65135470860e69689d140f38d30510100b289202671c22275c85f6da6648e07984975944d51821c39a5a274503ce34c1440402ca248099c608350a542ad0a342d10ac42c10a842c7421d0d43686146841a852a156851a16885621608542163a10e86a1b430a3020d209482b208c82920848340d81a839176272181f79b6998e46125d65135679a54503ce34c1c61440c20402ca24808edd903482520ac82320a482120d03606a0e45c89d8607de6da6634985d65135649a54503ce34c1c61440c20402482ca091dc907e27a181d71b6998d26175954d492695140f38d30b289203081007185102477e41e89f86075c6da6634985d65535249a54503ce34c2ca2480c20401441c6091de9086281f79d71b6998d261759551392695140f38d30b28920718510308100247864208a17de75c6da6634985d65544e49a54503ce34c2ca2481c61440400c2091e0903482520ac82320a482120d03606a0e35d89c8607de6da6528d85d651356591140f38d30718510308100b2892023f7630d209482b208c82920848340d81a838d72276181f79b6994985d651356391140f38d30718510308100920b282437231f89e86075c6da6526175954d48e44503ce34c2ca2480c20401c6144090df8c7a27e181d71b6994985d655352391140f38d30b289203081005107182437a3218a07de75c6da6526175955138e44503ce34c2ca2481c61440c2040090e18c82285f79d71b6994985d65544e391140f38d30b28920718510100308243823148d91923498a181f79c6da65d4985d65544c98c84503ce34c2ca1c61440c204008bc94852364648d2628607de71b6997585d65544d22094503ce34c2ca1c61440c204008cc8488a181f79d6da65c61759551348b29140f38d309207185103081002332d2228607de75b6997185d65544d228b4503ce34c2481c61440c204008cca48,0x20728930b19e74534110308e81f8a140f69971b59561749151309ac020730b24679d2853410c408e61781f8a140f59569971b49151308cd8380081cc2c919e74a14d0431023976207e28503d655a65c6d24544c2335ce0020730b28679d2453410c408e59581f8a140f61769971b49151308cd6380081cc2ca19e74914d0431023955a07e28503d85da65c6d24544c23354e0028930b1c679d2053410840ce51381f8a140f49169971b59561708cd43800a24c2c719e74814d0421033935207e28503d245a65c6d65585c2334ce0028930b20679d1c53410840ce49181f8a140f51369971b59561708cd23800a24c2c819e74714d0421033914a07e28503d44da65c6d65585c23344e1600b803400b003200a80300de4c00b20728919d15e3410c21213a07d03d65585d24544da65c6c21b31e1600b803400b003200a80300de4b00c20728919d14d04308478e81f40f59561749151371b699089cb782802481cc2c67453411020de3a07d03da65c6d24544d65585c22729e0900a20730b19d14d04408378e81f40f69971b491513617595089c9782001ca24c2c674534110309e3a07d03da65c6d65585d24544c22721e0700828930b19d14d0440c278e81f40f69971b595617513491089c7785802e00d002c00c802a00c03753002c81ca24614d7410c211f78e40f59561749151369971b087cc745802e00d002c00c802a00c03752c03081ca24634504308474e7903d65585d24544dc6da642232dd0a00920730b18d1411020dd39e40f69971b491513595617088ca742402881cc2c634504408374e7903da65c6d24544d85d65422325d0800728930b18d14110309d39e40f69971b595617491513088c8741c020a24c2c63450440c274e7903da65c6d65585d44d2442231dd180e01a03350081ca24b18c3450440c270e75b40f699595617491513075dc3460380680cd4020728918b14c1010c26cd70e69940f595617491513076db340081ca2463052c404309a35939c6d03d65585d24544c1db68d0020728918c14b1010c264d68e71b40f595617491513076d9340081cc2c62452830440983573965503da65c6d24544c1db60d0020730b18914a0c11025cd60e59540f69971b491513076d7340081cc2c62852430440963553985d03da65c6d24544c1db58d0020730b18a1490c110254d58e61740f69971b491513076d53400a24c2c61c52020440d43533924503da65c6d65585c1db50d0028930b1871480811034cd50e49140f69971b595617076d33400a24c2c62051c20440d23513944d03da65c6d65585c1db48d0028930b18814708110344d48e51340f69971b595617076d134]
private theorem g7_ok6 : verifyRange 41 376 g7_gt 154 g7_s6 = true := by decide +kernel

private theorem g7_all {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 376) (hN : Fintype.card V ≤ 41) :
    ∀ eid < 156, ∀ gb, g7_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False := by
  have h0 : ∀ eid < 0, ∀ gb, g7_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False :=
    fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := verifyRange_sound ctx hN 0 g7_s0 h0 g7_ok0
  have h2 := verifyRange_sound ctx hN 28 g7_s1 h1 g7_ok1
  have h3 := verifyRange_sound ctx hN 53 g7_s2 h2 g7_ok2
  have h4 := verifyRange_sound ctx hN 80 g7_s3 h3 g7_ok3
  have h5 := verifyRange_sound ctx hN 106 g7_s4 h4 g7_ok4
  have h6 := verifyRange_sound ctx hN 128 g7_s5 h5 g7_ok5
  have h7 := verifyRange_sound ctx hN 154 g7_s6 h6 g7_ok6
  exact h7

private theorem g6_hr0 : ∃ gb, g6_gt.get 232 = some gb ∧ decodeGoal gb = d4Tri0Goal := by
  refine ⟨(g6_gt.get 232).getD 0, ?_, ?_⟩ <;> decide

private theorem g7_hr0 : ∃ gb, g7_gt.get 155 = some gb ∧ decodeGoal gb = g7D4Goal := by
  refine ⟨(g7_gt.get 155).getD 0, ?_, ?_⟩ <;> decide

theorem r6h2_g6_bound (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v, 3 ≤ G.degree v) (hhi : ∃ v, 3 < G.degree v)
    (hHind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 8) :
    28 ≤ Fintype.card V := by
  have hctx : Context G 312 := context_of_g6 hmin hHind hcyc
  exact d4_tri0_card_ge_of_root hctx (by decide) (by decide) hhi g6_hr0
    (fun hN => g6_all hctx hN 232 (by omega))

theorem r6h2_g7_bound (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v, 3 ≤ G.degree v) (hhi : ∃ v, 3 < G.degree v)
    (hHind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 5 ∧ c.length ≠ 6 ∧ c.length ≠ 8) :
    42 ≤ Fintype.card V := by
  have hctx : Context G 376 := context_of_g7 hmin hHind hcyc
  exact g7_d4_card_ge_of_root hctx hhi g7_hr0
    (fun hN => g7_all hctx hN 155 (by omega))

end H1Certs

end R6H2Cert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R1_H2_R1.H1 :=
  ⟨R6H2Cert.r6h2_g6_bound, R6H2Cert.r6h2_g7_bound⟩
