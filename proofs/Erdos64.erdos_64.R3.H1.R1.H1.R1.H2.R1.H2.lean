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

section H2Certs

private def gen_gt : RT := open RT in
(n (n (n (n (l 0xf39030d3112cd2cf28e29224a25220b2121cc1c81d218d18918e14f1100d009105100005d3) (l 0xd1cb1cd18b14e30e28e24b24e20d20920a1cb18718a14b10c0cc08d04d001040f) (l 0x113d13913523122d12d229028c29224b24c20d1cd18e14e10f0cf0900500000513) (l 0xe24e20e1ce18e14e1090880870860850840903503102d028f28e28b24b20c1cc18d14d10e0ce08f04f0030411)) (n (l 0x113112d028d29124b24a25120e20c20d1cb1cf18c18f14e14d10e0cf0900500000552) (l 0x1039035031029024f24a25020c20b20b1ca1cd18b18c14d10e0ce08f04f0000511) (l 0x1241230c2ce28b28f24b24a25221120d2121cf1ce1cd18c19014d14e10f0d009105100005d3) e) (n (l 0x124133523132ce2d328f28b29225124c25321220d20d1cc1cf18e18e14f1100d00910510000614) (l 0x134133d135330d3132ce2d329228b28e24c24e20d20f1cf1901501110d10920520000594) (l 0x114113cc2cd28c29124e24a25120d20b20e1cb1cc18d14e10f0cf0900500000512) e) (n (l 0x123523102ce2cc2d228f29225124a24f20c20e1cd1cd18e14f1100d00910510000553) (l 0x124524123cd3122cc2d228e28b28e24d24c20d1ce18f14f1100d00910510000513) (l 0xb14b1100500123d23923502cc2d229128b28d24c24e20c20d1ce18f14f1100d00910510010513) e)) (n (n (l 0x1134e2cc2cf28c29124a25120b2092111cd1cc1d018d18e14e10f0cf0900500000552) (l 0x124123d135230e2cd2cc2d228e29225124a24c20d1ce18f14f1100d00910510000553) (l 0xf38f34b28c24f20a20920f1cc1cb1c918d14614b10a10c0cd08e04e00004d0) (l 0xc10b10a0c90c8087086045044003002001000030d)) (n (l 0x123d33903523122cc2d328e28b29224f24d25120c2101cd1ce18f1501110d109305300005d4) (l 0xe34e30e28b24e20a20e1cb1c91c918818a14b10c0cc08d04d000044f) (l 0x1024d2523d23923122d02d128d28c28b24c20920e1cd1cf18d18e14f1100d00910510008553) e) (n (l 0x1139134c28b29024f24b25120b20a2111cd1cc1ce18c18d14e10f0cf0900500000552) (l 0xe20f34f30f2cf28b28f24e24920a1c81cb18c14c10d0cd08e04e0004450) (l 0x1124d2533d33933113122cd2d329028b29024c24e20d20f1cd1ce18f1501110d10920520008594) e) (n (l 0xa24a20a1ca1871861481051070c8089049000030b) (l 0x1245240f3122cd2ce28d24a24f20c2092121ce1ca1ce18b18d14c14f1100d009105100005d3) (l 0x1349345338d3102cf2d328c28b28d24c24f20d2101ce1ce18f1501110d10920520000594) e)) (n (n (l 0x1035130f2cf28e28b29124b25120e2092111cd1cc1cd18e15010c1050c608f0500000592) (l 0xc04c00700600500400e2ce28e24c24e20d20920a1ca18b14b10c0cc08d04d00183cf) (l 0x114113d231130d2d128d28b29224e24b24e2121c81cd18c18e14f10f0d00900520000593) e) (n (l 0x1239030d3112cd2d228d29224b25220c2092121cf1ca1cf18e18e14f1100d009105100005d3) (l 0x123d23912cc2d228c29224d24a25221020b2101cc1ce18d18f14d14e10f0d009105100005d3) (l 0xf24f1891903903102cd2d028f28a24b20920c1cd18718c14d10e0ce08f04f000c491) e) (n (l 0xc18d28d24d20c20d1cb1c91c818914614b10a10a0cb08c04c000440e) (l 0xc1d239234f3122d12d228c29225024a24c20b20f1cd1d018e18d14e10f0d00910510004593) (l 0xa18a0ca08a04a00d30d2cd24d20a20a1c91c818914a10b0cb08c04c001438e) e) (n (l 0xb19030d2d028e29024b25020f20920b1ca1cd18c18c14d10e0ce08f04f00044d1) (l 0xc2cc28c24c1c81c818718914814910a0ca08b04b000038d) (l 0x114113d139234c2cd28c28b29225124b25220c20d1ce18e14f10f0d00900520000553) e)) (n (n (l 0xf39335130e3122d02d328c29324f24a25320d20b2101cd1ce18f1501110d109205200005d4) (l 0xf1d03903502d028b29024f25020d20c2091ca18718c14b14e10c10d0ce08f04f0004551) (l 0xf38f34f28b28f24c24920a1c81cc18b18b14c10d0cd08e04e0000450) e) (n (l 0xd2cd28d20d1cc1c81cd18a18918914814b10910a0cb08c04c000044e) (l 0x1241238d30d2cc2d228b29224f24a25221120c20f1ce1cd18e14f1100d00910510000593) (l 0xd2081cd30d2cd28d2492091ca18718814a10b0cb08c04c000838e) e) (n (l 0xe30e24b24e20a20e1cd1c81ca18918b14a14b10c0cc08d04d000044f) (l 0xb0cb08b04b00e34e30e28e24e20b20920b1ca1c918a14b10c0cc08d04d001040f) (l 0x114113d130d2d128e28b28b24c20920e1cd1cc18d14e10f0cf09005000004d2) e) (n (l 0x1039034c2cf28c24b24a25020a2101cb1c81cc18d14d10e0ce08f04f00004d1) (l 0x918d30d2cd28d2092091ca18718914814a10b0cb08c04c00043ce) (l 0x103d039034c2cc28b29125024a25120b2111cc1cd18d14e10e0cf08f0510000512) e))) (n (n (n (l 0xe34f2cc2d028c29124c25120a2111cb1c81d118d18918e14d14e10f0cf0900500000592) (l 0x1345340e30d30f2cd2cc2d328d29325224a24f20e20e1cf1901501110d10920520000594) (l 0x1349345340e3132cd2cf28d28c28d24b24e20c20f1ce1cf1901501110d10920520000594) (l 0xc18c2cc28c24c2081c818914910a0ca08b04b000430d)) (n (l 0xf1503102d028c28e24d25020b20920d1cb1cf18a18c14d10e0ce08f04f00044d1) (l 0xf2103903503102d028c29024f24b24a20b1c81cc18d14d10e0ce08f04f00044d1) (l 0xe2133d334e3112d02d328e28b29325224c24f20c2101cd1d118d18e14f1100d109205200045d4) e) (n (l 0x113923523112d128f28b29225024d25221120c20c1cb1cd18e14e10f0cf0900500000593) (l 0x112092134133d139335330e3132d22cd2cc28d24a24e20f1c81cf1901501110d10920520008594) (l 0x103d038c29024d24a25020c20b20b1ca1cd18b18c14d10e0ce08f04f00004d1) e) (n (l 0x123923102cf2cc2d228d29225124a24d20c20e1cd1ce18f14f1100d00910510000553) (l 0xe1ce18e14e10e0ce08f34f30f2cf28f24e24a24a20b1cb18c14c10d0cd08e04e0018410) (l 0x111924123d23512cc2d228e28b28d24c24e20c20d1ce18f14f1100d00910510004513) e)) (n (n (l 0xe3513112d128b29124d24c24d20a20f1cb1d018c18e14e10f0cf0900500000512) (l 0x134133d335130e30d3132ce2d329228b28d24e20f1cf1901501110d10920520000554) (l 0xf38f34c2ca24f20b20920f1cc1ca1ca18918b14c10d0cd08e04e0000490) e) (n (l 0x123523112d02d228d28b29224e24c24f20c20f1ce1cd18e14f1100d00910510000553) (l 0x1039034c2d029024c24a25020f20b20b1ca1cc18d14d10e0ce08f04f00004d1) (l 0x91d33d33933533103122d12cd2cc28d24a24e2101c81d118f18e14f1100d10920520004594) e) (n (l 0x1238f3102cd2ce28d28c29224b25220c2092121d11cd1ce18f14f1100d00910510000593) (l 0xd30d2cd28d24d2092081ca18718914a10b0cb08c04c00003ce) (l 0x1229129220a2134133913533123132cf2cd2cd28e24a24f20c20e1cf1901501110d10920520010554) e) (n (l 0xc24c20c1ca1cc18b18718a14814b1091080c908a04b00003cd) (l 0x113d13912cd2cc29024d24a25120c20a20c1cb1cd18e14e10f0cf0900500000512) (l 0x1028c1cc18c14c1100500123d23923503122d12cc2cc28d24a24d20e1ce18f14f1100d0091051001c4d3) e)) (n (n (l 0x1234f3112d02cf28e28c29224c25220e2092121cd1cb1ce19014d14610f0d009105100005d3) (l 0x60c608600b28b24b20b1c81c71861481090c908a04a000c30c) (l 0x1245240f39331230d2cf28e29324b24a25220d20b20d1cc1d318e18f1501100d10910530000614) e) (n (l 0x133d034e35130e3132ce2d328c29324d24a25321220b20f1cf1901501110d109205200005d4) (l 0x102123d23903122d228d28b29225124c24c20b20e1cd1cf18d18e14f1100d00910510004593) (l 0x134133d130d3132cd2d329228e28e24b24d20c20f1ce1cf1901501110d10920520000594) e) (n (l 0x1038c2cf29024b25020d2092101cc1ca1cb18a18d14c14d10e0ce08f04f0000511) (l 0x1014d0cd0913d13112d02d128d29124e24a24d20b20e1cc1cc18d14e10f0cf090050000c512) (l 0x114113d12cd28c29124e24a24c20b20d1cb1ce18c18d14e10f0cf0900500000512) e) (n (l 0x510904900b28b20b1cb1891871891481471080c908a04a000c34c) (l 0x103d038d2d028d28c24b25020c20920b1cc18a18714d10e0ce08f04f00004d1) (l 0x103d039034b29024c24a24b20a20c1cb1cc18d14d10e0ce08f04f0000491) e)) (n (n (l 0xa1123523102ce2d128f29224d24a25220c20b20e1cc1cf18d18e14f1100d00910510004593) (l 0x134133d13533132cc2d328f28d29325224e24d20b20e1cc1d018e18f1501110d10920520000614) (l 0x134133ce30d3112cd2d328e28b29325224c24f20d20e1cf1901501110d10920520000594) e) (n (l 0x1138d30f2cc2d128c29124b25120d2092111d01ca1cd18e14e10f0cf0900500000552) (l 0x134133913533132cf2cc2d329228d28d24c24f20e20e1cf1901501110d10920520000594) (l 0x610c2cc28c24c2081c918718814910a0ca08b04b000434d) e) (n (l 0x610e2ce28e24c24e20d20a2091ca18718b14c10510b0cc08d04d000444f) (l 0xe1cf34f30f2cf28f24e24a24a20b1c81cb18c14c10d0cd08e04e0004450) (l 0xb25120c2110923d23923512cc2d229028b28d25020920e1cc1cf18c18d14e10f0d00910510010553) e) (n (l 0xd30d2cd20920d1ca1c81ca18918914a10b0cb08c04c00003ce) (l 0x114113d134c28b28e24b24d20c2092111cb1ca1ce18c18d14e10f0cf0900500000552) (l 0x114113d139230d2cd28c28b29225124b25220c20d1ce18e14f10f0d00900520000553) e))) (n (n (n (l 0x133d034e35130e3122d228c29224d24a25220e20b2131cf1cb1d019314614f1100d10910530000654) (l 0x1349344f30d3102ce2cc2d328d29324e24a25020f20d1ce18f1501110d10920520000594) (l 0x91491090c908904900d30d2cd28d2092091c81c918a14a10b0cb08c04c001838e) (l 0x81070c40c60850420440030020010000289)) (n (l 0x1014a14f3923503122cf28e29224b24a25220d20c2111cb1d018c18d14f10e0d00910510008593) (l 0x134133d23933523132cd2d229128e29325224c24c20b20d1ce18f14f1100d009105100005d4) (l 0x123923122d028f28b29225124d24d20b20f1cc1d018c18e14d14e1100cf0910510000593) e) (n (l 0xf35030f2d028f24b25020e20c2101cf1ca1ca18918b14c10d0cd08e04e0000511) (l 0x81913d13513112ce2d129028c28b24c20920d1ce18718d14e10f0cf0900500004512) (l 0x113d138c2d129028b29124d24c24d20b20c1cd18e14e10f0cf09005000004d2) e) (n (l 0xe2ce28e24c24e20d20a2091ca18718b14b10c0cc08d04d000040f) (l 0x81481080c808800e34e30e2ce28e24a2492081ca18b14b10c0cc08d04d00143cf) (l 0xb2121911934133d338d3122d12d328d28b28e24c24f20c2111d01cd18e14f1100d1092052000c594) e)) (n (n (l 0x1038f39130d2cc2d228d28b29324c25320d2092131cf1d319018718f14e1501110d10920520000654) (l 0x124123d335330d3122d12d329228b28e24c24e20d20e1cf18f1501100d10910530000594) (l 0xd1cc1503d038c2cd29024b24a25020d20c20a1ce18718b14c10d0ce08f04f00084d1) e) (n (l 0x614c0cd2cd28d24a24d20b20818718c14914710a0cb08c04c00083ce) (l 0xf34f30f28f24a24f20e20b20b1c91cb18a18c14c10d0cd08e04e0000490) (l 0x134133933533113122cf2cd2cc28d24a24f20e20e1cf1901501110d10920520000554) e) (n (l 0x133d034e30e2cc2d028d29324b2532112092131cc1ca1cf18d19214e15110f1100d10920520000654) (l 0x113d139130d2d028b29124c24a25120d20b20c1cd18e14e10f0cf0900500000512) (l 0x102101c81ce0ce0913d13112d02d128e28d28c24d20920e1cb1cc18d14e10f0cf09005000144d2) e) (n (l 0x1035030e28b29024a25020f2092101cc1cb1cd18b18c14d10e0ce08f04f0000511) (l 0x124123ce3122d12cd28c29224d24a24d20b20e1cc1ce18f14f1100d00910510000553) (l 0x818718c14c10c0cc0903903502d028f28c28b24c20920b1cc18d14d10e0ce08f04f0018451) e)) (n (n (l 0xe3523102cd2d128f29224b25220e2092121cc1ca1cf18c18e14d14f1100d009105100005d3) (l 0xf38f34f2cc28f24f20c20920f1cb1ca1ca18918b14c10d0cd08e04e00004d0) (l 0x134133d33112cd2d228d28c29324e24b24e20c20f1cd1d018e18f1501110d109205200005d4) e) (n (l 0x1138d3102cc2d128c29124b25120d2092111cf1ca1cd18f14e14610e0cf0900500000592) (l 0xe1cf34f30f28f24e24f20b20a2091ca18718c14b14d10b10c0cd08e04e00044d0) (l 0xf24f0cf0903503102ce2d028f28a24b20920c1cc18d14d10e0ce08f04f000c451) e) (n (l 0x1138d2cc2cf28c29124b2512102092111cd1ca1ce18c18d14e10f0cf0900500000552) (l 0xf18f10d0cd0903903102cf2d029024d24a24a20c1c81cd18b18c14d10e0ce08f04f00104d1) (l 0x103d03902cc29024d24a24a20b1c81cc18b18d14c14d10e0ce08f04f00004d1) e) (n (l 0x113ce34c28b28e24d24b25120c2111d01c81d118b18a18f14c14d10e0cf0900500000592) (l 0xe34e30a24e20b20e1ca1c91c918818b14a14b10c0cc08d04d000044f) (l 0x124524123cd30e2d228c28b29224e24d24b20f1c81cd18c18e14f1100d00910510000593) e)) (n (n (l 0x1234e3112ce28c28b29224b25220c2092121cf1cd1d018d19014f14e10f0d009105100005d3) (l 0xe34e30e2ce28e24a24e20b2091c818a14614c10710b0cc08d04d000048f) (l 0x112534133ce3513132ce2cc2d329228d28d24c24e20f1cf1901501110d10920520004554) e) (n (l 0x1238f30d3122cc2d228d29225024a25221120b20e1cd1ce18f14f1100d00910510000593) (l 0xf2103903102d028f29024d24b24a20b1c81cd18c18c14d10e0ce08f04f00044d1) (l 0x101d23d23903523122cc2d229128d28b24e20920d1cc1ce18f14f1100d00910510004553) e) (n (l 0x1138f2cc2d128c29124d25121020920d1ca1cc18b18e14d14e10f0cf0900500000552) (l 0x103d039035028b29024c24a24c20b20b1cc18d14d10e0ce08f04f0000491) (l 0x124523d238c2d028d29224b24a24c20b20e1cd1cf18d19014c14e10f0d00910510000593) e) (n (l 0x1239234f2cc2d128d28c29224b25221020920e1cc1d018f18d14e10f0d00910510000593) (l 0x1349345334e30f2cc2d028d28b29324e24c25020f20d1ce18f1501110d10920520000594) (l 0xc2114113d138c2d128d28b28d24c24b20c1cd18e14e10f0cf0900500004492) e))) (n (n (n (l 0x133d034e35130e3122d228c29224d24a25220e20b2131cf1cb1cf1901501110d10930530000614) (l 0xf38f34b28f24a24f20c20920c1cb1ca18b14c10d0cd08e04e0000450) (l 0x1241238d30f28b29124e24b25220c20a2121cf1cd1cd18c19014b14e10f0d009105100005d3) (l 0xa1091080c70c608504204400300200100002cb)) (n (l 0x918d10910c0ce2ce28c24e20a20e1cb1c91cd18818c14914a10b0cc08d04d001044f) (l 0x114113d134e2d128d28c24b25120c20920c1ca1ce18b18d14e10f0cf0900500000552) (l 0x1345338d3102cf2d328c28b29325224d24d20c20f1ce1d018e18f1501110d109205200005d4) e) (n (l 0x113d134c28b28e24b25020e2092111cb1ca1d118d18c18f14c14d10e0cf0900500000592) (l 0x113913513112cf2d129028c28b24c20920d1cd18e14e10f0cf09005000004d2) (l 0x103d039028b29024d24c24c20a20d1cb1cb18c14d10e0ce08f04f0000491) e) (n (l 0xb18610c28c24c20920c1cb1c718814614910a0ca08b04b000838d) (l 0xe34e30a24b20920e1c91c81ce18b18a18a14b10c0cc08d04d000044f) (l 0xc2922502521501534533933523103132cf2cc2cd28f24a25020e20d1ce18f1501110d10920520014554) e)) (n (n (l 0x1338f3513122d02cf28d28c29324c25320d2092131ce1cb1d018e18f1501110d10920520000614) (l 0x124123d335130e30d3122ce2d329228b28d24e20f1cf1901501110d10930530000554) (l 0xe34e30e24e20b20a20a1c91cb18918a14b10c0cc08d04d000040f) e) (n (l 0x81c81881461481071040c50860470000289) (l 0x113d138d2cd28b29124a25120c2092111d01cb1ce18c18f14c14d10e0cf0900500000592) (l 0x1129121020a2123d239035230d3122d12cb28c24a24d20e1c81ce18f14f1100d00910510010513) e) (n (l 0xf30b28b24a24f20920f1cd1c81cf18e18a18d14c14b10c0cd08e04e00004d0) (l 0xf1cf09035031028f29024b25020e20920e1ca1cc18b18d14b14c10d0ce08f04f0008511) (l 0xe1cb14b10b0cb08f34f30f28f24e24b24b20a20a1cb18c14c10d0cd08e04e0014410) e) (n (l 0xe18f34f30f28c28f24b24f20e20920b1cb18a18714c10d0cd08e04e0004490) (l 0x102123d238d3122d02d228d28c28c24b25120d20e1ce18f14f1100d00910510004513) (l 0xf24c14c10c0cc0903903502d028f28c28b24c20920b1cc18d14d10e0ce08f04f0014451) e)) (n (n (l 0xd10b10e3523102ce2d128f29224b25220d2092121cc1ca1cf18c19014d14e10f0d009105100085d3) (l 0xf38f34f30f28f24a24f20c20f1cd1cb1c818914614b10a10e0cb0cc08d04e0000550) (l 0x134133d33533112ce2cc2d228e28d28c24d20920f1ce1cf1901501110d10920520000594) e) (n (l 0xc28c24c20c1c91cc18b18818714810510b0ca0c908a04b000040d) (l 0x1035031029024e24a25020f20b20b1ca1cc18b18e14d14c10d0ce08f04f0000511) (l 0xd20d18e30e2ce28e24d24920a1c81ca18b14b10c0cc08d04d00083cf) e) (n (l 0x1034e2d028b29024c25020f20920c1ca1cc18b18d14d10e0ce08f04f00004d1) (l 0xd2123d23923103122cd2d229128b28d24e20920d1cc1ce18f14f1100d00910510004553) (l 0xb25020f21010f1124523523102cf2d228e28b28d24e20920f1cc1d018c18d14e1100cf0910510014553) e) (n (l 0xb14c28c24c20c1cb1c81c818914614910a0ca08b04b000438d) (l 0x113d13913502cd2cc29124c24a24a20e1c81cc18b18d14e10f0cf0900500000512) (l 0xb2114113d138c2d128b29124d24c24d20a20c1cb1cd18e14e10f0cf0900500004512) e)) (n (n (l 0xe10f2cf28b28c24d20c20920f1c91cf18d18718e14a14b10c0cd08e04e00044d0) (l 0xf34f30f2cf24f20e20920f1cb1ca1ca18918c14a14e10d10b0cc08d04e0000510) (l 0x101913d138c2d129028b29124d24c24d20b20c1cd18e14e10f0cf09005000044d2) e) (n (l 0xc18d2cd28d24d20a20d1cc1c91c818914614a10b0cb08c04c000440e) (l 0xe1cf34f30f2cf28b28f24e24a2091cb18718c14814c10d0cd08e04e0004490) (l 0x113d138c2d028b29124c24b25120d20a20d1cc1cd18e14e10f0cf0900500000512) e) (n (l 0x1239230d2cc2d028d28b29224f25221120920f1cc1ce18d18e14f1100d00910510000593) (l 0x1024d2513d13913112cd2d129028b28c24d20920c1cd18e14e10f0cf09005000084d2) (l 0x111901934933d33903512cc2d328d28b28e24c24f20c2111d01cd18e14f1100d10920520008594) e) (n (l 0x1139130d2cf28c28b29124d25121020920e1cb1cc18d14e10f0cf0900500000512) (l 0x124524123d33123132cd2d328e28b28e24d25320c20d1ce18f14f1100d00910510000594) (l 0x134534133d230d3132ce2cc2ce28d28d24e20f1cf1901501110d10920520000514) e))))

private def gen_s0 : List Nat := [0x2615885221e085e21908408b10a443c10c902240bc43210830a00098562148878217886421012c42910830af10c8420c0856985584458504042b4c2ac222420216214884185788642101042b4c2ac222c7885621488648106164210514001002c42910f042a208882f10c8420c788562148854410616421060010b10c24af10c8420c78860914144165a544093042c100c2b022a08d30ab08888800610504178869410504180c0b102840bc234c0c2829c20227855e15621e085e21908404b00,0x2281e70a61651a3103929081840800019a117995611a44651115,0x4a4a0c8d1232c8a1222c68951d190954911a248b488aa232caac222420c1a21488591124464210e0c60014,0x1309c42b10a443210850261388562148864210a1c42b10a442240c843240870c101842692089e71869649440e102306288000160842692089e71869649440e1003062880801600416218e15385908428c08,0x1a4129046415906841910529044f39230b28d2481c64c51030810000f4120d209482320ac83420c882924a4519108441119a465911944f39018c2ca1c920d0401440c2001c11844f39018c2ca1c920d0011440c2001c018,0x14a3428bc8272084829c0a503240a50a155e440914a553912144f40e2c83463092871440400c2004c620,0xb488b22f089c22508cf22d088904a54455e51e1468511146795694458010,0x6141478112044221908458030a0a3c0884432108b0028e21488568456118614145844448414,0x1118540f30b38d2882471010120d30801f4d2a50acb2a2caac2a3229065811604481590539090ad22948d2c22c8a3222280c04957856695925521515,0x92232079a61c59441238a18498808000f9e159a56095425421519,0x92281e29871651a49038c98818408000f88118255095918421115,0x48c28c8f0224088822108892461464781110442111200404b0cb22cd0cd228c88d2685821444516144615884181184d0b042888a2c288c2b1081003018826917846091424421115,0x3c23348c12284884222c78466918245091084458e14,0x92089c31e61459269038898a08018401992911a46091424465241138f18c28b24d2070441400c200bc11849044e3c630a2c93481c01050430802f006124113863cc28b24d2071050400c200ac418,0xc2710a0a3c089022910c842246885621e84618505152210a34429d0cd42ad0884222887261010800613885051e044811488642111,0x6612887811a04501138844210e0cc2510f0228089c4221087001856451916484491424444f08e10c2893481872c504348045000ec1102b228c8b242248a1222278470861449a40c3962801a40a280076564519164844914244440103c22d089422948cb22126844a114a4659109,0x34429d0c3428d08c421c4884521e846a1168448111884289108a43d08d4224088c42140041285a215885211491138461111212230408c02900aa023408a029c2446081180520154045011a053804c48404081830912a742d10c3428d08c422a8a069e71631429841218e9042020004e30a1a214e861a146846210d,0xd20a303040a102120a3060569051818205081090529038f3512c518948a3081d31010030801f192124434828c0c10284084828a81c79a2a258c4946103a69080801840199a418205081090515038f34544b18928c2074840400c200ad2441910712b4828c0c10284084828c690608142042416105286443483040a102120a302927a212911a46091424455038f14d28b2483071811110030804304509488d23048a1222a81c78a69459241838c00888218402192911a46091424454014,0x30428108b22948c3228c88b21914645a5129456514a44651192302d209482b20a5030408c829ca5145914a46191464454518,0x10408102f209c82920a702120a720810205e4139052414e042414e720a248a7230488122242261a98124539182440911939034530a18b2472030443c20124404b0460e40d14c2862c91c80c010f081491012c0183482b208c828c0c102040a09a41590464161050414605294b2b0428108d228c886a3918244091c24448330c622188f223488b22228894c21408823918244091c24444330c622188f223488b22228894c2148e460910247091110040300d202c80c202080a30a8a88612806905641190518182040814130428108d228c8869a4129056414a0518182040814e30428108d222c8a5221a72069828630848e51059e10202488006206138182040817904e4149051810905050408102f209c82920a302120a094e18244091111830d28aca2328a3222a71a19851048a39630811e08001fa9456514691464434314,0x14a2b28a5230c8a3223ca5145914a4619146445851c,0x12254a85e2158861a146846211e7122c48a5430d0a3423108b103878856214a861a1468462115,0xd20ac830c0a3020408c82946905641860518102046414e3482b20c3028c08102320a726903241a41590618146046410205387480d230c8a3221269e60e11440a49631c1a4202022800ae704069186451910934f30708a20524b1840d2381011400570d230c8a3221220402112445a41590618146040811905280428d230c8a322121841e4149042410204f4d1cc3cb2881490c6090040384011c33c3c8292084820409e85954a56195465468c3511cb3c62891480ce402113481000533860c3511cb3c62891480c4402393481000531060f20a482120c302040b0828a49042418604081610515a308f22c3081221ad18479112458614e4438c3511cf0c60892c828540e1134810000f08309409482b20c3028c081028a29056418605181020514250c3228c8848c18790524109040813d0b23148c3228c8850a418a0618146040814e38202c8c5230c8a32212290628186051810205382c8c5230c8a322122041e41490424102058414124821208102c20a0b905241479102443433c30f03c881222a68e61458a41230210601c2009e08a1a39851629048c004182708027802869e3982944164843060807088a000b93817904e41490424146040813d3c82720a482120a3020409e879148454e102443421434aab2a8caa8ca8e9a61c39459231010a18881e0800238651a2058814644e424881231c8c1221c3904641a5059414804a418504f810c0922048c723048868e411906941650520129061413e0922048c72304886801869056411905181820504b208c828c0c10282a555955a0846914644247380ca3440b1028c89c8621a4851951934c08428918720b1433ce04000fc328d2a2ca8a32a22a5159451a4519109106021c,0x2091441c628100c0c234b016c940b482520ac824aa4159058a452911644391c2d202c80c50a9429402848062385a4059018a152852804e8e0c5202c80c50a942c24250097161879063814204e413d20d2893c41410071820d12d23103803708f0f20c7028409c825241a79250828200e3041985a48a07006e79063814204e413d08a0f20c7028409c827a79063818a052814204e414a3143250a7231c8892284885090184051018e150853805393080520f20c703140a5028409c829262864a14e463911245091093c831c0a1027209e9069250420201e30a3a21a461681c013a3814a050813905149c8c722248a1221211e14784a05a415904a41352482100d202c8094030809d1041a40590184051016104a014630e09208403480b202500c202724a05a415906381290504d20ac831c0948282a415905a38529116443493447229c889220a8a052814605a415904a411904d9482b20b470c522948a3223488b221c49a08a152863914e44491424424f20c703140a5028409c8284240610144063854214e01460501140a502d20ac825208c826a4a05a41590638129046414e520ac82d1c3148a5223488b221a49a22108e1460124051014214e013120928200404c1851cd40344e3cb008c2304703140bc82940a102720a088a18e453911245091094702f20a102720949049810020250c28e69e1a27205804679062814204e413d470a480a10a70098a3914e444914244242283010940b482520ac826a64952911644043c8a723470c723048a122141e45391a38639182450910a4702f20c102840848254249528524060854214201324ca0492a50a480c10a842840264894241060407914e468e18e46091424428838d0422800c92c41c518c4903d34401b3020a0824a3400b00220094230889ca8e152847914e450918e46091544429470a7228488f23048aa221450418453804201a5150053151c29c8a1223c8c123288aa2214a385391944479182450910a2820c2088834a0a0028a4e4509158446111e4609194455110a491113030e14708f231c8a722248c1220a1e45391a38639182450910a20e34204c00324b10718529340f491006cc080f229c8d1c31c8c122848849071a10250019258838c2989a07a4880361e45391a3863918245091092820928d002c008802508c222726021251284680160044018444e4940b482520ac831c09a9a4129056418e04d49429403480b2025aa4159054a445910d2c003242702f209c82920949a4129056412509220a0120930f0041461c108345038d2ca005c1089222d20ac82320a3028409e8911690564119051814204f41228d22842a3220241261e20008428c3868a071a594009a381790524109051814204f4f20a482120a3028409e879148458e14244142003c82720a482120a1026239052410905081310f22888a122126904a41590494520ac824a444434100,0x1c91241887c1617885a212085221908438724418805f7885a2106152219084383081c91241887c1617885a212085221908424724418121fa1050414886541050438c08,0x7a65126a1f0585e2168848214886421121e99059c6fda212085221908448d10,0x44640f38c2cd288247143081012100631c88e5186fd79538542159a5521519,0x79456511544e41250514186452414a0a4a3ca8b2a9c8a4a22261a5941082903923201a208079c03584200a05a4129042418605241410a42148a823050ad221228c188105fb4a2128f2829209a9a5109479414904d419460c409f154569515,0x4523c20b0820c89d02a209f19110205e4149056913904e448859a315f12850214a4419144456910d0942810a5220c8a222b48868b34720527ed308cc3c88ac222249150211e4564515,0x114063ce30b34a2091c5103093481000671c88e5186fd79138442119a45211191c88e5186fd79138442119a4521119,0x17a11a84e2108851217885221a4842872441661bf6084e1108456219e452111d]
private theorem gen_ok0 : verifyRange 20 272 gen_gt 0 gen_s0 = true := by decide +kernel
private def gen_s1 : List Nat := [0xb34a20617ef28aca24a0c322720a4829c1e54595494454d10c38b1462091ca0c240f04049101ec31434430e2c51882472820d03c10124407b0850148a823050ad22222cd288185fbca2b2892830c89c82920a5079521445954944543100522a08c142b48888b34a20617ef28aca24a0c322720a4828c0a4409150460a15a44443ca8b2a228a4a22a1081a61c58828c49050e886120782000ee2cd288185fa823050ad22222880b3472451bed2884a3ca0a482722cd1c9146fb4a2128f2829209c96951934c2ca1891c814310204001cc31834c2ca1891c814210304001cc218,0x1a21a24589159556211e34434a8b2a24a8b0a2428ac42a28850638d2559556886821608555558842821c,0x24914285521d24469244f39018c2cd24a207053005103080830461248a142a90e9223292279c80c616692510380982288184041a4914285521d24464018,0x81e70a69851259038c2061248820010e51879116445621157102c40bc82420aca24a8a508a1e2458911555621190c50a30f222c88ac422ae205881390444159449514628c2048f222c88ac422a15544a1e245891588464214,0x95845612184821408479186452115844494b0cac30908c22908d222b08b2222888502209584561218482140847918645211584444250d2c32b0a242308a4234888a22b08b22214008386148865211486161564565115,0x14b08c22908d222288cac2ab0ac22c888910211e461914846561558561115,0x4a0508101065814606941450538a308842128d022408a023250d04232468492161054419a852a1848418018,0x5089222288c8c2d08ac221c209461124445111245a1158446800c,0x26a1468492104852a1488408342cd428d09242090a542910831e81a01858251271038c1882a61248813618202009a851a124841214a85221014d42950a3424908242910811e81a09858051271038c1882a61248813608026a14684921a1058414a85221050c01350a3424a0f082c20a482820831200e1048410605141410505c308a02830a402080a3161120441a54847811112d01c2090820c0a282820a09e115844811484781111,0x27a14084a1180856111844282d0ca42b428d0b050b4a21c6885e8186856811a058414634303080902b488d22c48c30292428562518960a1112d02240b4a2b088c230c0a505a15a546958285a510d0c408109423010ac223088484555244155124458b2ac32af229c8a25083022859561957914e4512840801400422d0c142448b4a21a8e4565115467918644e4149053847288aaa4882aa2488a821800845a182848916944349c8aca22a8cf230c89c82920a5002169445a1828489109443427282aa22aa9222488a801862560215844611091020f20a482b20f2827269859470c29239021e18408004f8a7079052415907941392f22f288aa23269870450c58a2123901a07a48820012e1545881490449179456513931029208922f28aca27240879912844621584425cc89422310ac2212e9856215a4454418,0x4204a410a44891e6060814621021489123cc0c1028c92219214884221e446111112442110f2230888892250985291829786115,0x13488d02c20a323048a1029448878212084a111844911868561119,0xa91a2446410906441e146451490528d1292228c88ca079c68e3185924142a22061020015628c2079c68e3185924142222861020015620c09119a979051d40e34f1cc2c920a181005103080a70471038d3c730b2482860011440c2029c01c,0x38d10c28b2481c61430903c1000af2142508f422908888a11e84521111,0xa128122b48c52224a904a415a462910245082105482520ad23148812282028691124467a15a862a10a5482520ad23148812282220079156456516905e414904f4110bc82ca09202b20a483c80a318a569847915645e5139452611e3910b22920a850c042488a48a1a14b0ce24cf8142c109222b50a222147060221790594124056414907901450cf03c8ab22b28b482f20a4827a5685e2140862a15884621a08408b42bc42810c542b108c43410810600790594124056414907901450ac2010b202a20f202a80a802947221e4165049015905241e40514b28b483ca2bc829209e8e784295a910a450912a4529115148b0109222b4a812b2b0871a411e45e4139052419504f8ca09202280cac2b20a482a80a70e7810607915945a415645e4149065413d1d22848b102d208482520a48282424588169042412905241413442b108122b488886284795595454569119,0x9a10684a11a686a114845111121ca2b28c8a2ca09282928f282943945941250548549479414a092051013420d094234d0d422908a2222226841a1a6852114444482b2a08a3089222088b442908d2222a88811155944651094525119,0x7a118459119a85e11484611112248a308b223350bc22908c222243882461e44591124461a5598526119,0x17a118466a15a85a21484448110d103c209082d40a503220a8829c30817a118466a15a85a21484445440f082420b502940c882a20a7054518466a15a85a21484444810,0x3d0a5425108a42890cd42b50b4420c1e852a1288452144866a15a85a2101,0x342310a042ad08b42b10811685068462140855a11685621021400b428342310a042ad08b42b108108004914621e5155a11685621021c00aca8b2ab488c9c68611631261440e28881e9220800638a3071a18458c4985103882a07a48820018e20c14215a8434e3421832c930a20714445240f040030c4a8ab2a2caad223228614215a8434e3421832c930a20710549140f040030c050a842b5086959515445955a446440c38d08b18c24a2070c51103c1000af1830a10ad42126a042814207a112a052814e3502140a103d089502940a720980a140a150856a10d38d3c62c324c08a207144491401000bf1430e34f18b0c93022881c415245004002fc40c0b2ab48aaa23271a7963181125103862888a008005d8a3071a79631811251038620a8a008005d88306a04a810a05081e8852813d1502140a103d10a5027a18414215a8424e34c2ca2481c614210304002dc50838d30b2892071840850c1000b71020e34b30624a20708314404002cc608,0x1821651039230a18408071a0659061504444c2c42881c91850c2341000a30c40830a8222261621440e48c28419a0800519061504444210,0x50448e31020a1820185819e5105a01080690184058412807901420d03040a083c889482c209d068019069418505a01480590129079013d3443480b202280d002400f202200a30a7861054416804201a4061012807901410c834a0c282900b202520f2027a1a0608141079112904e54408c82528f1026ae5144110d1443c908a8818644791109248294894a3c40c882a20a524a552952951528d3091c50842c81810c03ce450024c11428d3091c50842c81800c13ce450024c0142c03cc0a9026a11461268e20c59028680201e7011611a1601e605481352c03cc0a902624904a51560788191054414a3223288a52aa888a9471268e28421661030219e0228011e08a1471268e28421661030019e0a28011e00a12016004801e004e4900b002400e802f00f0027c30d3c4390fa303400c003cc0a9028c21e12016004801d005e01e004f4c90c8c3c9081028291879210205044382402c009003c009c9601e6054813534c0b00f302a40988451a49838831640a19c08081e0459601e605481357302a409a9201e604c42302883c9096b9212d1020c88f2221250648431038829608069803f84110d2832421881c41412c03006f0430208869419210c40e20a01609803784110d0030a2cd3091050c81c608100f391413480670b02240a482a20c303040969469859220a19038c10202479c8a003182581604481490544186060812d28d30b24414320718200148f391400630b02240a482a20c3030409680582022861c3f8d02520f2230409a868129079118204d440450e30bf2944641d104c45288c83a20988411e51434510f2422a206024a08,0x52112865217844e114844182908943290bc22708a4220c2821a91a244e911205081450a433d29c4a2308b0421e944e959e144610e0c50290cf422509c220aa207481e1048413a044814e0a433d08942708828a085a21a91a244e911205081452d4ad128ac22260400240851628c3921a489c6a07812e148689148444a17884e110551229088942f109c220a2882a5169444614944253c08b02f48a7028c089029c6385e2538959e11184545109c229d08942f08a4220c94844217a559e111852510d0c50708a742250bc22908828e114e844a12885e114844192908843d28b3c22309122928868421e9459e1118489149443450454c28c09282240a1027a460494112050813d1021528b4a2230a4a2125104601080674158052011405382a8a302a40928328889028409e8e91a24450104044815405054488a020808902a80a09a2515850411124a22308498101484211584404708c742250a242f08a4220c38463a112851217845211061411508a302a409282840a2828a46054812505081450514230d4a2d28a4a21261a51021600c11239c2a218281e0358d00230913f50889023008402b009c981018865217a05681e205841a104d5290bd02b40f102c20d0826a5a94841a214442000a42108ac220260451000858c39229e18271a04f85210844e21584404230d4a2448a4a212a944891494424400,0x7102720b283348a322b20a305a1408569146442119a45291151a8104945ff82129446519a4565119,0x950bc42d10ab42510c242044615a2142155a12886121020c008c2b442842ab42510c242041000d3c824b1bfc488c82120ab02920a28d3c824b1bfc488c82120ab02920a29091464464f38734c18b248283102405040036c3183ce1cd3062c920a0840d0141000db086069e614317f7895a2524152051d,0x2991264509146050814a322b430f0423088422d08a422248a429912645091460508149704a41282c3210b4ca9328c8434640a1fe4c8f0a2d28af028c0a50c1902092ff43290caf0a92c29328ea030a1846110847821684521111]
private theorem gen_ok1 : verifyRange 20 272 gen_gt 31 gen_s1 = true := by decide +kernel
private def gen_s2 : List Nat := [0x5102c209502340f0828c2a04681462d11440b0825408d03c20a08821e806a0108041014a4501440b0825408d03c20a08941e806a0108041014e5102c209502340f0828aa2058412a04681e105049405102c209502340f0828c44875351514589445102c209502340f0828a2a0468141048a05902fd5111204a91d4440814a6b0a2a28aa2805a002112884611092c40c22892061c504040f38d300e304201089442308849620611449030e2800a079c69807182112884611090021440b0825408d03c20a10801e81420504044014e4d00400f40a1028202200a524804502c61c4f89022a0c282d209482644502c61c4f810a2408a830a0b4825209902604502c61c4f810a2408a830a0b4825209900605a02a012507a010804101451003d1084420808802941222a012507a010804101455102c209502340f0828208478952884611091420d28f4a2128869621419240c38a11c08069805984186947a51094434b00a4024a0f0823008a02945805201250784118045014a4910b00a4024a0f0823008a028a5805201250784118045014a0d10ac09283d2889020409c8941e9444810204e41089443c488c22122887891184424d28f4a2128868a1858850649030e10a71e08069806f8561094434b10e2852421832073c101140d300772c42d40b082340f082726a058411a0784139710a0208a84182032c7189fa822308e8221258605215a4444b24420a1c6045003302035c1100a42b48889648841438c00a08660406b85215a4444010,0x1490ca42a908c22908b222b08922288885386128865215485621524521115,0x30b10a2091c518308e341000cb1223c88aa222292954a54a555911a12a242888a3250a9434a8aaa2c28850630e215645295524566864a15284282180403cc0a9029009e8861c59478a40e6923241840808a00438878080798152052013d0403cc0a9029009c964129478814906441510528c88ca2294aab223261651c78c20a6903921a2804080075863061651c78c20a6903921228060800758430080798152052013d3ce0100f302a40a4027221879651c29039a48c8061020248810e080798152052013d7302a40a4027a58079814804e44382883c90ab026ae485581351440488f222a88889859421048e28c686102000fe544444c10,0x21030c0f1034408282944206181e20688105052924421030c0f10344082828a4206181e206881050528c4400c2828c843c08d022324146421e04681119,0x3403080f403500a402080a516812107881a2044813a1120d00c203d00d4029008202925a04841e2068811204e45289083c40d1022409f04a5e2068813924e0d28ad02420f10344089027c5a07881a2044813928e0250f4a35288a9a21858a49430e42018408079c0798c281287a51a94455d08d4222268052018404101e806a01423402900c202080f403500a1248048041012017a01a80508ca0a4032808a020b0f403500a52680a05440528052019407a01a805292404501080c08bd00d402842201a114a04941e2068814504f49409283c40d1028a09e8a215a04841e206881392d02420f1034409c84a1e946a51151441d08d4222268a61621448c40e706102020781e61287a51a94454250f4a35288aba11a84444610,0x2302440ad232c0f103440a706a59695a2148866a5e08682119,0xd43350cb422d0b4420446147a19a845a1688408400230a822cd423508b42d10810c00e586921248669168445513d014e30b34a2481c11844800c203ec11472c34909243348b4222a89e80a71859a51240e00c224086101f6e5869212486691684454014,0x1223350b443c88891285a2146a11684521e2166a15684181101223350b443c88889285a2146a11684521e2166a1568408488cd42d10f2222200804214a1788550849111622c2b20a203c3088c292092028488a211556156412407a1549050901412228c2cd42d10f222222881a2542451911938d3cc2ca1872480c510245004003fc31838d3cc2ca18724808510345004003fc2181482848f4829209e9091e9052413d5122948f1223a71a61458e49020c78a18408006f9a212445211e44444e1c,0x3861a185061048489c30d0c28308242343903861a185061048468620,0x45951611487961a584888b0a4a22c2f2c34b08b0a4045852111657961a58448420,0x4c0ad23cc0d3028c79c68a89460e5904a420c9a0184080085a4882605691e606981453ce34544a3072c82501064d20c2040042cb489303cc0d3028a8221a4149046012546411e906a414e120ab48a29e886945261e946a511513028c09282a3088c3cc0d3028428b14f20cfcb42490b023c08d0222296849216047811a04444f144b4a930f0c34308e91811e07981a6046414274e353889223480c0d212487991a64444490ad03240b083c40d102520a50c203484921e6469911113c28c8f4a35288a94386945261e946a5115,0x2091859a8fe6a16884921e1c4188246166a3f9a85a21248787101,0x4132ce30df92a34b0f2a28a893104cd24c3be3109423c70a4433489118483494ca2cefa099269877c42148874219a4489324,0xc4bac8cb228c8910615d646591464498720,0x9515687951a54498ad092a3ca8d2a24c1122905568499224,0x2d03c40d1028461c79651a80041298238c28892218408f98805a07881a205044c0f403500a4028c2607a01a8052014601224c0f403500a402949a224888144981e806a014805281442d03c40d102823487a71a9c51210e250a690f4e3538a2421c1840d21e9c6a71448424a509883d38d4e28208702106201a8071879651a80041298238c28892218408b9681413900b40f1034409e8821e806a01480518a089023d00d402900a702886815681e20688141227a07106fcf40e24837eb40f483520831c802087a01a8052014540f0b40f1034409e9872059469e0104a208e30a2269061023e2945681e2068814138c2ca34f400209491047185103081133900528ad03c40d102821295681e2068813d30f0b40f1034409f1a71859488079242682438c2881840823699e1a71859488079242482638c2881840823691e0d218487a71a9c58710a318bd58d5620c08418782507a01a8052014534a2b40f103440a11095e886a2148848014a49008a071241bfe8c6a315a0418e402d03c40d1027ae886a2148848014a12aab40f103440a0a47861c6121e9c6a71548438c38c243d38d4e2a908498780a20941e806a01480514d28ad03c40d1028269e1c62059469e0104a208e30a2269061022e5a07881a20504e30b28d40f0082514811c61440c2044cc402d03c40d1028251461112607a01a805201466a63298aa820a0515681e206881413500b409e9a015147a01a8052014e340aa28ad03c40d10282d606581550415ac0cb02aa082a07871e004e2ca30034824304f0871851010f0c000271651801a41210278638c2880878042003422b40f103440a11c61651e81a08041292688e30a2061020e9201a115a07881a20504e30b28f40d040209453487185103081073422b40f103440a0a28011461112107a01a8052014e4a8ab40a09c806845681e2068813d1e7106800fd13ce20d07ed00ad03d00d402845184841e806a01480514a309083d00d402900a29c786845681e2068813d2d0bc42d10a0a5a1404100,0x1630851240e18408071a60a0919621231439008a01818471a081822858848c50e40028260611c6820600a1621431239018a11808071a081862858850c48e40428660201c6820610a044b28918420730d143081000f730402259448c21038a69818408007b8445102c624a20710100308c140ef0440b1892881c40010c230503bc0102c628920710308100c140ef0c40b18a2481c408304030503bc2100c9648c510382200286101ce058612112445516185021a544090c08902040d2c2d20a2829c0800161848449115458614086951010b030c08902040a482aa0b4828a0a70581860448102052415505a4145053824c02c309089222a8b0c28108096005505e0108079010405141a404e4a808a03c009002200a2c3400a117810204841a5450413110e0d40a502f208c83ca0c2834a09a98618484c214084551a5454510235435009403c80b202280d2027aa804a01e40590114069013d4f230c8b0a2228d1422a31a15414505e0108079010406901392502f208c83ca0c2834a09a97810204841a544c53c888a34508aa955110440118,0x71e58e50df34f2c7286fc102f20a4822c0a10e3c918a33e69e48c519f0245e1148444471e48c519f34f24628cf8122f08a4222238f24830af9a79241857d65119,0x10b1cd3cef9a78e58677cc3c72c33be0f0a343d08b422888810e3c92842fed30ac22908b222308869025494469509446458e69e495f2915245408541111,0x390348305f906a05162fd241644564119051841a81650df409509149442511d1841a8145fca4549150a1408541115,0x34a3d330bf9caa12ac9c2888b2224440849554914245928458520,0x1e514944251814448e09134b10624a20c1470430134903c1370440e09134b10624a20c1470030534903c137004061c49428df08c38a146f9a71250a37da515944641e5051411871428df34e24a146fb4a2b288c83ca0a28430e24a17e11871250bf1a550511938234b18a24c2041c50430103c1330460e08d2c62893081071400c140f04cc0181a71238867f911a444511091a7182047fda01280520152051869c60811ff6804a014805481411a71811e87d201e00680160048014a1a7182047fda0128052015205151401a7182047fda01280520152050469c60811ff6804a014805481461a71238817ca01480420141090069c48e205fe4845815104f469c48e205fe4845815104f44081a71238867f911a444511091a71448e27d911e50494182442414e3ca292884a3028888238c10137e0d082c3ca8b2a3050a8a2040880238c10037e0d082c3ca0b283050a8820c008023892851be69c49428df69456511907941411a71250a37da515944641e5050421871250bf08c389285f8d2a3271a58431449840838a09e180097823071a58431449840838a01e182097803030e39a71c24e08,0x61e58e50df64440817904e4149045415a45082508ac2810a5220c8a222b48868c3c82462be2b2b4c2330f222b088a924515850211e4564519,0xe4082c637e830f423508c042888890e40a24f03fd08850b010a222240080e40a1cb1be0c8f082c20a8828a3902872c6f8323c20b082a20a28d4092872fe720494397f6984661e44561119,0x72058e423f3502c7211ff202480aa029439024b1c8f9a81258e47f90124055014a212072073503c00aa80a5209039024b1c8f9a81258e47da510947941490514720496391f35024b1c8fb4a2128f282920a296952140f34e3082c92870c6085101001430c8103cd38c20b24a1c2183144040050c22040f38d3082c928714610308100143148103ce34c20b24a1c41850c2040050c420,0x8264a451df62450a1e244688264a451df62450a1e24468018]
private theorem gen_ok2 : verifyRange 20 272 gen_gt 57 gen_s2 = true := by decide +kernel
private def gen_s3 : List Nat := [0x82241259dfa1859114447861122089049637c241a105841d1078414a304082241259dfa185911444786111208906125fda11e64509119,0x69c392589f6907981420508e2cf34c40a2481071854c30810124414b2d0069c392589f690798142050469c392589f69079814204f4e34c3ca24420b1c64054430810014f40f069c392589f69079814204f4e2d034c3ca2481071854430810134814b1a70e49627da41e605081411a70e49627da41e605081411a70e49627d641e604f4b3c1a7103125fd011e0844469c40c497f404782111,0x1c81449837d0812904241210604149078414a1c8126163fc5818205941e645241451c81439667c0915047821484464720512617fe1956511d,0xf38d3062c92881d01440c2040055c69e512397fe45591119,0x7a2494689fe10484106051414105287a241251bf58448110695211e04448d481e89251a27f84121041814505041491e8904946fde115844811484781111,0x4686461a8469a11087a11484438ab2a48ad288d43490a4a21288b24187845211544511158860911d,0x7905541450565182052414e3c82aa0a282b28a4829c626156145856952149044f38d20c2ca2411c614400308163048124113ce34830b2890071851010c2058c020,0xf39034c2c72882461440c2491040059c69e41430ff79052415907941413ce34c40b1c62882451110c2040057c6401a79050c3fde414905641e5050458869e50df1e45e5155451511d,0xc8892222a0ad22f20a4828c92845614186421a8456054815111121110c8892222a0ad22f20a4828a14d40a1cbf8acbc88ac229088c856140856454914743d08342c90a242b5088420c6a046813a04a815a050814e04003d08342c90a242b508842020cd40a24ef8942c10c8425089c22908842214a944a513a1568542142510d0c002b0a0c2448b322a48a222224184891664549144444461c,0x2091459a37f841210418145050414e209125166fde115844811484781119,0x2842508c8429088422345084a1190852110844684182099c38c7fd22508948459284887182099859e47c8959085211084468818,0x207a271a61059250e30a206126902002ee39024b1c8fbc82920ac83ca0a2a079c6988903964943242881840800b98e8839024b1c8fbc82920ac83ca0a2979179445512140f34c3882c92870c60851010016f0c8103cd30e20b24a1c218314404005bc2201c8183103fc49115458814905e5159451872051031bf4087991284462158444472049a311fe9856215a4474620,0x1e71a41859250e30a2201840800bd90a51645415213ce30d20b24a1c60c508404005ac3203ce30d20b24a1c60850c404005ac220,0x2099869077c9119a97905262099848297c5216884a21e146451020490826516713f4614a2104878959a8408024,0x479459541465955a449840aa82a048ad2244292081550540915a4488424,0x2280879a71859449030e2861269020030e3d134718efd222488ad422247955951655691221019e89487c1a1188482140855a11685621020c804047a2521f0684621208502156845a15884082201e89a28877c8855a44645101e89a38c77e91124456a1111e89670c3fc5910246a4129056914a1e89670837fa216a44a910a450914a4474610,0x14215a8439140234e3cc2ca2480c4147193481001871031140238d3cc2ca2480c7185113481001871c31140238d3cc2ca2480c61c5113481001871831140238d20f2cc2890c7185113481001832030a10ad42123912cf0c2fb5025408502840f442940a5061050856a10945034f38c2ca2481421031c6040062c50845034f38c2ca2481021431c6040062c40845038f34c2ca2481c2183144040062c70845038f34c2ca2481821c3144040062c6084500ce3483cb30a2421c61444d2040060c72261011ff0284941e5055410d1c8984047fc0a12507941550434808,0xf18e34c2892c81c51030810114018f20c2a088c9e71831a5125903861202880800bd86304185411193ce30d28b24620708314404005fc2183ce34c28b2462071440c204005fc5183ce34c28b2462071050c204005fc4183ce34c20a2c91871440c2040056c818,0x34430b2482861c50c20403ce064c61a40e315f64479111134c2c424620a1c538308100153184061a40e315f64479111134530b1082891873830810103c14708222a10d24504cf82c242888a3010f0a204a154a45e155a45808418f000869228267c16121444518087851010061a4122fc22129078a169060413e040061a71014161448602102148a2a0f12ad22cc820c7800c00d20917f2109483a10b4830209e9a0030d2481c6faa228889482320f2828254451112904641e50504428888a3268a61620c41250e18270401e09f863068a61620c41250e10270601e09f843008a04111534b30420928518700e0430813b0050d30b10824a1461c338204004ec31434c2c420928518708e0c10013b0850d30b1c418920a14e3c30810012b1869048a37ca21e484746141869c44d10,0x1e89059a37da411905181e2064414a1e89059a37d6411907881910528d481e8925166fc69144478618644647a249459bf1a45111e18619119,0x1a81241c3fde91e245a9112050814a2a428908422d10ac22122c535020ef8f4af12aac28b08ea079a60458e71049430a888182002be10e15214484211688561109,0xe09482505845219085a6549947868e912519fa1948657854961148526522487072459061ffa184611084782168452110d,0x3d12c8345fa5034409082d40f082943d12c8345fa5034409082d40f082946a40f44e940b502943d149314dfcb0a2a28a428a29126908a405211845a21484455140e14c3cd2ca2480c7086484040068c3140a42308b4429088aa281c29879a59449010e18c9080800d185211845a214844542144503ce30520d2892c7486103081001731e89251a47c5211845a21484454814,0x81e71069859250c38a2221840800d3852545555912140f34c3882ca2460c70851010019f0c8103cd30e20b2891821c3144040067c220,0x3d22cd248fa122520d482920a0829c3d2307349fd123c089022d48a522423d2209347ff0a24288f02d48a3029c38848a2cdf9e91c4126fde25a454915485475220,0x4225108c222434e2872c4fac43440b0825408d03c20a702200844a21184444e18530d2ca2091001c10c240f49106bc01038614d30b2882440c70810103d2441af0c40e18534c2ca2091021c304040f49106bc2101a71058e27e8816104a811a078414e1a7124163fc211e254a211844447100a42b4882a23270a60c59a51048e08022218481e0d382301485691054464e14c2cd2892060070440c240f06ac01838534b30a2481831c21010103c1ab0c60e14d2cc2892060870c404040f06ac21838534c2c72482861030810103c1571c6069c416395f6947a51151a7124163fca91e2450869c4163a1fa9154459205201e9148814a490069c49058ff2a47891411a71058e87ea4551164814807a4522051869c49058ff2a4789141450069c49058ff2a440814a17891421a71058e87c5211147a45054545119190069c49058ff6114a914a97891421a7143a05fca210847831112d0069c41620bf56054812507a213d1a7105882fd5815204941e884f469c50a217f22078451d105069c416395f6947a511538434c1491cb20a18f0c2040450066c69c50a397f0844a21e2444469c50a397f0844a21e2444469c49058ff6947a51151c5069c41621ffa805a01e8041014a1a71439627ca8161078413e112069c41621ffa805a01e804101491a71439627ca8161078413d1a71439627d8410547841461a71439627ca8161078413d2cf039429c789f34e2872c4f9502c20f0828c10b1ca14ef9a71ca813d38f050a712417f34e14a1cbf9442a08e8222234e38ac22a71a60849650a40e31e184080095882828538920bf9a70a50e5fd411d04444e14,0xf38634c28b2472051030914010018f1a79440e5fc911e445511191a79638c87c201e60548148052869e58e321f080798152052014a491069e58e321f08079815205201451a79638c87c201e6054814805286441a79440e37d441e485581411a79440e37d441e485581411c6069e510397f2447911544464f38d30628b2472101440c2040051c69e7544464f18,0x1e8126105fc4a1e946a511e1e8145903fd2812507881a2044814e20707a0498417f1287a51a944747a0516419fe846a11191e81458e37ca215a04841e206881461e81449837c4a1e946a511d1c607a0516419fe846a11191e81459037d6811204841e206881461e8126105fc4a1e946a511d1e81251647fa11a84464818,0xf44b34827e520a123d20a482943d128b348fd122948f1224a3d1248346fd082420a503c20a50f44920d1bf4209082940f082946a40f44e232a502948a40c25128b37e7a261241bf68849114847911191e8984906fda212445211e44465124,0x229145986fe5a54987861a184988a459849df3484921e6469911a30908a451c49bf6945261e946a511d,0x34f289380f8d03c40d1029434f289380f90a3c40d102340a7109034f289380fb4a2340f103440a71c9034f38d029434f49300efeb032c08a820c9a41e90013cd30b200389291052407185103081c344000279a6164007125200a488e30a2061038601400069e49c081f6844681e2068814a1a79449c07c685e216885050d0a020801e41859c69250600408e30a2228037e1801e41859c69250400608e30a2228037e1001e41a59c61250a00808e3061228037e2801e41a59c61250800a08e3061228037e2001e41a61c59250e00c08a2061228037e3801e41a61c59250c00e08a2061228037e300084f34c2ce20a2414001c61440c206ec120109e69859c41448080238c2881840dd8840203ce30b34a2480c21c614404006dc3203ce30b34a2480831c614404006dc2203ce34b30a2481441c60c204006dc5203ce34b30a2481051c60c204006dc4203ce34c2ca2481c61440c204006dc7203ce34c2ca2481871440c204006dc620,0x71069859448c28818408078e0e3884e30b20d2890460071440c206cc120,0x4c0c102b208c824a0f103440a2828420861914987861a18458a401303240ac823209082820f1034409e9061980460148059010407901a40518b3c1303040ac8232092828a0f103440a0898192056411904841e2068813d10430c8f0c34308aa591e18686111,0x8a3208b2422108d0821908442165449511544851a145451114408118132bc4aaac344aacab02288420400c0821908442165449511544851e145451114428318132b44aaac3c4aacab02288421410c0a11e15685515]
private theorem gen_ok3 : verifyRange 20 272 gen_gt 83 gen_s3 = true := by decide +kernel
private def gen_s4 : List Nat := [0x5308442c10f0434108302216087821a0841890414c2110b043c10d0420208858211207821a08418c90c483d10d442120a5120808858211207821a0841460014c2110b043c10d042021487811a04468290f0234088d19214846421444478a10b2a24a88aa2428c843428a8a2228850638e2545616484595a25565590842821c2842ca892a22a890a3210f0a2a2888a22428e28951585921165789559564211210713184860b28a4a2c88f46b51ac8423c60c0a610885821e0868210544f38030d04b2894081c6485103081d318105308442c10f04341080a279c0986805944a040e3242881840e998210497821a0841460004004a0b082820f0434108309814607811a0462414a18104a0b082820f0434108282216087821a08404900,0xc88f0c3430b0c2346447861a1858611a0060b12f0c3430b0c23468c1991e64699158441111d,0x6607981a605641010538020f3034c0ac829c6a63821a085011214903ce44c20b34a241007185103081db0481240f3913082cd2890011c61440c2076c020,0x30e10b2862091c53430810124503c1df4423d08d422c88889871650841231a38a886102020783ae6882211e846a11644444b488883c88d2234209b21014406845e0068016005090344202880d08bc00d002c009f1e6849448419107a11a845911451083220f423508b2228a5256211e846a116444445100860e31a77d1016007801a0050821838c69df4405801e0068014274835208882e80a5108081e0430718d3be880b003c00d0027a8d05a41e906a41110528c0088a3c00d0028241e0441e4469113530b28e10834918715044f0c2040053d03430b28e10834918714f4500c2040053cf3410ab108b222226081a41e906a414404e4688b223d08d422e888934419107a21a885d214e1440688b223d08d422e88889831e59468841270e2a6806102024882963445911744444c102203c00d002c009eb801a0058013d224bc88d2226a31c1a41e906a414404e5c88d2226ae4469111930b28510620724e343081001cf742350888b891a24454418,0x2039e71a61449640c206102022283ae4997995a6541151d,0x38d30b24520a1cf190103081001e70523cc0d3020209e9011e08682115,0x2c8c92304884832c8f282ca0a51165a645991e64609142456511d,0xd20f483520c2828a0ac0294e99569145061413a1520d20f483520c2828a0ac02925a451418504e4d3cb30a2461483801c4043091401ef00e0d3cc2ca2461483831c4081011401ef0ce0d3cc2ca2461483821c40c1011401ef08e0248a123d20d4827a6985241e986a614586101420b028a0f2634989c9141e4c69313971434508e8a781245091e906a413d3023c08d022324945a41e906a4145065014251232408483c08d022c089e902169062410804901e4069014640f0928b483280f483520a282829204241e0468116044f5d22d48a72e0868211d3860d30b14a24620710e0c2040054cd18722b48a8a9a61631229440839c1840800f588916047811a04464414,0xc30c0c2308a422888f4435108925214a46161e18686119,0x192544958612487921a48488308f32b4caa4c290889084046158611257921a48458520,0x6f433d0af43d088d37a19e857a1e84468918,0x6d23348ad224492279c6a041661409298038c2881840ff8240da466915a4485244f38d4082cc280253047185103081ff6d23348ad22420101a212884221d086421508408814610897fd3864e1538495120,0x4c8bd28d4a2d28913a65a995a65944478620,0x3a01a805a01427403500b402849203a01a805a014234c2ca3d024e2061d14d21440c2040081d34034c2ca3d024e2061d14931440c2040081d24045010a8f403500b4028ce806a01680518644128a882c2a28c6a20e80e806a016805086401e31c81a47f54595155451e128a882c2c28488e1a80e1068416104f4934e30b28f2061d21440c2040450080c93c7083420b0827a18f348247f9c31e6903ff61198456114a08c3d20d482d20a2029c7a4063cd2091fe70c79a40ffd84661158452470c79a413fd846611584474d3c7083420b082721047a01a805a014a0823d00d402d00a522905117a01a805a014a1d20210f403500b40282e986a6169861218205187407083420b0827a18f348247fb082a20f423508b422943863cd209fac23d08d422d088e9a781087a01a805a01413ce1c20d082c209c9269e61651c40c3a0288184080922101b841a1058413d1e69049c87ca011007a01a805a014a1e69048c77fa01a805a014134f1c20d082c209eb841a1058413924e0a28c0a3c20d082c209f0141e806a0168062014e38f0a28c0a3c20d082c209ea051e1068416104f91309c927818e348247fea23288aa2282450414188069016407a01a805a014a08c3080f483520b4828a8147841a1058413d390031c69048ffd446511544505a88ca22a888e9a70192902840d422d08a51a59491c39848c09088081e98a206103f68a414814206a11684524d2ca48e1cc2460483c04114c5103081fb2903508b422927a41e915e04841a0c58314220c23409103d00d402d00c4027c8a01e915e04841a0c5831413d22bc09082a20d062c18a11e0544148812116a016804f4f401d21c228843422b08a0a4847a41a905a4121051014a0502440f403500b4027c7241211e906a41690484144052550ab42a8269651c62048e30242201e2881840fba28069651c62048e30241e0222881840fb9e808021a71650e61230240080a206122783366820221e1068416104e4f488423c88d222c88a11495e116845611414890884242888a34a8b2a20210848511146951654404d382bc3442b10a3a69650238c61241c01e80a206103ce2217845110684161041401c0443c20d082c209c82301934b28c2481801c11440c207cc01834c28b2481831c214404007cc31834c28b2481821c314404007cc21834c2ca2481851c40c204007cc51834c2ca2481841c50c204007cc418,0x1a2116450110886691464438cb09242410cb0a8c2b24290889081886555114445a61658651119,0xca8ac83cc8d32292084829ca645951590799149042414e4530d32a8aab328c9e81c61a59431229038808418092210782307a071869650c48a40e2001060a48841e00c21919244641e504941414922320f2824a0a0986560969914945951e64425115,0x16416107981a6046414604cbcc0d3028c62216416107981a604641413042300f203480b2029404156416107981a604641454500b20b083cc0d302320a096411905451e606981460a8ab20f3034c0a0928005456416107981a6046414604cbcc0d3028262010110984452c0c902308d222c88a3248118469116445192440442c20ac43cc0d302320a098415887981a60464141730ab22b08a4b0b0c2c90d30a3228282204044261113cd38b24a3072040061410c2084c0103ce34b24a3072040c6142040084c3103ce34b24a307204086143040084c210,0xd32cb22b328f1a612045011198496180445811c34c2408a02233092c30088b003886464918244641e5049414549230488c83ca092828a6195825a6461914945951e64425119,0x3408902a20ad03c20d0828c681468112054415a07841a105292440d02240a882b40f083420a288511a044815105681e1068414a1d10d288d02240a882b40f083420a516880844444108d02240a882b40f083420a308451207845a1146913d3c40108889c61a30e51641220229e80018410d822071868c39459048800a7a0086104360081c69830e51641220629e80408010d862071a60c39459048810a7a01820043610815a5e946a511938d30a1cb1892043c50c2040085c418234bd20d4823a71a61631439240a78818408010b9891e946a51191470e34c2ca1c62481440c2040073c61c,0x2447921a48408748f24b4928e9491dc8672148848934a9223c90d2439088b0a402447921a48404488f243490e4222c52477219c8522121140001c,0x708f0cb4328d24954447861a18408018,0x1a955a544961a144852519494894288c42290f0a3228a8a21419028411884521e106441510438220,0x869469156451519544894a88c42810f2a32a8aaa21419029411885021e5065415504382204d14903c838c28b3491c51840400c208ac5204d14903c838c28b3491c41850400c208ac420,0xa12a8423478829a70c4945983900801849a2920117823078829a70c4945983900021849a2920117803078829c68c4945983901840809a2920117863078829c68c4945983901060809a292011784301285421e946a5115284a050a843cc0d30234e886a211484748140b42a10f4235088884a188848515087a51a944580d2a84aa10f30b4c28c96150487a21a884847100942a10f4a35288a9421e846a1111,0xc12d342b10f3430d0a4224889106914446591e245a11484468c20,0x1651264d244f40e24d30b2852041c60c204008dc5244d244f40e24d30b2842051c60c204008dc4244d24503ce24d30b2872061440c204008dc7244d24503ce24d30b2862071440c204008dc624,0x2280c79c61669251038a206126902004768685621e446911190d03c90d242c40a8829406459515217a05a815a051e1d20340f243490b102a20a490308685621e44691119,0x111209561148442111632229c083029488522488a7064596861a19186a11184591128451110a013021420c2b28b0a2308ac8a4108ca5a18685891a84599128451110a04c33208882510a482c20a70a1096861a16246a116644a114444250c8ad0314083033209022920b0829c96861a16645111094820518,0x6984a614a4526186451912212429c8ad229488122330d2422c4614485208521114452951846911120050420,0x9227a071061a51648a30e98818408012392a540865a55695245210f428d0b242410cb42ad0a2420c1e851a1648482196855a1448404520,0x12658655195198488bd0cb422d09042810c3428d08c420419013a196845a1208502186851a1188408220,0x6a106865a156854210a2b420d0f082c20cb42a1088821c28415a1068684161065a150844410e10203508343ca0d282a10ca82aa087101086947911a45551454494110a442810f2a34a8b2a20409202214885021e506941650418024,0xad0cb42a10f222c888711255e446914546591564498812a042aa0d2824a0ca82a208d17911a44551a6868a15884a8418109031c,0x16a196855a1508429348f44e40d30b2891422041c3181002571421348f44e40d30b2891022051c3181002571020ad0b0832d0a843c20a8821c38416a1a505421e506541550438908,0x92089e41c61669448e32628808018412d94152149044e3c830b34a2451c4181003082531481241138f20c2cd2891071460400c2094c420]
private theorem gen_ok4 : verifyRange 20 272 gen_gt 117 gen_s4 = true := by decide +kernel
private def gen_s5 : List Nat := [0x40f10e30d2ca2481871430924410025f2843c889222224a45a41290559116452414e2522d209482ac88b22920a7049881e70831849069652638a922184080127909846946914a4515121449503c610e24c2cd2881470c2491040092c32440f18438930b34a2051c20d24410024b0890a12f10a322881421e4449111154a2488b502140f222940a1029450879112444442c8c222120f482520a30a8516461110907a41290518144150a2c8c222120f482520a300881a46951454485111449503ce1c524b34418a3080d2442040090c32440f3871492cd10628c2024910c1002430891c8a922a942c4222a2882a212884291e885291424474610,0x4455a51094645149448812ac8abca2a4ab4a2928b4b08b0a400956455e515255a514945a58448420,0x28421c80479819a59471240a22638c08092212d8a1850843503c230d38b2892031051c6491040097c40c40f08d30e2ca2480c71851124410025f1c3103c234c38b289203187144491040097c60c40f08d30824e2ca0d31c614449104008ecaaaf4435108b22424861421092acaaa893207a261a49c11651018a20e326902004ce292207a261a49c11651018828e326902004ce212207a269849c11651018e30a226902004ce392207a269849c11651018c38a226902004ce31205915957a21a88488b409103d00d402c80a5264042156455a07a01a804a014a48803241442140f443510a502840a28281e886a214a05081450c20a1084a079871a59449028420638c0801318a1081e61c69651240810a18e302004c62042079a7185944903843062880801318e1081e69c61651240c10e18a202004c63042079a61c41251612218e30a2020047e5457a21a88484908,0x70c69859250e40a206102020784d6e4469111938c2cd18a2481c13c01440c208cc11872234888c9c61668c51240e01e08a20610466e446911190060e40d30b18724a20f1440c2040491077cd40a202400f003400a31a814404801e0068014a34e30b4521c91903ca2014c5103080089c14834e30b4521c91903ca2004c5103081089c0484910d40a202400f003400a29a7185a03923147a209090a206100111828869c61680e48c51e880424288184084460221a782507941a505201440504880a443c00d002400a31125e4469115104f46401283ca0d282900a20282e4469115104f5c88d2223271859a30e49440200a206103d608c1c61668c3925100022881840f5803038c1c69858c51240e78a20610200326515464e18,0x34830b2891c610308100e1426f720b482909a61640e51230870a18408010fb895a25474420,0x30b2882441873450c204009cdc88d2222261651021230e68a1840800cb844c10,0x92281e49c6985943903262881840800bb94a54a4459154560912549140e3c934c2ca1c5204183081001671491245038f24d30b2871081460c2040059c424,0x482348f103440c882220a502214447861a1860911d,0x4142c90cc22310f2234888906258645251e1868611d,0x81e71a60e594490322288184080141ba45a9156611d,0x2281e71a61651240e30a2061020047e84c54a15886421e8c6a31022c4b0d0ac43c88d22232e916a45598485018,0x4a16487a51a94468940f4435108c4324092829c28c04a16487a51a94465d18d462298a4222c2547a35a8d4535213060908a243d08d4222281e7166086905123a228c18408014190204845121e846a1111,0xf4a352aa4a892c3424c18856211487851a144851020490310ac42290f08342090820c012152144856958215085084448424,0x46451552a4d148f39028c34b2052441c60400c20a4c5284d148f39028c34b2042451c60400c20a4c428,0x45014f38c34b2882471840c24d20400a5c8d0a2c3c88b2222a1a952a54494825468479140f14830738d28b1091934830810024f1071140520f38c1cd28b0c9184093481002470c71140520f38c1cd28b0891840d34810024708708c8a2cbc42908c284685161e4459111554a2c88b502340f222b408b029c4685161e445911150123088b103d20b482942a140918445881e905a414a05205428123088b103d20b482940240521e4556858845911191851510b442348f442b488b224a6a04841e4456811a045814e28c2908a2c3c88b2222a44951a110879451d1090814,0x15a1048418f1c030b34e289042203185113491402970810f1c034b30e289045204183093491402971410f1c034b30e289044205183093491402971010f1c034c2c83892811851030934914023b2010ad08242026885681e886a211a044814a2c424408243d00d402d00a70c906885681e886a211a04481490400ad082420278e61671a51218040408c2888a014d860078e61671a51210040608c2888a014d840078e69671851228040808c1848a014d8a0078e69671851220040a08c1848a014d880078e6987164144803022881848a01459000e946a511d3cd30e2c72892014060051030828f0471d28d4a23a79a61c58e51240080c08a2061051ee946a511d0070f38d30720b24a1904451030810028b74a35288e9e698710396494302800288184143823879a61c40e59250c02008a2061050e00e3845a1158412118704208403c20d082900ca02280a70211e946a51020594149010bd28d4a23a78c69870e4165120802881848a013f823878c69870e4165120022881848a013f8038e246891484464280f083420a403280a52341e946a51650514c68f4a35288e9030e24689148446481c4aa2040b2828479c31881a5943924061262889220800bb86809544081650504f38630d2ca1c940220314449104009ec2403ce18d30b2872501481030924410027b1500f38634c2ca1c94042050c249104009ec440682b20ab28284e0d6835660484b402423a08c822329407a11a8452010805392a88103c22d08aca0a084816a04301e806a014a2d00340a242410f083420a2a0304847411904464420b283d00d402080a508410495211e106841461920420b283d00d402080a486812105211e106841450d2a908e8232088c9030655474f38d30b2872462051030810015b1870f1c,0x68c61651240e28818408079c14fb851a14464d30b2862481473840c2040087c51870a34288c9a61651231039c2881840800d9864d18,0x1222a40c102480f123448a50201e886a2188864414805384481222a40c102480f123448a48521e916a458915241212b428d0b223c88d2220888904218246451e596965494475120,0x2079c69061651230e2a22061020054e5245111e19686521,0x2b428d0f222c888938858245091221440ad0a343c88b222221244881e906241490539510ad22348f443110a4424a8945251a1048410847841610538692914711f56851a1e445911114890810,0x6604941e606981420528cc08b02428f3034c0a1029c22416516604941e606981420538d481283cc0d302cc0a519812507981a6050814e4d20448f3034c0a1029c2241c90e946a51694454cc09283cc0d302840a50945e616985661444b00f423508b423280a719812507981a60508149484041474a3528b4a22a58459812507981a6050814a74a3528b4a22a38a25616947a51a94459310f30b4c2b30a2420a16916607981a6050814972834a0b2823ae1058414107a51a945a514a4ac2d28f4a35288a9695e61698566144441c2c5059a2a2611f1cd151308fac82aa0c123ca0d2829438734544cf9a2a25164fc52596454911247491924485114,0x3911a44429c88d222140042085e4469110a1421d18b463518c462898a4a234e8c6a3168c623142052411e4c60c082a4a892c122848908491e906a4122062414905390d2f443510b442d48c44291092984121062510847841a10538692914811f0846085e446911094890220,0xcc0a323cc0a302220a729116446111e445111154922248a223c48d122c48851c655445111e21592121285080a91e31bf66851a124879a1a6852411e202a470e6fe9a14684921e6859a1494465214,0x2a22888b2c234821551144459611a0461042aa22888b2c23400c2931e4c593184c5251225262c98b103c98c262920930640a4c593192079318205241264c80c18,0x6a1168552144840923d000e35130b289203047193085102bf0c003508b42a90a2420291e80071a89859449010238c98628815fa8856214042005422d08ad03d08c422908a72a116847a114e2d30b40c4229c41348d24cfcf429d0c243bd0af4292891209892606a1168552144840523d038d30044b2812480c71821440aec30048f40e34c0112ca0492021c60c5102bb080010049044e34f30b2850092041c6043082b71401241138d3cc2ca1002481471810c20adc4000922460b1024a0c123ca0a72a31e8c5a3188c525121205984246fe1a14486311a04481148478111e4880c00,0x52449018247881a20538a92a4a3c9ad26b41a911c981495a41e906a4189049504af10b4428d1525e516945a114846240b42a90f3234c8d1223441205a16447911a44468cb092c323088a3cb0d2c22308102301685911e44691119184a45168fd96125864611184441e586961060061224,0xa5859215e479211a52c2c90af23c908d0030e4c693164c613144c4251221c4984267fd31192460914244611124c80c18,0xa4b048a1224c9696a216885a91e8862214884a8694996793f5a86085e446911164ca05244d240e3513c930b0ca2050871840400b2c3244d240e3513c930b08a2050c71840400b2c224,0x3222888f223488c222447194611e216885a48498b201e42651687d02cf2133be51869099df659616545949255087965a59479320,0x1685021020b4281081040016850210248f38a40d01130b0432480931c61440b4c30048f38a40d01130b0422480d31c61440b4c2000401240e29134f30b1402442014c7183082cf1401240e29134f30b1002452014c7183082cf1001240f29134e30b1c02462014c5103082cf1c01240f29134e30b1802472014c5103082cf18002d0a043ca0d283220831200294903ce44d28c2c9048007185103082c704a1240f39134a30b2402011c61440c20b1c02849140e34f28c2c5244207183081002c314a1245038d3ca30b1091481c60c20400b0c42849140f34e28c2c7246205103081002c31ca124503cd38a30b1891c81440c20400b0c628,0x2078c71a59851048e28818492208016bb911a44465038d3c62cc2882411d1005103082b30461c88d2223281c69e31661441200e882288184159b911a44464018]
private theorem gen_ok5 : verifyRange 20 272 gen_gt 152 gen_s5 = true := by decide +kernel
private def gen_s6 : List Nat := [0x2079c69859449038c28818408016d85a14685121108408b408d03d10d44291084429c48842215a046814e41301000b428d0a24221080a068c41e71661418048e102922288157860081a31079c5985040123860a488a2055e1002070c41e69661428048e2029221841578a0081c31079a59850801238a0a48861055e2003911a44465038d3c818b30a1c9051005103082a70461038d3c818b30a1c9011045103082a70061c22d08a4281c69e41661430e48200a206105560902071a79059850c392002288184155804038c1a016507a01a8051014a3283d00d402880a50c9016969256507a01a805a014a3d20d289223c88d2228a4885941e806a0144052814434a2488f223488a298410245881e906a414a404b0d0b442308f4435109280881a040916207a41a90528b08a343b08cc224a45448416507a01a8051014a24228a81220884917911a44465088a103220b2a3d08d4229402461116207a41a90515c8ad22b108b2223a9515845e886a21251c60818,0x1228b023a08c822a088f341190454111e4871a08c822a0890a1219146211d046411504478020,0x5646481e64699166451904882222c0d103cc0d302cc0a50c885646481e646991664514c40f38d1c828b2514851030810060b8cc447223488b2223a89458412106441e946a51694528ac8c9032a0f3234c8b3228a6257985a615985191871d22d48ad2290a24151056018805101e906a416905382c0c483cc0d302cc0a2a2118305841e446911644528c44732b4cab32a32e446911644474620,0x229145903fe1919244641e5049414e2291271647d86560969914945951e6442511d,0x20421088d1044a20d1be342b10acb088c2290ad0bc22d08a0c08c102108446513ce4082cc3492860074811440c20bac01845038f20b30d24a1831d2085101002eb0c61140e3c82cc3492860874831440400bac2184503ce20b30d24a1851d2103081002eb1461140f3882cc3492861074850c20400bac4182089261657d511e64699121,0x8a079c68e59461242430a206102005c6d1864615184751a8c4a2220eea33a8aea294d11644551140401c,0x8b0c8a2c08e823208a8223c9287411904541121,0x1283cc0d302cc0a508852507981a6059814a1920b28caa24a0f3034c0b3029c6240941e6069816605292829283cc0d302cc0a726902247981a6059814e1920d486a43290aa420a8912290e946a516944744a0f3034c0b30294d516545551499148128bcc2d30acc28c9601e846a1168465014e308a4a0f3034c0b3029290c0c38e946a51694474b089283cc0d302cc0a52951e886a216884891482c224a0f3034c0b30292e946a5169447491c4b22ac0f3034c0b3029c8346601e606981660528d4c74a3528b4a23a84445818807981a6059814a730b4c2b30a3230e3941a505941254c83280f2834a0b282b00a715818907981a6059814974a3528b4a23a3121638581479ac2cb0aac2932638d51654555149921c6cc3330acc23109112382cc1d128dfcc23a08c822a088ca561458478ca8eec33b0aec24448e26211085841d0864215085249181660e8946fe611d04641150446511c,0x74a3528b4a3128933a51a945a51894498a2474a3528b4a24ca117841a1058412a2090c242a0b128930191a2474119045411222891324,0xe40234c2cf0ce2814c02481c61444910bfc10c06a011a61678671402609240e30a224885fe0d003103c230b34e2831442481c64910400b5c50c40f08c2cd38a0c4149207192441002d7103103c234b30e2831c62481444910400b5c70c40f08d2cc38a0c61c9205112441002d7183103c234c2ce2832481c61444910400b5c90c40f08d30b38a0c8247185112441002d720301281a61678471408688049038c28817d82100940d30b3c238a0034412481c61440bec120041841e806a016805290a8b083d00d402d00a704904947a01a805a01610538f4822cbac0cb02ac0872090e846a11684514910b083d00d402d00a518459487a05a815a05050511d08d422d08a292116107a01a805a014e0c23d08d422d08a29845e816a056814040446c23300f423508b4229404446016407a01a805a014e0121320f403500b4029ce846a116845a014a3d30f487423508b4228a7a069858689c1140a449038c288005ee0a21e81a6161a270450091240e30a20217b8088e996a65699434f40d30b0c238a4412481c6144002f30430f40d30b0c238a4402481c6144042f30030f443083d00d402d00a534c193054c14604382483083d00d402d00a48245028f4be020c2029ce9141058016a456915105121131522820b002f48ad22a20a3c3a62a450416005e915a4544146864c348a082c00bd22d48a88293129869141058017a45a915105222130c20f403500b4029240c76b19ac56b1026983260a9828c08684907a41140e808b08294da066815a051810d41208a81a61679c12250218049038c288177828881a61679c12250018249038c2881778088822025034c2cf08e2830402481c61440b9c10840d30b3c238a0c0049207185102e70020308,0xc1c62ca2481440c204038d40f0c0cc1ca2462c804d00e1440c240f0b7c13430728918b2003413851030903c2df00d0c1cb2462880cd08e14404040f0b7c3343072c918a2023433851010103c2df08d0c1cb28624814d10e0c204040f0b7c5343072ca1892043453830810103c2df10d03a60c51239640201e28818471a14f82381d3062892c81c004510308e3426f0070c18b24a2070c214404038d09bc31c3062c92881c20c510100e3426f0870c18b2892071440c204038d09bc51c3062ca2481c414308100e3426f1070c18b2891c83c510308100e341c70e98381930a2462c804700d1440c20a8c1180c9851241600c08e28818413b803061649050630438a202004ee18c1859241410c18e28808013b843061651048a308386102004ee28c1859441220c28e18408013b883061651231039a288184080105864c2892c62070401440c2078c11830a24b1881c0045103081e30060c2c92862070c2144040078c31830b24a1881c20c5101001e30860c2ca2462071440c2040078c51830b2891881c4143081001e31060718,0x10c40862071405f,0x818408a58c40e51209385400c408114918a207034c9140040c20452061ca240d320500103081147188289034c714,0x40c20461481ca24c2c3070040c214118e3481ca24c2c1cb0c8018420a08c59a6103944832e58c0020418a08c51a4903985832e50c0020418a08c49a5103985832e48c0020610a08c41a3944985832e40c0020610a08c39a4144985832e38c054014]
private theorem gen_ok6 : verifyRange 20 272 gen_gt 183 gen_s6 = true := by decide +kernel

private theorem gen_all {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 272) (hN : Fintype.card V ≤ 20) :
    ∀ eid < 197, ∀ gb, gen_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False := by
  have h0 : ∀ eid < 0, ∀ gb, gen_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False :=
    fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := verifyRange_sound ctx hN 0 gen_s0 h0 gen_ok0
  have h2 := verifyRange_sound ctx hN 31 gen_s1 h1 gen_ok1
  have h3 := verifyRange_sound ctx hN 57 gen_s2 h2 gen_ok2
  have h4 := verifyRange_sound ctx hN 83 gen_s3 h3 gen_ok3
  have h5 := verifyRange_sound ctx hN 117 gen_s4 h4 gen_ok4
  have h6 := verifyRange_sound ctx hN 152 gen_s5 h5 gen_ok5
  have h7 := verifyRange_sound ctx hN 183 gen_s6 h6 gen_ok6
  exact h7

private def tf_gt : RT := open RT in
(n (n (n (n (n (l 0x1344f3933502cc2d228d28c29324e24b25321020f2111cc1cd18e14f1100d109205200005d4) (l 0x152d42d63d03d639339635235135631531430e2cf28b2912502522102111d21931531140d40950550008657) e e) (n (l 0x154d549645641539635430e30d3162d52cf2cf28d29024e25120f2101d11921521130d30940540000697) e e e) (n (l 0x1651245341539634e35630f3132d22cf2d629129028c24d2092101ce1d118f1921531140d409505500006d7) e e e) (n (l 0x1449441435130e3132ce2cd2d428f28c28f2502092111cd1cf18e1901511120d20930530000615) e e e)) (n (n (l 0x1325549545039334f35430f3152ce2cc2d529028d28e2512092121cf1d01911521130d30940540004656) (l 0x1225641639238f3963533513563153143102cf2d128f2902512121d21931531140d40950550004617) e e) (n (l 0x113d138c2d129028b29124d24c24d20b20c1cd18e14e10f0cf09005000004d2) e e e) (n (l 0xe29025121114e15110e1100500123d23523103122d12ce2cc28d24d20a20e1c91ce18f14f1100d00910510024513) e e e) (n (l 0x1345340d3132d22cc2d328f28e28e24c24e20d20f1cd1cf1901501110d10920520000594) e e e)) (n (n (l 0x134133ce30d3112cd2d328e28b29325224c24f20d20e1cf1901501110d10920520000594) e e e) (n (l 0x154953d539039435335531130d30f2d028b29124e24f2101d11921521130d309405400005d6) e e e) (n (l 0x1651138f39635535631230f3162d32d02d028d29024f25320e2121d11d11921531140d40950550000697) e e e) (n (l 0xf24914f10c1091090c90903903502d028f28c28b24c20920b1cc18d14d10e0ce08f04f001c451) e e e)) (n (n (l 0x164563d639435235531030e3162d32cd2d328e29024f25220f2111d01d11921531140d40950550000697) e e e) (n (l 0x112901123923523103122d12cf2cc28d24d20e1c81ce18918f14a14f1100d00910510008553) e e e) (n (l 0x153d13d63953963513503553133103152d42d22cf29224a25020e2111d21931531140d40960560000697) e e e) (n (l 0x1129020a1ca18a14a1123d23923103122d12cd2cc28d24a24d20e1ce18f14f1100d009105100184d3) e e e))) (n (n (n (l 0x144944553d539035330e30d3142cf2cd2d529429028e24f2101d11911521120d30930550000616) (l 0x1321221020f21315215014f14d15311211010f10d11445438e35431030f3142d32d22cf28d29024d24e20f1d01911511120d20930530038595) e e) (n (l 0x164964533d638f39535435631030d3102ce2d028f2912512121d21931531140d40950550000617) e e e) (n (l 0x1619318f1954564123d039534e35531430f3162d52d32cf28d29324e2522112101d11921531140d4096056000c697) e e e) (n (l 0x144d449434f30e3102ce2cd2d429128c28f24d25121020e1cf1901511120d209305300005d5) e e e)) (n (n (l 0x154d53953513543103122d02ce2d528f28c28f24d24f20e2121d11d01911521130d30940540000656) (l 0x81481080c808800d30d2cd28d2492081c918a14a10b0cb08c04c001434e) e e) (n (l 0x1541539334f3523113152cf2cc2d529428d29124e25220e2131d01cf1901511120d30940540000656) e e e) (n (l 0x164913d639039635335431030f3162d52d12cd28e24a25220f2131d01d11921531140d40950550000697) e e e) (n (l 0x144943d439534e3543113152d32cc2d529028f29024d25521120e1cf1901511120d20930530000656) e e e)) (n (n (l 0x153d03d139235130d3132d02d529328c29525424b25521220e20e1cd1cf1901511120d30940540000696) e e e) (n (l 0x123523122d12ce2d229028f28c24c20d1c81cd18918f14e15010e10f0d00910510000593) e e e) (n (l 0x152164903d339635134f35631430e3162d52d02cf28e2912502512121d21931531140d40950550004657) e e e) (n (l 0x155154d034e35030f3152cf2ce2d529229128e24c25120d2121cf1d01911521130d30940540000656) e e e)) (n (n (l 0x1649645038f39434f3553133162ce2cc2d629028d29124f2532122101d11921531140d40950550000697) e e e) (n (l 0x1439434f3543113103142d32d22cd28e24a24f20e2101cf1d01911511120d209305300005d5) e e e) (n (l 0x142d32d12d541539139535234f35531431330f2d028b28f24e2502111d11921521130d3094054000c5d6) e e e) (n (l 0x1539039534f35131030f3152d32d12d529429228d25220920f1ce1d01911521130d30940540000656) e e e))) (n (n (n (l 0x1349344e34f30e3102cf2d328d28b29325024c24d2081ce18f1501110d10920520000594) (l 0x152d42d32d22cf2d51d41d31d21d11cf1d641639438f3963533523563153113102d128b29224f25320f2101d11921531140d4095055002c657) e e) (n (l 0xd28b2964964534163d639039535434f34e30f2cc2d029124a2512121d21931531140d40950550008617) e e e) (n (l 0x164d13d039434e35630f30d3162d22d02d629529129024f25220e2111d21931531140d40950550000697) e e e) (n (l 0x1449445434f30e3132cf2cd2d429028c28e24d25020e20f1d01911511120d209305300005d5) e e e)) (n (n (l 0x1549545039334f35430f3152ce2cc2d529028d29124e24f2101d11921521130d30940540000616) e e e) (n (l 0x1545539334f3523103152d02cd2d529428c28f24e25220e2111cf1d01911521130d30940540000656) e e e) (n (l 0x164d14143d638f39635035631531230d2ce28b29024f2522112111d21931531140d40950550000657) e e e) (n (l 0x1549545541039330d3142d12cd2d528f28c28f24d24f20e2121ce1d01911521130d30940540000656) e e e)) (n (n (l 0x154533d039535530e3122d02cd2d529428f28f24d25220c2111ce1d01911521130d30940540000656) e e e) (n (l 0x1339335331230f3132d12d02cd28d24e20920e1ca1cf19014615110f1100d109205200005d4) e e e) (n (l 0x1444f39535034e35431230e3142d02cf2d529429328f2502111d11921521130d30950550000616) e e e) (n (l 0x164d64903d439635134e35631530f30f2ce2d12902902512121d21931531140d40950550000617) e e e)) (n (n (l 0x111511154954133d539534f35431130e30d2ce28b28f2502092111d01d11921521130d30940540008616) e e e) (n (l 0x1344f3903533132d22cf28d28c29325024e24b20c1c81ce18d18f1501110d109205200005d4) e e e) (n (l 0xf24e24f20e20f14e14f10e1103503102d028f28e28b24c20920b1cc18d14d10e0ce08f04f0020451) e e e) (n (l 0x143d438e3543113103142d32d22cf28d29024d24e20f1d01911511120d20930530000595) e e e))) (n (n (n (l 0x134533d33122cd2d028d28c29324e24b24e20c20f1cd1d018e18f1501110d109205200005d4) (l 0x142d32d12d415315115014f14b15411311111010f10b11549539039535334f35531431130e2cf28b29125024f2101d11921521130d3094054003c5d6) e e) (n (l 0xd30d2cd28d2492091ca18718814a10b0cb08c04c000038e) e e e) (n (l 0xf29225214f15210f11104e05100e01341334e3533113132d22cf2cc28d24a24f20e20e1cf1901501110d10920520028554) e e e) (n (l 0x91914113d130e31128d28b28b24d20920e1cb1cc18d14e10f0cf09005000044d2) e e e)) (n (n (l 0x122912534133d139235330d3132ce2cb28c24a24e20d20f1cf1901501110d10920520008554) e e e) (n (l 0x122491543d43943503533113142d22cc2ce29024a25220d2111cf1ce18f1501110d209305300085d5) e e e) (n (l 0x132922932522543d435035431130e3142d32d22ce28d28f24e24f2101d01911511120d20930530010595) e e e) (n (l 0x151941901964d64963d139435035531030f3162d12cd2d228e29324e24f2101d11921531140d4095055000c657) e e e)) (n (n (l 0x131964524503d639635334e3142cf2cc2d329228c29625525024f20d2101ce1d11921531140d409505500046d7) e e e) (n (l 0x143d33943503543123113152d42ce2cd28f24a25120e2101cf1d21901951511521130d30950550000696) e e e) (n (l 0x131d21d319219441434f35431130e3142d32d22ce28d28f24e24f2101d01911511120d20930530010595) e e e) (n (l 0x130144944533d534e35431030e3152d42cf2d028d28f24e2502111d11921521130d30950550004616) e e e)) (n (n (l 0x112521544143d139435430e3132d22cd2cc28d24a25120f2121d01ce18f1501110d209305300085d5) e e e) (n (l 0xb1103d031028b29024e24d24a20c1c81cd18b18e14b14c10d0ce08f04f00044d1) e e e) (n (l 0x165164963d339039535135131030f3162ce2cd2d229324a24f2101d11921531140d40950550000657) e e e) (n (l 0x132922912902910d00d10900910500510100143d439435135035431331230e2cf28b28e24f2101d01911511120d20930530030555) e e e)))) (n (n (n (n (l 0x165534913d03d639435030d3112ce2cc2d629228d29625425324e20f1d01911521130d40950550000697) (l 0x1519419319219118f19641039635534f3563123113162d42d32d128e29224e25320f2141cf1d01911521130d40950550018697) e e) (n (l 0x154d54964564153d639635535430f30e30d2ce28b29024f2502111d11921521130d30940540000657) e e e) (n (l 0x151121165124514123d539634e35630f3162d32d02cc28d24a25020f2131ce1d11921531140d40950550008697) e e e) (n (l 0x164d64563d239435035030e3152cf2cc2d628e28d29224f2512102111d21931531140d40950550000697) e e e)) (n (n (l 0x144543d435230e3132ce2cd2d429028c29024d24f20e20f1d01911511120d209305300005d5) (l 0x153143133123112930d20d30920930520530120164163d13d639339239635535434f3102cc2d02912512121d21931531140d409505500345d7) e e) (n (l 0x154d54103953523113142d12cd2d528f28c28f24d24f20e2121ce1d01911521130d30940540000656) e e e) (n (l 0x164cf39435034e35631130e3162d02cf2d629529229224f2512102111d21931531140d40950550000697) e e e) (n (l 0x144d44913d03d438e3502cc2d429128c28d24b24d20c20e1cf1901511120d209305300005d5) e e e)) (n (n (l 0x165164d03d539134f34e35631030e3162d22cf2d129224a2502111d21931531140d40950550000657) e e e) (n (l 0xf04f0090113913512cf2d129028c28c24b24c20d1cd18e14e10f0cf090050000c492) e e e) (n (l 0x1549039535335531430e3152d12cf2cf28d28f24e2512102101d11921521130d30940540000616) e e e) (n (l 0x1245240d2cc2d228e28c29224f24d24e20b20f1cc1cd18e14f1100d00910510000553) e e e)) (n (n (l 0x144113d43543132ce2cc2d429228f29224c24e20d2111cd1d018e18f1501110d20930530000615) e e e) (n (l 0xf14f0ce0d03503102d028f28e28b24b20c1c81cc18918d14e10510d0ce08f04f000c4d1) e e e) (n (l 0x1321221441538f39535435431130f3142d32d22cf28d29024e2502111d11921521130d30950550008616) e e e) (n (l 0x1535035131030e3152cf2ce2d529429129525325224e20d2121cf1d318f1901511120d30940540000696) e e e))) (n (n (n (l 0xe34e30e24e20b20a20a1c91cb18918a14b10c0cc08d04d000040f) (l 0x153d535134e3553133103152d42d22cf28e29024e25221120f1d01911521130d30940540000616) e e) (n (l 0x151941964563d639535435331230e3162d02cd2d028e29224f25320f2111d01d11921531140d40950550008697) e e e) (n (l 0x154d138f3953503553143152d22cf2cc28d24a25020e2101cf1d21911911521130d30940540000656) e e e) (n (l 0x144d448e34f30d3102cf2d428e28b29425124c25120d2101ce1cf1901511120d20930530000615) e e e)) (n (n (l 0x1445441435230f3132cf2cd2d428e28c28e24d25020e20f1d01911511120d209305300005d5) (l 0xc10b10a0c90c8087086045044003002001000030d) e e) (n (l 0x1345335331230f2ce2d329028b29024c24e20d20f1cd1ce18f1501110d10920520000594) e e e) (n (l 0x1448f39434e3543103142d32d12cc28d24a25020e2111cf1cf1901511120d209305300005d5) e e e) (n (l 0x1425324e2541131154554153d334e35430f30e3152d22cd2d029224a25120e20f1d01911521130d30940540014616) e e e)) (n (n (l 0x133d334e3112d02d328e28b29325224c24f20c2101cd1d118d18e14f1100d109205200005d4) e e e) (n (l 0x1219115339335331030f3132d22d12cd28d24e20920e1ca1cf19014615110f1100d109205200085d4) e e e) (n (l 0x132922110d109105101441435135431230e3142d32cf2ce28d28f24e24f2101d01911511120d20930530018595) e e e) (n (l 0x1655651245139234f35630f30e3162d32d02d029324a24e20d2101cf1d11921531140d40950550000697) e e e)) (n (n (l 0x1549541339534e3543113152cf2cc2cf28d28f24e2512102101d11921521130d30940540000616) e e e) (n (l 0x1341338f39535434f3543133113152d32d22ce29024a25020f2111d11921521140d40950550000656) e e e) (n (l 0x132d22d329229325224a25321220a2111d11910d00d10900910500510100143d439039435135431331230d2ce28b28f24f2101d01911511120d20930530050555) e e e) (n (l 0x132522543d438e3543113103142d32d22cf28d29024d24e20f1d01911511120d20930530008595) e e e))) (n (n (n (l 0x144143543113132ce2d228e28d29424f24b24f20c20f1cd1d018e1921511501110d20930530000655) (l 0x151d41d31d11d01cf1d519419319119018f19649639338f3963513503563153143102cf2d128f2902512121d21931531140d40950550030617) e e) (n (l 0xc20a2131521531121144543d439435035331230e30d2ce28b28f25020920f1d01911511120d20930530018595) e e e) (n (l 0x1420f2154933d538f39535435531131030d2ce28b2902512092101cf1d11921521130d30940540008616) e e e) (n (l 0x1425224f25415214f1554d541539234f35430f30e3152d12cd2d029124a25220e20f1d01911521130d30940540018616) e e e)) (n (n (l 0x154d549039134f35430f3152ce2cc2d529028d29124e24f2101d11921521130d30940540000616) e e e) (n (l 0xd2533d33933113122cd2d329028b29024c24e20d20f1cd1ce18f1501110d10920520004594) e e e) (n (l 0x154933d538f39535035531431130d2ce28b2902512092101cf1d11921521130d30940540000616) e e e) (n (l 0x1549545541334e35431030e3152cf2cd2cf29124a24f20e2101d11921521130d30940540000616) e e e)) (n (n (l 0x124123523122d12cf28e28c28b24c20920e1cd1cf18d18e14f1100d00910510000553) e e e) (n (l 0x1345340f34f30e3132d22cd2d429328e2902502111c81d118918e14d15210c1140cf0d20940540000695) e e e) (n (l 0x1139235034e35631530e3162d02cf2d629229129625425325320f2141cf1d01911521140d309505500006d7) e e e) (n (l 0x1345341331230d3132cf2ce2cd28e24a24f20d20e1cf1901501110d10920520000554) e e e)) (n (n (l 0x154153ce3523113142d32d528d28c29524e24b24f20d2111ce1d218f1931501541101110d209305400006d6) e e e) (n (l 0x144903d139430f2ce2cc2d429328d29425125024d20c2121cd1ce18f1511100d20930530000615) e e e) (n (l 0x1449445439335030f30f2cd2d028e28b29424d24c24e20f1d01911511120d209305300005d5) e e e) (n (l 0x134133cf39535434e3543133113152d32d22d028e28f2502111d11921521140d40950550000616) e e e))) (n (n (n (l 0x144543cf35030d3122ce2d328e29424c24b25421020a2111ce1d218d18f1501110d20930530000655) (l 0x142932922902941d31d21d01cf1d419319219018f19545538f3953523503553143133102cf2ce28f2502111d11921521130d30940540038596) e e) (n (l 0xc2cc28c24c2081c918718814910a0ca08b04b000034d) e e e) (n (l 0x1024e20d1871900ce0d008e08d04d0113d13112cd2d129028e28b24c20920e1cd1cc18d14e10f0cf09005000284d2) e e e) (n (l 0x1349344d30e2cc2d328f28d29325024e24e20d20f1cb1d018c18f1501110d109205200005d4) e e e)) (n (n (l 0xf38f34f28b28f24c24920a1c81cc18b18b14c10d0cd08e04e0000450) e e e) (n (l 0x1445439435235330f3142d02cc2d028d28f24e24e20f1d01911511120d20930530000595) e e e) (n (l 0x151165103d234e35631130e3162d32cf2d629529028f24e25120d2131d01d21911921531140d409505500046d7) e e e) (n (l 0x152942902951941901964d64563d439039535034f35631230e3112d228b28f2502111d21931531140d40950550018617) e e e)) (n (n (l 0x123d23922d028c28b29225124d24d20b20e1cc1cf18c19014d14e10f0d00910510000593) e e e) (n (l 0x131d54153d339535234e35531431130f2cf29024a25020b2111d218719114e1521130d30940540004656) e e e) (n (l 0x1329445439239435334f3553143103102d528b28f24e25520f2101d11911521120d30930550004616) e e e) (n (l 0x132d549545339535034e35531430f30f2d028b28f24e2502111d11921521130d309405400045d6) e e e)) (n (n (l 0xf14f1134133933533113122cf2cd2cc28d24a24f20e20e1cf1901501110d10920520008554) e e e) (n (l 0x1344d3102cf2ce2d328e28c29324f24d2532122102111cc1cd18e14f1100d109205200005d4) e e e) (n (l 0xd08c08a0903d03902cb29024d24c24c20a20d1ca1cb18c14d10e0ce08f04f000c491) e e e) (n (l 0x1534e35531130f3152d42d02d529329228f24d25020f2121ce1d318e1911501511120d30940540000696) e e e)))) (n (n (n (n (l 0x165113d239335530e30d3162d02cd2d629128e29625224f25020f2131d01d11921531140d409505500006d7) (l 0x152d32d22cf2d51d41d31d21d11cb1d64103d639439635335235631531130e2d128b29224f25320f2101d11921531140d40950550028657) e e) (n (l 0x154d54964564143d538f39635534d30e2cc2d628f2902502111d11921521130d30940540000617) e e e) (n (l 0x1245230d3122ce2d229028f28b24c20920f1cd1d018e18d14e10f0d00910510000553) e e e) (n (l 0x114113cd30c2d128d29124e24b24a20b1c81ce18c18d14e10f0cf0900500000512) e e e)) (n (n (l 0x134133d33533112ce2cc2d228e28d28c24d20920f1ce1cf1901501110d10920520000594) (l 0x1531431331525425325225024c25521421321221020c2164563d23d639339039635535434f3102cc2d02912512121d21931531140d4095055003c5d7) e e) (n (l 0x1549545539335035431030e3152cf2cd2cf29124a24f20e2101d11921521130d30940540000616) e e e) (n (l 0x1348e35330d3132cf2d329129028b24c20920f1cd1d018e19114e14f1100d109205200005d4) e e e) (n (l 0x144944543cf30d3132ce2cd2d429028e28e24c25020d20f1d01911511120d209305300005d5) e e e)) (n (n (l 0x134133ce3513132ce2cc2d329228d28d24c24e20f1cf1901501110d10920520000554) e e e) (n (l 0xe1cf34f30f28f24e24b24b20a20a1cb18c14c10d0cd08e04e0004410) e e e) (n (l 0x140120164d03d439635134e35631230f3162d52d02d129224a25020e2111cf1d21931531140d40950550008697) e e e) (n (l 0x144d448f38e3503142cf2cc2d429128d28d24c25121020e1cf1901511120d209305300005d5) e e e)) (n (n (l 0xd2523d23923122d02d128d28c28b24c20920e1cd1cf18d18e14f1100d00910510004553) e e e) (n (l 0x131d21d439434f3543113103142d32d22cd28e24a24f20e2101cf1d01911511120d209305300085d5) e e e) (n (l 0x1540f39034e3553113152d22cf2d529429328f24c25220d2111ce1d01911521130d30940540000656) e e e) (n (l 0xf39135034e35631330e3162d02cf2d629529129625425225220f2141d31d01911521130d409505500006d7) e e e))) (n (n (n (l 0x155154cf39035130f3122ce2cd2d528d28c29525024e25221120f1d01911521130d30940540000656) (l 0x1541539138f3953533523563153143102cf2d229129624f2502111d21931531140d40960560000657) e e) (n (l 0x151541551141164d64163d639235134e35531430f30e2cf28b2912502522102111d21931531140d40950550010657) e e e) (n (l 0xf15448f39434e3543133142d12d02cc28d24a25020e2111cf1cf1901511120d209305300045d5) e e e) (n (l 0x165164d138f39234f3553113162cd2cc2d629028e29024f2522102111d21931531140d40950550000697) e e e)) (n (n (l 0x1449445435330f3102cf2cd2d428e28c28e24d25020e20f1d01911511120d209305300005d5) e e e) (n (l 0x154533d13953523503122ce2cc2d529328c29525424f25020e1cd1d018f1881511120d30940540000696) e e e) (n (l 0x1345334e3533103132d22cf2cc28d24a24e20f1c81d018e18f1501110d10920520000594) e e e) (n (l 0x151d31d65164524163d334e35530f30e3162d02cd2d128e29325224f2101d11921531140d40950550008657) e e e)) (n (n (l 0x123923122d028f28b29225124d24d20b20f1cc1d018c18e14d14e1100cf0910510000593) e e e) (n (l 0x133d338d3112cc2d329228d29325125024e20e1cf18718f14815010c1100cd0d208b0910520000654) e e e) (n (l 0x154cf39035531230d3152d12ce2d529428f28e24d25120f2121d01d01911521130d30940540000656) e e e) (n (l 0x1228f25345341330e30d3132d22cf2cd28e24a24f20d20e1cf1901501110d10920520008554) e e e)) (n (n (l 0x154553d539535331030d3142d22ce2cd28e24a25020f2121cf1d11901911521130d30940540000656) e e e) (n (l 0x143d439039435235135531431330e2cf28b29024f2552102111d11921521130d30950550000616) e e e) (n (l 0x1129029125024f2111d01d119018f0cf08f04f01239235230f3122d12d02cc28d24a24d20e1ce18f14f1100d009105100344d3) e e e) (n (l 0x1221545639038f39535234f3553133103162d52d42d128f2902512121d21931531140d40960560004657) e e e))) (n (n (n (l 0x154503d535230e3132ce2cd2d529028c29525424f25020d2111ce1d218f1911521130d30940540000696) (l 0x140d20d10d00cf0ce0d409209109008f08e0954d535134e35531030f3152d42d22cf28e29024e25221120f1d01911521130d30940540030616) e e) (n (l 0xf0cf0890903503102ce2d028f28a24b20920c1cc18d14d10e0ce08f04f000c451) e e e) (n (l 0xf2964523d439635335631030e3162d52cf2d028d28f24e2512102131d21d11921531140d40950550004697) e e e) (n (l 0x155154d541138f35130d3122d02d528f28e28f24b24e20d2121cc1d01911521130d30940540000656) e e e)) (n (n (l 0x1128f29651649141338f39534f35631030d3162d12ce2d229324a24f2101d11921531140d40950550008657) e e e) (n (l 0x130154954133d538f39435135631530d3112d02d628e29624f2502111d21921531130d40940560004657) e e e) (n (l 0x1341334e35330f3132d22d12cc28d24a24f20e20e1cf1901501110d10920520000554) e e e) (n (l 0x165164d64113d234e35531030e3162cf2cd2cf28e2922512502111d21931531140d40950550000657) e e e)) (n (n (l 0x1538f3953523512d02d228f28c29325024c25521120c2151d41cb1cf18d19014e1531111120d30940540000716) e e e) (n (l 0x144544123d535230e30d3142d32ce2d529428f2902502111c91d118819314d14f10e1120d309505500006d6) e e e) (n (l 0x152563d03d139235034e35631430e3162d22d12d629529328f2532092101d11921531140d40950550004697) e e e) (n (l 0x144d44903d535030e30d3142d12ce2d529428f29124d24f20e2101d11921521130d30950550000656) e e e)) (n (n (l 0x164163d639535335231130e3162d42cd2d428e29124f25220f2131d01d01911521130d40950550000697) e e e) (n (l 0x164d14123d439635030f30d3162d52ce2d629229128e24d25421320f1d01911521130d40950550000697) e e e) (n (l 0x165164564103d334e3553123122d12ce2d628d28c28f24e25320f2101d11921531140d40950550000697) e e e) (n (l 0x153d13d53903963513503553133123162d52d42ce29224a25020f2111d21931531140d40960560000697) e e e))) (n (n (n (l 0x1445440f39230d3132cd2d428e28b29424f24c25020d2111ce1cf1901511120d20930530000615) (l 0x132d22d12d325225124f2531d21d11cf1cb1d319219118f18b19441439435134f35431331230e2cf28b28e24f2101d01911511120d20930530044555) e e) (n (l 0x114113cc2cd28c29124e24a25120d20b20e1cb1cc18d14e10f0cf0900500000512) e e e) (n (l 0x1024e20d1900ce0d008e08d04d0113d13112cd2d129028e28b24c20920e1cd1cc18d14e10f0cf09005000244d2) e e e) (n (l 0x1349344f34f30e3132d02cd2d429328e28e24d25020c2141cf1d01911511120d20940540000615) e e e)) (n (n (l 0x165564123d139334e30d3102cf2cc2d629128d29625424e25420f2131d21d01911521130d409505500006d7) e e e) (n (l 0x1228a2134133913533123132cf2cd2cd28e24a24f20c20e1cf1901501110d10920520008554) e e e) (n (l 0x1329205201445435235431030e3142d32cf2ce29024a24f20d20f1ce1d01911511120d2093053000c5d5) e e e) (n (l 0xa1ce04a04e00a0124123d234e3522d12cc2cc28e24c24a20d1ce18f14f1100d009105100144d3) e e e)) (n (n (l 0x164d649438f3913503553103162ce2cd2d629128c29224f25320f2101d11921531140d40950550000697) e e e) (n (l 0x164564123d439635334f35631530e3102d029124a25120b20f1ce1d31921921531140d40950550000697) e e e) (n (l 0x1549641539339535134f35631531430f2ce2d129029624f2502111d21921531130d40940560000657) e e e) (n (l 0x164d64903d439635134f35631530e30f2ce2d12902902512121d21931531140d40950550000617) e e e)) (n (n (l 0x1120a2123d239035230d3122d12cb28c24a24d20e1c81ce18f14f1100d00910510008513) e e e) (n (l 0x124122cd2cf28e28d29224e24c25221120f20c1cb1d018c18d14e10f0d00910510000593) e e e) (n (l 0x164964533d639435030f3102cd2d528e28b29624d24c25420e2111cf1d11901931521521130d40950550000717) e e e) (n (l 0x1321439434f3543123113142d32d02cd28e24e20a2101c91d118f19214f1501120d10930530004615) e e e)))) (n (n (n (n (l 0x103d038c2cd29024b24a25020d20c20a1ce18718b14c10d0ce08f04f00004d1) (l 0x1329229128d29319219119018a19315215115014d1543d438e3543123113142d32d02cf29024a25120d2121cd1ce18f1501110d209305300385d5) e e) (n (l 0x164d64903d439535135630f30d3162d02ce2cf28e2912502512121d21931531140d40950550000657) e e e) (n (l 0x134143cf35330d3132d22ce2d429329128e24c25120d2101ce1cf1901511120d20940540000615) e e e) (n (l 0x1345340e34f30e2cc2d329228b29324f24d24d20c20e1cf1901501110d10920520000594) e e e)) (n (n (l 0x154d13903953553103142d22d229128d29524f24b24f20c20f1cd1d318e1901511120d30940540000696) (l 0x132d22d12d02d32922912902932522512502532122112102110d00d10900910500510100143d439435135035431331230e2ce28f24f2101d01911511120d20930530060515) e e) (n (l 0xb1503d039028b29024d24c24c20a20d1cb1cb18c14d10e0ce08f04f0004491) e e e) (n (l 0x164513d639039635335230f3152d02cc2d629429228d24e2092141cf1d31901911521130d409505500006d7) e e e) (n (l 0x1449445439334f30e3142d02cd2cd28c29024f24e20f1d01911511120d20930530000595) e e e)) (n (n (l 0x112524123ce3122d12cc2d228e28d28d24d20c2091ce18f14f1100d00910510004513) e e e) (n (l 0x123122cd2d228f28e29225125024b20c1c81cd18c18f14d15010e1110ce0cf09105000005d3) e e e) (n (l 0x152150930964903d339635134e35631430f3162d52d02cf28e2912502512121d21931531140d4095055000c657) e e e) (n (l 0x124123d22d12cc2d228e28d28d24c24e20c20d1ce18f14f1100d00910510000513) e e e)) (n (n (l 0x154d540f3943523113152ce2cc2d528f28d28e24d25120f2121d01d01911521130d30940540000656) e e e) (n (l 0x133d334e35431030e3132d12d02d429329228d24f20920f1ce1d01911511120d20940540000615) e e e) (n (l 0x1541039535235531130f3152d42d32cf28d28f24e25120e2101d11921521130d30940540000616) e e e) (n (l 0x1639039135034f35631230f3162d42d12d629529328f24e2532122101d11921531140d40950550000697) e e e))) (n (n (n (l 0x1449444f34e35030e3132cf2d428c28b29425024d24e20f1d01911511120d209305300005d5) (l 0x142d32d22d53d539039535235135531431330e2cf28b29125024f2101d11921521130d3094054000c5d6) e e) (n (l 0x102964964563d639335034e35531430f30e2cf28b2912502522102111d21931531140d40950550004657) e e e) (n (l 0x1419548f39335530e30d3152d42cf2d529129029024d25020e2111cf1d11921521130d30940540004656) e e e) (n (l 0x154d549038f34e35430f3152d02cc2d529128d29124e24f2101d11921521130d30940540000616) e e e)) (n (n (l 0x154d53d13923503543103152ce2cc2d529128d28f25220920f1ce1d01911521130d30940540000656) e e e) (n (l 0x134133ce3112cd2d328e28b29325224c25120c20f1cd1d018d18e15010f0d109205200005d4) e e e) (n (l 0x154d03d439534e35530f3152d22d12cc28d24a24f20e2111d01d21901911521130d30940540000656) e e e) (n (l 0x130520530120154554153d234e35330f30e3152d42cd2d028e28f2502111d11921521130d309405400105d6) e e e)) (n (n (l 0x143d43903543122d12cc2d429328d28d24c25120e2121ce1d018f18f1501110d20930530000615) e e e) (n (l 0x100143d43903513103142d22cd2d429329128e24e20f1c81cf18919214c15310d1100d10920530004655) e e e) (n (l 0x1444e35430f30d3142d22ce2d429329029024d24f20e20f1d01911511120d209305300005d5) e e e) (n (l 0x155154cf39035531130d3152d22ce2ce28d29124f25221020f1d01911521130d30940540000616) e e e)) (n (n (l 0x121964563d639435235531330e3162d02cd2d028e29224f25320f2111d01d11921531140d40950550004697) e e e) (n (l 0xf14e14f10e1103503102d028f28e28b24b20c1c81cc18918d14d10e0ce08f04f0010491) e e e) (n (l 0xf24e24f20e20718f14e14f10e1103503102d028f28e28b24c20920b1cc18d14d10e0ce08f04f0024451) e e e) (n (l 0x1341338e35430f30d3132d12cf2d429329229024d24e20f1d01911511120d209405400005d5) e e e))) (n (n (n (l 0x134133d33112cd2d228d28c29324e24b24e20c20f1cd1d018e18f1501110d109205200005d4) (l 0x1511411211111010f1164d639038f3963543513563153123112cf2d229028f2502111d21931531140d40950550018617) e e) (n (l 0xd18e30e2ce28e24d24920a1c81ca18b14b10c0cc08d04d00043cf) e e e) (n (l 0x102d52912964d14143d638f39635235631531030d2ce28b29024f2522112111d21931531140d4095055000c657) e e e) (n (l 0x155154d53d034e35130f3152d22ce2ce28c29224d25121020f1d01911521130d30940540000616) e e e)) (n (n (l 0x1125655651141238f39334f35631030d3162d12ce2d229324a24f2101d11921531140d40950550004657) e e e) (n (l 0x164d64143d638f39535135631230d30f2d028b29224e2512102111d21931531140d40950550000657) e e e) (n (l 0x153cf39034e35531230d3152d12d02d529429329124e24f2101d11921521130d30940540000616) e e e) (n (l 0x1421320c2154954553d334e35430f30e3152d02cd2d028e28f2502111d11921521130d3094054000c5d6) e e e)) (n (n (l 0x154513d339535531230e2cd2d228f28b29525425024f20c2101cd1d018e1911521130d30940540000696) e e e) (n (l 0x1649644f39435034e3563133103162d52cf2d129125220a2121c91d018f19314e1531140d409505500006d7) e e e) (n (l 0x1419319544f39034e35531230d3152d02cf2d529429329124e24f2101d11921521130d30940540008616) e e e) (n (l 0x165164d241141134e35631230e3162d52cf2cf28d28f24e2502111d21931531140d40950550000657) e e e)) (n (n (l 0x122931d64564163d639435234e35531330f30e2cf28b2922502532112101d11921531140d40950550008657) e e e) (n (l 0x1241230d3122d12d228f28e28b24c20920e1cd1cf18d18e14f1100d00910510000553) e e e) (n (l 0x164d649641438f39535135131030f3162ce2cd2cf29224a2502111d21931531140d40950550000657) e e e) (n (l 0x144143cf3943523513553143133102ce2d528e28f2502111d11921521130d309505500005d6) e e e))) (n (n (n (l 0x1449440f39130d3132cd2d428e28b29424f24c25020d2111ce1cf1901511120d20930530000615) (l 0x1529429641639238f3963533513563153143102cf2d128f2902512121d21931531140d40950550008617) e e) (n (l 0x103d038c29024d24a25020c20b20b1ca1cd18b18c14d10e0ce08f04f00004d1) e e e) (n (l 0xf20d1c914f0cd0cf08d0903903102d028f28d28b24b20c1c81cd18918c14d10e0ce08f04f001c491) e e e) (n (l 0x164d648f39435034e3563113103162d52cf2d028f29124e2512121d21931531140d40950550000657) e e e)) (n (n (l 0x154d53d039434e30d3112cf2cc2d529028d29525224e25221120f1d01911521130d30940540000656) e e e) (n (l 0x102081d13d13112d02d128e28d28c24d20920e1cb1cc18d14e10f0cf09005000084d2) e e e) (n (l 0x1655141234e35230f3162cf2ce2d629329029625425125020f2111ce1d318c19414d1521130d40950550000717) e e e) (n (l 0xc04c0113d13912cc2d129028d28d24c24b20c1cd18e14e10f0cf0900500008492) e e e)) (n (n (l 0x164963d13953503543133162ce2cd2d629128c29424e25020f2131cf1d21901911521130d409505500006d7) e e e) (n (l 0x1110f04f01339335331130f3132d22d02cd28d24e20920e1ca1d018f18f1501110d1092052000c594) e e e) (n (l 0x1201441439139435234f35531431330f2ce2d528f2902502111d11921521130d309505500045d6) e e e) (n (l 0x1120d04d0134133d331130d3132d22ce2ce28d28d24e20f1cf1901501110d1092052000c514) e e e)) (n (n (l 0xf1891903903102cd2d028f28a24b20920c1cd18718c14d10e0ce08f04f0008491) e e e) (n (l 0x1448e35131030f3142cf2cd2d429028e29425325124d2121c81ce18f1501110d20930530000615) e e e) (n (l 0x154d541539235130f30f2cd2d428e28b29524d24c25220e2101cf1d11901911521130d30940540000696) e e e) (n (l 0x1429538f3953503553123113152d42d32cd28e24a25120f2121cf1d31901901511120d30940540004656) e e e)))))

private def tf_s0 : List Nat := [0x69852619a44591464448d108442490cd222c8a3221c1081a614986691164519111344211092433488b228c88710458645a619a4469116444461034c2a88a222330b2c32888aa48159058419607881a205a4156730b4c2b4432c8cd228c886862869855114444661658651115,0x32c24b0c8c3cb088c28a88f25852586461e58596145447881c,0x2442b108443d08a4228888912210885621e845a11444448010,0xd30a4c33488323128891a61498669106462511200410c2b2c2490b042a88f30b0308520a1e89a58461430e71240898a1a4080b2a005a6108287a269611850c39c49022428698202ca80169040420a645951490799159042415140f34c2d151338a1c62480965521440c100007528a320a482c80f20a120aa029a9a829916545241e64564109054503cd30b45448e2871892025564c5103040001d4c8b2a2920f322b208482a2a5146414905901e4142415405252504b22b328ea089e69859c39431240210a2060269000608e2089e69859c39431240010a2060a69000600e21918244641e504941454122320f2824a0a298658645251e64425119,0x43c2ab090c2408f0234089306612086421e147821a0858510608910f0aac24309023c08d0224a19848219087841e086821610428124,0x3488903080a2027c59142059584421a91446184851210200f0b22840b2b08843d2288c3090a2421c19e164508165611087a45118612144842823c0d02240a882b40f083420a68e7226983149962104a82a0184080aa4780263a6068112054415a07841a10514739334c18a44b1082521500c20405543c0132d023408902a20f083420a68e881a044815105681e1068414d04222292040814407a01a805a0152430b2408102d00f403500a90aa092040814407a01a805a014921232408102880f403500b402a49a424810205101e806a01680525228c902040a203d00d402d00a9218592040816807a01a805245480d022409082a20f083420a29481e1168453d3c403408902a20ad03c20d0828a084444e30d18728b20910114f4000c2003c11038c3461ca2c82440053d00430800f0040e34c18728b20910314f402040003c31038d3061ca2c82440853d00c10000f0840ad2f4a35288c91a5e906a411d,0x330b0c2310c042810a423c10d0422440946614885921e09682521,0x1a0588119048414107841a10604156244a3409082820f083420ab26a818849214847991a646191215124484d03cd30b38a2411c60151440c2006c1200c42490a423cc8d3230c890a892242681e69859c51200e302a8a2061003624861914847991a64484020,0x99092281c79859a51228c2061020283803e99960951854915e19686521,0x15034c8f1229408503240ab062548949215a860a1154d42850d122128c14249089221c4a064410a16a112846841565431350a14344884a3050924224886a5a1a654895484444414,0x1a2164452216487911a44448432a04a250b242490ac2290884223c1081461e0852619a4519119,0x1091a1060913a0568191054415a284a350ab42890ca421088ca622489e70c6985944a040e18a10202aa005618c2622489e70c6985944a040e10a18202aa005610c25619186a1168462114845111114d14843ce34c40b2891881c11540030802704412b0c8c3508b423108a42288888a68a421e71a62059448c40e00aa02184013a5619185a114446a11884444010,0x220d303c40d1024409082ac1106981e2068812204841510442d08c843d08d423108889a119087a11a84621111,0x940d082420cb228c88c82820ab11a14845411e64619119,0x8c8d302920c3230c0a302120ab390124069a1468460144056935423234c0a4830c8c3028c08482aa9194691424511119869111d5124d03d134738b30a248044185003080370471449340f44d1ce2cc2892001061410c200dc01c,0x18419607881a205881110558c40cb03c40d102220ab1ea818849116487911a4461111130832c0f103440b102220ab0c2018849116487911a44611111,0x32caa12f322928c3228c884a244e51494548842218255145060481ca2928a910844304aa28a0401011151996191464609125,0x350ab42890ca421088d16211887845a1164451484383180d42ad0a24329084223252051119607881a2058815a2c42310f08b422c88a290848430a2499e89272059851a30a42a20e0801840218a30a2499e89272059851a30842a28e08018402188304884221e8c6a3188c6421062442110f463518c46321080a63056951258686525255134523d024e30b34a2031870851010003f0c9144d148f40938c2cd2880861c314404000fc2245134913d024e30b34a2051871030810003b149144d244f40938c2cd2881061c50c204000ec424,0x9a292041e71851669238ca0a2020061008e86955914546551214d24113c838c28b3491c318214404000cc3204d24113c838c28b3491c218314404000cc2204d14903c838c28b3491c51840400c200bc5204d14903c838c28b3491c41850400c200bc420,0xa48569124860914244911164d4b2d2842a8f08a42a928ca23c228669196945a508161e1220470450cd232d28b4a102c3c24400e0428a4856912486091424491115,0x15034c8f1229408503240ad062548949215a860a11d5544d04913c738d30b289203144182040013c31c5544d04913c738d30b289202144183040013c21c,0xa4aa12ab432908422445885095e1164452884383202c4284af08b222944214110256114860952a1568591154451614812b08a4304a950ab42c88aa2289084095864616847a11884521144446544914c63ce35030b2882411d50051030805304612b0c8c2d08f423108a4228888ca892298c79c6a06165104803aa08a206100a6958646168452114447a11884464018,0x220d303c40d1024409082ac6456981e2068812105589540442d08a423210f423508c4223268452119087a11a84621119,0x19214645a610987921944459098a2629108442c90f262d10a24204a0a142518149054415891964789125412a84a882bc90ca222c6484411e486191424484524,0x64854212444611e446111444468222c10a84284c3c90ca223c38c19215084911184791184451111955449340f44e34c2ca1832481c2144040017c31855449340f44e34c2ca1822481c3144040017c218,0x62124451116487911a4461111a710b442888ac90ca223c38c062124451116487911a44611119,0x509649196478916244a8310b243248f2430c8a1224c31406254245221448619126512ac90c90ab228c8a922870648a255921921564519152450a0890828,0x244b2488b23c48d1224c44852212647891a244a8824,0x4985061148408820f30b4c2c90a3288482a4a002681e8a449441a7166001a8b2a08438c28803786009a07a489449071a616100a2ab0608e30a200de1002689e92049441a71660a028b2a20238c1840358a009a27a481251069c598200a2ca8a08e306100d6200268a091e49441a71660e028b2a3022881840358e009a282479251069c598300a2ca8e08a206100d630004919144a534503d224828d38b3015150071851030806704a134503d224828d38b3005150471851030806700a134523d024828d38b3055151071810030806314a134523d024828d38b3045151471810030806310a1345240f24828d38b307515185101003080631ca1345240f24828d38b3065151c51010030806318a02c8c0a24a9a481e89049669c6141a810e30a202000b6192269207a241259a718504a0638c28808002d84489a291e81049669c6142a820e302006100ae292268a47a041259a718508a0a38c08018402b88489a292079049669c6143a830a202006100ae392268a481e41259a71850ca0e28808018402b8c48214d244f40830b38d2891441c60c2040012c5204d244f40830b38d2891051c60c2040012c4204d24503c830b38d2891c61440c2040012c7204d24503c830b38d2891871440c2040012c620,0x3c414e34b3092872060c20404d149001cca108943d28d4a22a78871a38c2964184948a89861020248003e0287981a60465d10d4422908e90281685421e846a11113ce3481062cc1ca2454534120c2040008c0d2f30b4c28c96150487a21a884847100942a10f4a35288a9421e846a1111,0x244b430f4c253088c23c2586461e25521144446861c,0x1985a214886a514487a5169445954d250540f44e34c2ca2480471960040c201ec1140cc2d10a443528a243d28b4a22aaa69282a07a271a61651240038cb02206100f64885a514615121e94454014,0x1a851a1148512118865218484090428a42890a10a310ca43090810a008214521448508518865218484084004122340b102420c323c20a8a68a092871e61669051208c3aa00a206100fe0a820911a058812106191e10545345049438f30b3482890061d50451030807f4122340b1030c8f082a2028162124479a1868521121,0x18655a458911247825a094a89108442490a12bd22d48a0c094122108849214257a45a91408028,0x19059412407901a40558ca09203c80d202ac12a06412406085e40690156215134503d250e34c24b2950485801c61440c2021c1544d140f49438d3092ca54021604718510308087015120a8c82b2ac00aac9aa1651e6469918645241650545cc8d3230c8a482ca0a89651254d244f40e24d30b2852041c60c2040020c5244d244f40e24d30b2842051c60c2040020c4244d24503ce24d30b2872061440c2040020c7244d24503ce24d30b2862071440c2040020c624,0x2489281e71869459030a206126382001168695665e41690525,0xd3092c2a28a422f08ac22308922224e195a612445e1158446111d,0x3442f08b242b08a4221088511856885921784421158452110a1020cb092c2810a44a112a4a2329a470e89078c81661449a188a04a8a08004986306584961408522508952411d4d23864083c744b30a24d084503545040024ccb092c2c489122912f08a9288c84386984a614a45261864519121,0x2489e81c41869459228c3a62061020012e40865a5569524521,0x17a14a851a118865a15685021060ccb0108042b32844b212a84a3448217a14a851a118865a15685021012f432d0ab428d08c42810d102c40830c005e852a1468462196855a1408404bd0a5428d0b282810f083220a8820c199486180840215996425509464900,0xb10a842f089423210a422108a2222449961e14894225928491121]
private theorem tf_ok0 : verifyRange 23 280 tf_gt 0 tf_s0 = true := by decide +kernel
private def tf_s1 : List Nat := [0x3442308c042810a422108891585688502118460214844211120c40ac2b4428108c23010a42210889042041842414894225818475c4a912b010a4221088918914894225e11484581846441c4914cf40e24730d28b2060c5084554040028c31c4914cf40e24730d28b2060850c4554040028c21c2522d2094832c8ab22920a6a489e72681a49851640e30612828808004f86984a45a41290659156452414d4913ce4d034930a2c81c60835051010009f2522d2094832c8ab22920a6849896964a55a4529119445512549138f40934c28b2061c30851010009b0c91244e3d024d30a2c8187083144040026c224,0x20c3310a422488c222142096a1198452658585a2111,0x10d0a8c20108943428d0224088b121513864a112849519a968512144880143ca2b288d4a9288cb96165849619185221648428cb091024b0c8c2910b2421c204396165849619185221648425551348718f44c2d028e3492050840c1000ab1c20518,0x4342a508ac323094a2c10c8a2a288d04e146854a12547a15914488018,0x2a22288ab429088b2488438c79a296714818488406aaca26080059882892210c39c68a59e52061219022caa89820016618a102590846412595241090475244218e34740b3ca3090c81445544c1000af0c70812c84232892ca92884a23292210e79a32059c51848840a1aaa26080057a845e20496522052410904744183422910c843d08d422124886421e846a1109,0x2443cd0d3430d0ac224888f12215844911e6869a186847821c,0x72234889222310b243088a22214e2142615a444456486191464458508,0x4a964a105465a55694a965544914d03ca30d38b0c920710614204002fc32859551245340f28c34e2c22481c41850c1000bf08a03c2cb43250c8c2088c10a8428d1585488642182150850884181182b0a910c843042a10a11081003031412a1148789168465a1a645491084448828,0x51315245038d30f2ca2481c6103096541000c370c28c8b0c32c8ab228a88a91916186591564515115,0x6a106865a156854210e4910890cf34e31028b2071461164d5501000c3143035083432d0ab42a1086a488448671a79881459030838ab26aa8080061944506847a196854210d103120913ce24334a21030b1c659314404055402ecaaaa2ab2d0ab42a108690181a841a196855a1508425244908f40d38c28b2071460c4513040031c5080d420d0cb42ad0a8421292248472069e6145903083862a89820018e51141a11e865a150842440848344f38908d28840c2c71944c5101016540bb0d420d0f2834a0a8432a0aa821a0687941a50542195055410d2aaa8aacb42ad0a8421240421a51e4469155451512549044f38934c28b207181144003080b7049124113ce24d30a2c81c60051010c202dc024,0x4442216487911a446111160c2b0c8a32232888a24c4956995865464511851210e0c9092ad32b0ca8c8a230a24214112082804442216487911a44611115,0x2442488f3430d08c224ce11561148442118256085121090442a10a910aa4304af08a0c092088542152215486095e11408024,0xa4b048a122488932aa268a091449e71859a290b0838c1840800698a48aa89a282451279c61668842c28e306102001a621216a59697905a4149112955349151028f38c2cd2412070061440c2033c12855349151028f38c2cd2402070461440c2033c028,0xaa6a1292281e69661c51038c288b020061018696951551e4569145465915644954a892a2b10a043ca8caa2aa8850648a5049415885021e506541550438224,0x9686461a845a118845211444468f10a443210ab0b042a10a110830230788522190855858215085088408018,0x8d2a2aa348cb22ac89529512545661418795195455510a0ca14a09282b30a0c3ca0ca82aa0870450aa6a128a452069879c58e40a20cb02006101be2942a9a84a291481a61e71639020a32c08018406f88501905051e60658156056415a42424c8a922488f3232c88c223c12c105024452955056911255544d148940e34f30b2881c51060c2040036c5245544d148940e34f30b2881c41460c2040036c424,0xbc8a7222c884c3c90c3223c4495e6139853914a44491824509121,0x17a14a845216844a1196855a1084428bd0a542290b42250884232d0ab421400417a596955a514965e14486945a114a8708,0x969569115465915644a9ca892a2b10a0434a8caa2aa8850650e5049415885021a50654155043822810cabc8ac43248a9225c4087951a545951488655155448510204b0810f2834a0b282910ca82aa090820c01617956915645968482192554851a2b0a110a043242a90a91083023056142214086485521522102006072c18a12f0b0c2810f322a4893232c8ab223ce646991184441140865915645611160870928,0xa263248a079a61c59449038a20612ca82001dee185861964559150446544c94911903cc2ce34a1481c454309604003ad2d2ad229488ca2428cb22ac89296914a455917906591a205481490568432af22b10c92224894a888c9267a051259c69820238a40012a181ce0942888c9267a051259c69820038a40212a181ce014084828c38616186591564541119,0xb50cb42ad0a8421c9a411e19c81a62259448a4083ac32aa02001de28616a196855a150843534823c339034c44b28910814758655404003bcb50cb42ad0a8421a2062690481e72269859448639030a22aa02001c63862690481e71289859a50640e30a22aa02001ae48616a196855a1508425348f08e41134c2ca24520310750604003cc5082d432d0ab42a1084a691e11c82269859448840628ea0c08007996a196855a15084244084d20d03ce44d30b289087206144554040038cad0b0832d0a843c20a8821a61065a150878415104347084d20d03ce25130b34a0881c6144554040035cb50d282a10f2832a0aa821aa505421e506541550434908,0x92089e41c61669448e32628808018407b94152149044e3c830b34a2451c4181003080cb1481241138f20c2cd2891071460400c2032c420,0x81e21c61a59449030e286124882001f6508791124444503ce10630b28d2481c54910c2040029ca12f10a322881421e44491111,0x48c3508b422888ec23308ac22349185a11a847611984468018,0x46954914547951a544b8810f2a34a8eaa32a88102584087941a50754195041802c59551349140b3ce30d2891c8185103081001031cb165544d24502cf38c34a2462071440c2040040c62c,0x2a5565114124ca38d3cc2c3085109207181001070ca1559445049328e34f30b0831442481c6040041c22855651141348a38d3cc2c51030892071810010714a155944504d228e34f30b1050c22481c6040041c428,0x222110b243c88d2230889101110885921e446911844488020,0x9697905a4149112e5944d24552d03cd30e2810092071851030810f04b1651349154b40f34c38a0012481c61440c2043c02c5954d24542d03cd30e2830892071851010010f0cb1655349150b40f34c38a0832481c6144040043c22c,0x1230d422d08c422908a22234908461148455858215085084448418,0x96964a55a45291194455196455912a59551245329038c34f2c92051071830810011714a165544914ca40e30d3cb2481051c60c2040045c428,0x86947911a4555145465915644a8b10a043ca8d2a32a8aaa22429416214087941a506541550458428,0x141596455912a59551345228f39034c2c72462051030810011f1ca165544d148a3ce40d30b1891c81440c2040047c628,0xa2690c89e81c69859441238a22ca861020024696855a1508791164446544d244620f38d40c2ca2475951440c2040046ca12f10b2c8ab224238c25a15685421e44591119,0x2b422d0a8420c80610061a79651c49008828e32caa48a8982462022018401a61e59471240238c288b2a922a260918e0880610069879651c49008c38a22caa48a8982463022018401a61079471648238c288b2a922a26089900872001a60611e5164120a48a898e30a22ca821670215a11685421012b422d0a843440b1020c80611800269651e7124082aca8e3248a89823620215a11685421a205881051400ad08b42a1080a018461e69651c49020028238c922a26093880080611a79859471240e00c08a2248a89824e3802018469e61651c490300382288922a260938c0080610269841e51c59200e30a22caa48a8982265087941a505541150414ad08b43d48d522045247a21a885921248494e042843ca0d282aa08a820a4001c802698184794590480922a2638c288b2a08595a11687a41a904140d0f3234c8813a21a8854211084948042b422d0f483520829c00508435008f30334b28e2481444c7181012440f71430a1086a078461a71651240620a38c92208007d881881e11a61c59449018e30a224882001f63862078469871651240630e28892208007d8c1881e11a61049c5941a638c2889220800459555e886a2116448490c28421280679811a59471240a22238c0809a407b888150868810d40f3020cd2ca389204152447181000a71030440a843440868a1050842503cc38d2ca2481021431c604003fc40840f34e30b2892070860c5101000ff1c2103cd38c2ca2481821c314404003fc608,0x1c31a61649439028818408081e0959c31859068e51208092228818481e0478421e506941050a2bd10d442423803911a44464e30b34628920704f005103080770461c88d2223271859a31449038078228818403bb911a44464018,0x34830b2891c610308100e1412f720b482909a61640e51230870a18408000bb895a25474420,0x1859441220c39a28610200266e44691111,0x4503cd30738b2892044d21850c2040008cc90cc23288f22348888a191e1868611d,0x81e71a60e59449032228818408009d9061e916a451d,0x2281e71869651231090e288184080047a13152856219087a31a8c419098a942b10c843d18d4620252856219087a31a8c405d42d50b0b090a0308685621e44691119,0x14488d02940cb23c48ad022a0ad1a5145465a1e9452511d,0x2b22d20cb23d20c482920a082b495941255a478119045411255544934113c938d30b20a0c61c2144040051c3245544934113c938d30b20a0861c3144040051c224]
private theorem tf_ok1 : verifyRange 23 280 tf_gt 41 tf_s1 = true := by decide +kernel
private def tf_s2 : List Nat := [0x15a1058521116288ab40f08b422888a240a524285684161484454a22ad03c22d08a22289028c568521105845511440610e3c730a34b2450485400c2491513052c11440610e3c730a34b2450085410c2491513052c01440610f38730a34b2450c8542040491513052c31440610f38730a34b245088543040491513052c214234a3a80c21c61e3946964900802861248a89808e08e2030871878e51a59240008a184922a26023803880c21e61c3946964901842820248a89808e18e2030879870e51a59240418a080922a26023843864844a1e946a51191402c40f403500ca02280ab0a016207a01a8065011405449409283d10d442310c9029a2507a21a8846219205345183242250f4a35288c99211287a51a944688508143d20d4823ae8c6a3114c52111574635188a629088aba35a8d4535213060890a423d08d4222281e7166086905123a228c18408009d90204485211e846a1111,0x39612585611858516118452110a12c263090a2410a4a3428b0a22c604396125856118585161184521109203a612a77e961258482148942254904984b09042c48a44a112f08a92891064885851615844611484425508,0x290ac4a312ca429209105216245625189784594852511e14804b2abc2c48ac4a312ca429288f064025954e1624562518965214944782203522548a502b48c102840a8a692879c8a069259461038620430aa82002a61a81a912a452815a4608142054534943ce4503492ca3081c2103185541001533522548a502b48c102840a884a05a952a5189452596864a1254d23ce4503492ca303207102185040025c3244d23ce4503492ca302207103185040025c224,0x1a2564152256497905a4148844a8123488ca22a0ab4c2c9085044091854614985191192943230a0a2408b0a22423844e16584961408495161450511e044047089c2cb092c281092a2c28a0a23c0081a25e4159054895925a41485550849318e44d30f2d02891c4083141000ab0880418,0x3c42d10b222910b243c88d222142215e6154451115115a6164845850810ca812b242b28a4a21288ca691c3a089831e59a51210642822a282002b618c086540959215905241090475348e18f44c1d02cd2890842140d51410015b10cb422d122448aca292884a23220e19114885921e44691109,0x72c24b0ac230b0a2c2308a4222425848212105645490684126512244888234a2ac2290884223c2921a20e58496158461614584611484444b229043a20a88292088824c269692124844115845211084478324134b4909242208ac2290884223c11216118584611484445510,0xa43290aca2328a4a23c27955a11486521590464149048811c13caa508a43290ac82320a4824400e3881620684594856411905241221870d488d02b48c102840a8a68a4a1e81a71649461030e20aa82006102c63281a911a056918205081514d149439034f2c928c1c52041950400c2058ca22b522b488f03040a88aa0609482514858655944651494478c12904bc40b102320ac82920d08a4430e0621e0c68315884521050c43c18d062b108a420292807a51a9552544961a1254d148e3d03492ca3011c81061400c2057c1244d148e3d03492ca3001c81061410c2057c024,0x2ce32b88443c88d2220459c422195c7911a44408100,0x1191244529524569112e5945524532d038d3cc24a205107181003080c314b165154914cb40e34f3092881051c60400c2030c42c,0x42860a12487911244449d10a503510c4429108503240ad042042860a1248791124444544d244910f38d3102c818a1c55950c204003ac8c2a1430509243c8892222230817914644925824509125,0x2d43050a1424908711855a860a142849210e14308c2ad43050a142490870818a2612281e72469858641448e30a22ca82002de40620a2612279c91a61649419038a22ca8200c0b5a0185a860a14284921095442940f443110a442140c902ac30416a182850a124842544d03d239134c2c508a2442031c604005cc50851340f48e44d30b1022891480c718100173102144c34503ce48d30b0882891c614459504005bc85090830509243c20a8821aa885281e886221488428192055860c2142420c142490f082a2086901082898689e72469859250440e288b2a080302d65a86a412487a4189052410d5442940f443110a4432409202ac30616a1a904921e906241490435008,0x9a29207947186964123a830a202006102ee4645155294d148f39028c34b2052441c60400c2059c5284d148f39028c34b2042451c60400c2059c428,0x2280a79c61a59441238c206126902002f64685161e445911154503ce14830b34a1c91934840c2040055c8c8a2cbc42908c284685161e44591115,0x82850a12487911244479d10d443110a442140c902b430e20a14284921e4449111d230b050a142490f2224888f1191249784521160914244a481c,0x52844a1648429d10d442b108c42940c902b440414a112859210944100d30f38b40a1422440c81c64d2554060c50844100d30f38b40a1022450c81c64d2554060c40844100e30f34b40a1c22460c81444d2554060c70844100e30f34b40a1822470c81444d2554060c6082942250f483520873a21a88562118864815a2030a508943d20d4821a4847a31a8c543110c488c0c4020c90f483520ac82320873a21a885621188648164056880c3243d20d482b208c821a4847a31a8c553114c48900c30208d0a2420a88079a60271681448a22840e306126902ee28211a144841513c034c3902ca0442452071934830817b101113c038c3502ca0472462051134830817b1c1113c038c3502ca0462472051134830817b181113c038d30940a2c12071851134830808b24108d0a2420288279a60071681448a22440e306128982ee468588144868810544f34c00138b40a2441534881c60c2055c4042342c40a243440828a0046851210144f34c40e2ca1002450481c60c205fc40044f38c40d2ca1c02460481440c205fc70044f38c40d2ca1802470481440c205fc600,0x79c39a61651240c2881848a00800c39e39a61c59051200c08a206122802864003a51a94474f34c38b1ca2480501801440c2053c11c74a35288e9e6987163944900203022881840a7ba51a9447401c3ce34c1c82c92864111440c2040050dd28d4a23a79a61c40e59250c0a000a2061027e08e1e69871039649430080228818409f8038e11684561048461c,0xd228c883228489c82b20a482120ab11a5519506514944254e45a452914743d2a342a30a0c22908842c8892223251950654445855215491521,0x1041a405641490424164049015a23220c8a122520ac8292084829a75954654194525109479142469a52a8468a32a0ca848b02254a922b348d022428a61041a405641490424164049015123220c8a122520ac8292084829a5195065149442564149052548f41138934c2ca2071811050030818f049123d044e24d30b2881c60041410c2063c024,0x29052910a47a41a90644156484af489d22d489522148b2222a4247a45a91529119,0x129191044410a44891e6069815224cac908c0bcc8d322221984991e64699109,0x86852219844611e4469115444083309322248f3234c88a99211a058412105441e986a616205589309242cc8c4232b0f3234c8868028488661118461a1e44691101,0x1a44a419105691e906a4156348a8d0a222c82f4235088504a81a44a419105691e906a41550d225208883d20d482ac90846811107a61a9844816105695084222888a342c90f42350884a4a88595e913a45a912a45291154d149018e34f14c2ca2481c11140c00819f0451345240638d3c530b289207004503042067c014748b522ad22326915111e846a11844428890f4ab52a888b0908302104487a55a9544458484080080d22520c882b48f483520a882a1928620148052a1e906a415649403489483220ad23d20d482a28487a21a88455349044e34f18530b2892070840430019b0451349044e34f18530b2892070840030419b0050218,0x522448aa82820ea832a0c522ac2045225e6869a111,0x14831488523448ed03340ad05a12546451e54695115,0x1051a487951a54458cc2ac43210f30b4c2cc420c08a19855886421e616985988408014,0x3d2a3422309442810b223052a0c24888f046544450656154855245609129,0xf309cc2d3094c21308a422b0b242147984e616984a61098452115859219104386083d22748b5225488d226c890229128d02619205a411585921e906a410e08614083a42690b242490aa428908b2a108697905a4152911d,0x204af309cc2d3094c2130c04aa108d16315997a71a9c478e18,0x143d28d4a22c9a422229c69e81859449038c1ac12aa020037618a00a1e946a51154d211114e34f40c2ca2481c60960d5501001bb0143d28d4a22a10a2688891e71a81661449038a08c02aa061036e08a2688891e71a81661449038a00c0aaa061036e00a1191064509129040915904241490568a329a4a212a0cac82920a04894a498889e51c81a61649030e18a12aa02003661942498889e51c81a61649030e10a1aaa02003661142428e846a1111308bd28d4a22c9a2a2471a81e28859849440e30202ca861035e08a268a891c6a078a21661251038c002b2a1840d780285d95885ea06a816104692147443510ca42c20a89e813a05a812a0608188456811a05690909042c42f40b5028282a0e886a219485841512422f409d02d409503040c422b408d02ac84848216217a05a814040500522d00c202080a523d00d402b49487a21a8854514d214e34f41410b3092881c1195003081ab054114d214e34f41410b3092881c0195043081ab014052af4a3528a8a22a8a691c6887a029661449038c0a80061034e08a229a471a21e80a59851240e300a021840d380288a80a20e846a11114d23d140e34b30a2481c40c6085040068c3104d23d140e34b30a2481c40860c5040068c2104d13d240e34b30a2481c40460050c2065c1104d13d240e34b30a2481c40060450c2065c010,0x248a079471a61649038c2a62061020037e7a44e916a44a91294903d128e34c2c92071811401030819304a1240f44a38d30b2481c60050440c2064c028,0x2078671859a50a49038c2049220800e191a1428516141859110d40f0c538c2ca349207184092441001933522548ad22348b10a2a10611a1428516141859110d,0x548a103420b082b40a5021409082ac284561148442111d,0x52a2aa8b482320ac831208482820ab1915245541129555555a4641125,0x51349140f38d30b289207185103081001cb4d449140e3cd1cc2ca248185103081001cf4c71251345038f34730b2892061440400c2073d21c,0x12a8b4833208c831208482820ad19152454a552555691904541129,0x21034209082b408d02140b082b4284561118442112155251344f40e20d30b2891c60c2144040075d22055151348f40e20d30b2891440c21c6040075d120]
private theorem tf_ok2 : verifyRange 23 280 tf_gt 83 tf_s2 = true := by decide +kernel
private def tf_s3 : List Nat := [0x41059017904e414904241e4049015a0c82f209c829208482aa22029e71261651a40e32a184080a269220ed88a87a070a21261669440e32a922a261840800ed9ea872078a21261669440e32a922a260801840ed9ca8e4149052540f38414930b34a2071944d2443081001d3509103ce10524c2cd2881c64d44910c2040074d32440f38510930b34a2071924544c3081001d3489103ce14424c2cd2881c64525130c2040074d12440510e3c930b28d2071810030924544c1cb0491014438f24c2ca3481c60010c2491513072c02440510f38930b28d2071830810124544c1cb0c9101443ce24c2ca3481c6083040491513072c2242342850a2c28308aa070878a61669449038c0a60248861037e08a11a1428516141845503843cc2cd2852481c60014910c2070c01440f10e30b34a149207183092441001c30c5103c438c2cd2852481c6083491040070c2142342850a2c283088a070a78861669449038c0a20269061037e46850a14585061220455038414f30b28d2481c60014910c2064c0142342850a2c283091022a08811a14285161418445038f34c2ca2481c61001410c2071c01040f38d30b2892071840c5081001c70c4103ce34c2ca2481c6102143040071c210,0x4b4b248c122d28b2a28a894a30a891086548840918a556219a456911e0c80432a442048c52ab10cd22b488f044096469818605a4159478416105454c0c302d20aca3c20b082a21847865619561119,0x10489502c20a502140c882a20ad0a454914245e8147a19a856a18285121020161350ad43050ac2290884223a418569119466a55a9564521,0xe08582190854215845211084428990a04b1bf5a4465154966955a5499608,0x16911a450915905241090559245540f38718930d2ca2034d414409604007ac3542d22348a122b20a482120aaa48aa81e70e31261a5944049a82881ac0800f596911a4509159052410905542542b4a8d28a4a212a922848caa322892a48a071e30e4986965101a898a2040800f3864892281c78c39261a594404a26288182003ce1121421e905a411d49140e18f1cc2cd2892044c50c2040078c41c2843d28b4a23292281e39c31859a51240a9881840800f198815087a41690474518,0x4043ce34b28c247206143081012441ef2ac28b08a42210f2224888891611484421e44491111,0xcb08523048a4c213092433c88d296161848212445245828561194442821841224c08c82ca0cb029208482a21904241e404901588524158065015615410489302320b2832c0a482120a8982525865918245a5149842611d,0x248a079a70e61449640c988286102003ee5a95a65a58506160856511d,0x3cc2cb0cd23048b4a293084c21488d0985a5858612185821961524554442821812cad2aa4ca132cd2242e545e416904a41090491149058415a048bc909243148ac2292288884062948252644651654659149442511d,0x14c3210b4c3d08d422a088b1a612986421a847a11504458014,0x3443350c043c88b2222414955158246451e8861219644a8910,0xb42090f423508852a111684121e8442870854221228b42090f4221448415a11685421e945a51154844501433cd38b30a2091c65950810144c2070d0aca282c3d08b4221a18a15a11685421e945a511542223408503d088222b40a102b450845a1e945a51154844420cf40d38b3052882461d65410144c2030d0a20882c3d08b4221a18a0285a8445a1e844250d090c2108c82220882c3d08b4221c14959555186551e8841212124202142d42a10f4a35288895a102854511685421e945a51161502940f443090b5028a0a721211a042818c87a215a05081524130214350a9428d42d08f4221a5a84121508681120445a1e846a110a288a2d0ac42a10f30acc28e901884841212a05281e885a81420534ad08b42a10f4a2d288a86205a85421e946a511148544f10240e34c2ca2481874d50c1016502072b42a108b43d28b4a23288a8a812107a119445a81420538d108d03d10ad02840c282a41695a211a06141e885490500d305409083d08ca22d40a1029a18a16a11a85421e946a51114854430903ce34c2c42892071935410165020301422d0a843d28b4a2a288aaa156a146a16847a110d0c40ad08b42a10f4a2d288ca22a6a14a852517a11a84424210,0x4d084a2f28aca2328c8a2344644191da856a1a4859112244613508d43c50ac22108d2223a1a950612a466a5591691125,0x2343250a942f1084a34d0aca23401858411104265a685541910488a18,0x5022b48a823ca0b283220ad1a05e415905594485028a0a2340d102c20f4a2d28ad02b4a0564215a57945651444420,0x58466a10587911644458b08b22335082c3c888b0028229549159464512697a218484a891404c2830b243528acc3d28b4a2321a858615a8798166064815604c28c0acc3d40b5023a80c02614185921a945661e945a5119,0xa861a18484611e4469111a08ca530a2422c88923152f22a4400c26a54947905641565125,0x3242490aa42948ab22930c5230c88f192124855214a45591498629186447841c,0xd488d22208c04ab48911a955a56a456916045161480d4aad2b522b48b0228908401a440919a97905641569125,0x9095161008585149142452a30a2a28b4c22b0aa43c2890a214194208509851612455a61548428228,0xd22a8acd230489500a52515a61e51654522330aa8af30b4c2c0420c09019855457985a6160210200806285955124532903cd38c2c91481071830810022b14a165544914ca40f34e30b2442051c60c204008ac428,0x1a87a11684469348741118f38d30b28920358214455404008bc3180d43d08b422329a43a088c79c69859449012c18a22aa020045e68446a1e844642184d11d048f38d30b2891812001445540c2089c1184d11d048f38d30b2891802011445540c2089c018054bca2b28aa10912688e82451e49071a598302b00288aa818411182409a23a091479241c69660c02c08a22aa061044601008a51096551e884121294d11d048f28938d30b2060401445540c2087c1284d11d048f28938d30b2060011445540c2087c0282460a10f4a2d288ea68a091e39c6985944900a830028818410d82385087a51694475345048f1ce34c2ca2480141811440c2086ca10f4a2d288e80385087a51694478d0ac243d0aad0b0a28302386856121e85568585140801c0d03d08b423288ad02a29a2824a1c78c69859448e402a8028818410b82a01a07a1168465115a0545345049438f18d30b2891c8015045103082174a22340f422d08ad02a202806855a15945e845a11191870b488d23a48ac82120a282ac92689eaa039471a6164902a822c306102004262aa16911a47491590424145055524d13d540728e34c2c92045055860c2040084cb488d23a48ac82120a282aa22a15a5349749195451a52949344f40728e34c2c92055041830810020f14a124d13d01ca38d30b2481141460c2040083c4282843d28b4a23a49465111a07a1168456814105591b0ad0bd08b422325085881e905a4121187121c,0x8a031e71a59851048e2881849a40801199561108791124446513ce40d18c2ca2480474850040c2082c1182ac2210f2224888ca279c81a31859449000e90a08818410595611085511e44464018,0x4503ce34c2ca2481c61440c204008dcd2894220c0a883d08c302948a846916244491a844211e846211120120b02b1221088c0a902f4231088908904a45091954444149042414d3483290a482120f202880ab154528441815105245e8452524c2522848caa2220a482120a6a281e70c69048e5985261a82a42040800ff86988a079c31a412396614984a0a908182003fe12615651096551651485140f38d18920730b2834d2144081001f70c81140f38d18920730b2824d21440c1001f70880a52c84aac8b2aa4a8a079c68c4983965101a4288102003f61922281e71a31260e59440490a2060800fd84482445285e44464718,0x2079c69261651038c2a22061020047624179052540e34f3092ca207046140103081f30491038d3cc24b2881c01850440c207cc024,0x92281e71269859440e98c2881840801198905e415691254903ce44934c2ca2011c0185103081ef0491240f39124d30b2880070461440c207bc024,0x25430d08a23308a423c88ca22344a861a114466114847911944468018,0x528561148466a14287911244448a48aca2928f442510c242848931020528561148466a14287911244444b30a4c3520f482d208c96610986a51e945a5115,0x23ca292904abc88f230a8a2a322ac1224c1e55651244579559165a1208458524,0x66129465a55985a512259455345240838d3cc2ca2411c51840030824f048165154d149020e34f30b2890071461010c2093c020,0x598506124852611e51319049138734c3cb2890c8102156541002530c7144c641244e1cd30f2ca2422040c5595040094c21c2843308ac233508443c8892222c508661158449119a84221e444580142870b3084c2830d4a2930f4a2d288ca6a1d2856114286211e444911162cc3540a4c3d40b5023a98c16610985061a945261e945a5119,0x9a489e81071a61651230ea08286102004ae2914a915a47a45214d13d240838d30b2891811c40050c2092c1204d13d240838d30b2891801c40450c2092c020,0xd30a4c2d20cd4bd20d4823c698426169466a5e946a5119,0x1a6109850616945261e946a511e04c3528a90a930f4a23c10e1a6169066a54987a41a9048951c,0x2aa269224a079c698594390b0c28818408013189056a446919a979052555349150940f38d30b2870480061440c2097c12455349150940f38d30b2870080461440c2097c024,0x50845a1e944a511e4d119048738f30d2c9288056005115503082630470a108b43d2894a23a9a232091c798696494380402288aa818413380389a432089c798696494386404288aa808013386389a432089c798696494384406288aa808013384385a0791124452810a050815a2102820f40a502a502140a928b0508524509145a1e944a511d2870a10f4225088ca68a091c31e61a5925100a838028818412b82305087a1128446534503923cc34b24a1802011c51030825b006134903913cc34b24a1832021c51010025b0c6134903913cc34b24a1822031c51010025b0860a8ad14bd109442549a2a2091c79448c69858240e00a22ca861048e094268a882471e51231a616010382288b2a18412380509a4a2089c79448c69858640e10a22ca820048e1942692882271e51231a616110386288b2a08012384506a0791124452810a05081517222488a502140a102a250852450917a11284464918,0x7082c209122d40a5021409082b4a6446114894991484421125,0x64441816a452910a4491156548af02f48a522a40a102a2422422a24a1a84560548142052845111222150232ac2290884224aa26922814792718696390a8c2881840801378e48a26922814792718696310a8e2881840801378c484185645491424529]
private theorem tf_ok3 : verifyRange 23 280 tf_gt 119 tf_s3 = true := by decide +kernel
private def tf_s4 : List Nat := [0x4142108ac43010f2234888920a1a445621e44448610,0xa22d48b223d20d482520ab046100851a5e8164612251245355020f38a30b34724119600510308277048144914d54083ce28c2cd1c90065811440c209dc0201950288b522c88f4835209482aae916a456a4529129,0x12a2490f2a2a289222245a14921e545451244448210,0xd02a40a010c34bc82d0c25465169612487961258479651355140a48f38730d2c52412060040c209fc11c5944d54502923ce1cc34b1490081811030827f0070528,0xa6164845216945a61e946a511e5534915073ce40d30b289201580185103082830470530b242290b4a2d30f4a35288eaa9a48a839e72069859449002c08c2881841418a6164845216987a51a9447401c,0x5a555914545051499488bd08d42150c3429109042810ac43010810a404e846a10a861a148848214085621808408420,0x10508422b08f222c889120a158479116444884205944d25513d038d2cc2012890071851030828b0481651349544f40e34b30800a2411c61440c20a2c020,0x4142108ac43010f222c889120a108459115886021e44488220,0x20c2052f48a54a2299082451c79859a48610e32ca8200a20526194288a642091471e61669210638cb2a0802881498450a2291082651c79661a48200e32ca8610a2051e094288a442099471e59869200238cb2a1842881478050e846a1144448544d141220e3cd2cc2890d5087185101002870c81d08d42288890a89a282441c79a59851212a18e30a2020050ee846a114444842205124504ce3cd2cc2012890071851030827b0481449141338f34b30800a2411c61440c209ec020,0x19214985521e945a5129446833084c2c909242930aa423c84548a15a5529566149850e0c7108a9142b4aa52acc2930a1410e083064852615487a516944a5119,0x484a1308522b30b2420489118a15a5498512152450914585203142b4a930a242a48a1228908408a841a14845611e445911195124533c638d40a30b2480551c01440c20a6c11845420d0a422b08f222c888ca892299e31c6a0518592400a8e08a206105360685a855847911644464018,0x26a12086291e0866114844893109482120b083b10b4831209082b419026a12086291e0866114844853089482120b083b08b4831209082b49a86291e086611484484220,0x3442b10a7229488522b2884a291084422c65166a1a2148854914245588408014,0x21958552a456916a446912659455349140938d30f2ca2011c6140103082a7049165154d245024e34c3cb2880071850440c20a9c024,0x49424b0b0c2c88ac228888d2a9a4a1e81289a718594300b0e4022881841558030aa89267a04a269c61650c1ac39010a2020055618c2aa2499e81289a718594304b0e4062880801558430a6456116984991484421125,0x169192452810a07841210568b08a42210892a89a48a051e49c61a58e42a30a2061020055e392289a48a051e49c61a58c42a38a2061020055e31226a248a079471261a5aa40e30a2061020054699224a268a079471261a5aa40e30a202006105469123a452915851295124504cf38a34c2c12480071851030829f04a144914133ce28d30b0092011c61440c20a7c02851345048f38a34c2c32480871851010029f0ca144d14123ce28d30b0892031c61440400a7c228,0x228b3a2c28ec83320ac82b4e856a15664559129,0x4d0b0c223094a2cd0f4a35289109a161844616687a51a94488120,0xe886a2144840955134504803ce34c2c52961092071830810aec5007443510a24202aa89a282401e71a616214b0a49038c18408576e886a214484044005544914133ce34c0c02ca0892071851010adc3005544914133ce34c0802ca0c92071851010adc200,0x109526850d16144a65528488452a94b02a80aa348d522548ad225419008a552960550154691aa44a915a44a8220,0xf50a9425088223430aa2244aa89229927a069c61640452c18e30a202005861102aa268a449e81a718590294b0838c1840801618a40aa89a29127a069c61640852c28e3061020058621014115685251094441125,0x1520ad229488522a489482b4e0858215a448214a442911d,0x385161456812145a814a042815a42caac2a30a0c2940a54aac1615a9052150854a41255544d14903c938d30b2881471060c20400b2c5245544d14903c938d30b2881071460c20400b2c424,0xb02a40a1029738156054815491424564847872c702ac0a902a922848ac908d0c5801958116a452910a44811295544d14903ca38d3092c52041c60c20400b3c5285544d14903ca38d3092c42051c60c20400b3c428,0x34829208482aca41524509179052415421161550d20a482120aab9112445a814a04281420569482a48a122f20a482a8422222a289a482279469c62a49640a20e306102005a64aa289a482279469c62a41648a20e306102005a642a1a9142452410907901240568d20a482120aaa2a26920794a9a71859240e30610200a2058e4aa22a26920794a9a71859048e30610200a2058e42a22a89a892089e51a7185aa49028838c18408015fa6a89289a089e51a7185aa49028838c08018415fa4a8295134903d128d38c2c5109207183081002b314a144d240f44a34e30b1052481c60c20400acc4285124113d328d38c2c10092051071830829704a1449044f4ca34e30b0012481441c60c20a5c0285134113d228d38c2c3089205107181002970ca144d044f48a34e30b0832481441c60400a5c228,0x248a041e71869649438c288a2618408016ba48a079071469859238ca262881840801398e5092281e41c51a61648c3a898a206102004e63143911244485245038f20d30b2891531071830810026b1481c8892224292281c79069859448898a38c184080135b9112444844204903ce44d30b288241007185103082430481240f39134c2ca2090011c61440c2090c0204913ce40d30b288243087185101002430c81244f39034c2ca2090831c6144040090c220,0x40f38634b30a2091c5112443081002db72224888ca071a78c5985104823a200a2061047608c3911244465038d3cb30a1882401c11440c208fc01840f34e2cc2862090c70851010023f0c6103cd38b30a1882421c314404008fc218,0x103ce34c2ca2481c61440c20400b7d03ce34b30a2061c91440c2040077c718,0x2d023408283c40d102c40c902aca9956810507881a205881564d508d0b0a30289423c88d2223a5a046819204141e206881620558b10ad0bc42d10b53082823846858518144a11e4469111d53030c0a1028c0f103440c102ac5885685e216885a9840401c,0xa58562128451119187a11a84449442aca2d08f10b042c8222c2881a215885585e215885421408010,0xa59616554958914244951a947951265954d44504893ce34c2ca0c6207085101002eb0c91655351141224f38d30b2821881c31440400bac224,0x296554954259645891e2460914244a965544d13d229038d30b1c91481840c20400bac728,0xab0a2c229088421480a78871039669851212a322986a0202c905e6a842029e21c40e59a614484a0c8a61aa080b24179a81080829e70e59061a51298432218202c92aa05de9842021e29c39059869448490c9a21ac080aa8179a41080a21e71058e69851288432618202aa2c905de8841485421556145845211084485021428108290a842aac28b08a42210890a0428500106544911561458512140851a290a84290c2912844a2a2888a1408c14854214861489422515144450a00606080b430b0f42350888222a56861211447a11a84444b40a303d10d442910c24294448448158046010407a01a806101564520b40a103d10d442b10c242a25a07a21a8852218485245102b430908a23d08d42222e906a41214053ce1c42cc348289193443081014482e70b430b08823d08d4222a8484511e846a111110802d0c2c3d08d4222ae946a511d4043ce2052cd3072891944c3081012442e742c3d08d4222088a98811287a41a904850908843d08d422221087a11a8444451c,0x308b04b2c8c322b088f11a145845219086651965644560844841c,0x2561948561185851614845111165544854d03d138d30b2892061c3096101002fb0c512b0ca42b08c2c28b0a4228888aaaa242a681e89c69859449030e106b0808017da52158465618585211444454214,0x1a454911a058814107841a105589108443d22d48b122c8c20c0aa069152446816205041e106841550d22340d30bc20d082ac4884221e916a4589164610101508d2b22b292f22a32a269224a031a61e71650e290a8818408017f90918445111e216591824494518,0x62114858514446051e44488910b2a24a8a8a2090f2a342890a20409012612884121e216485a88408020,0x1a56894a251a44510f1d018a2ce30d2480404830965544c307046111443c740628b38c3492000520c25955130c1c0184451101cf18a2ce30d2480c24810165544c3070c6111444073c628b38c3492020d20405955130c1c2180342d10a0423089442221a4689106079416505041a5045415a108a9208483522848b24089029c9ac01a56214a25a21465114f1c440628b38c3492000554830944c2ff00601100342d10a04230894422288a78e81c61459a48801030290612898606008222a039e71851669220640c124080a26181862088a80e79c61459a4881103069020289860610809210245411e586961150c02440ac03c80d202080ab06012205601e4069010405449208483d10d442110c9029a0907a21a8842219205344141242048a823cb0d2c22a8555251e6969a51d,0x16411904601e506941650510156410ab208c83ca0d282880ab0ea896459818605a415947841a10544cc0c302d20aca3c20d082a21957865a19566121,0x53024c0f103440a1024a0ab18452117881a2050812505584542442110a4a3d28d4a31288ab981a604981e206881420568ad2a34ac40f10344090982848842214947a51a946251151680aa148fd5a1468621108474119045411121c5a02a86fc491d246491494495414,0x4429108c23c88d2228888b12258244911e1868611d,0xd30a423088c8c3d08d4231088d12210884985e216885421408018,0x92182449119987861a1847955134873d138d40c2ca2462161440c20400c6c61c12430489223330f0c34308e822118c7931a4c513148840941c,0x289a48a049e71859a5103aa30a2061020063e8915251e916a45255124504cf24e30b34a2011c018510308317049144914133c938c2cd2880070461440c20c5c024,0x56851a19487911644459c42cb23048a1224c30a15a14686521e44591115,0xa48ad02320c883cc8d322a20ad3991a6450911d,0x65860612487961a5850611a40c2490f2c34b0b2c23490c09255497961a58506121]
private theorem tf_ok4 : verifyRange 23 280 tf_gt 157 tf_s4 = true := by decide +kernel
private def tf_s5 : List Nat := [0x3482480f483520c882220ab1845e906a41910558454222a480f483520b482220ab1aa85a47a41a905a41494503cd11230b24e2872141954c50c20400cbd4482d23d20d482d20a4a281e68891859271439098caa82861020065e6907a41a905253483482480f483520c882220ad1691e906a41690525140f10530b34948e2872141954c30810032b5121140f10530b34948e2872131955030810032b4d20482a223d22d48ad2288422a2a411055a444054a2d23ac2cb0aac28ac244b241691d516545551456122552059292251bfa445111108761198456111552228888843b08cc22b088aa29058451114287a11a84444898c843d18d4630908b1691e906a41d906441517483520ec83220a8a425e8d6a35213440b08a222850f423508889091e916a4525,0x1a4498191056912247981a605489129043cc8d3223a4895091e64699119,0x522448aa82820ea832a0c522ac2045225e6869a121,0x1051a487951a54498cc2ac43210f30b4c2cc420c09219855886421e616985988408024,0x134944503ce30d20a2c91c61440c25950400cfca28f3034c0c902a28485a418507a41a90514158055865028a3cc0d303240a8a49a281e41871a51648ea0c28818408019da4a06485a41e906a41214d14123cc38834a2c91c11801440c20cdc1204d14123cc38834a2c91c01811440c20cdc020,0x1408ca82a08f2834a0c882ac4e85951d547951a546451164551408ca82a08f2834a0c882aaa817905a41494a50b2a22a8a8a3ca8d2a32288b28159047945a51444424,0x2d22540c902a40d123d40d502ac89145219145511e916a45a444787542d22540c902a40d123d40d502aa8146921e54695121,0x1303cc0d303240a9024a0ab1645e606981260648125055885404c2a90b4a3d28d4a31288eb981a606481520558e90a103422f3034c0930ca8e6069819205481552c8aa40f3034c0c902ac6247985a6168915444848543470130aa42d28f4a3528c4a23ae6069812606481250558a8ea1c61ff5114261d11644581049865473034c093032409282aa5917981a604981920494156240b022e9232488922a889090a8098552189447541c,0x1109222910b422308f2222c48968a12184821e18509125,0x2521e445911124a43c88b222241082085948791164444861042ca892aa22888ad23488ca225470815254496591824509125,0xa88a222cb0ca223c8215511444596194447831c410aa88a222cb0ca223c10e11255185521948512126092b4c2b30aa10cb2a8c28706481256985661542196551850a0890e1c,0xd422d0aa42890ca4204aa68a4020a1e71a61650a48242c20e306106b628006a1168552144865210155345201050f38d30b2842412161471830835b510ac42ca42022002a9a4a2089e71a61638051231008a206106ae3802a9a4a2089e71a61630051239008a206106ae30008c162049419646091e5056841884c3c98d062a18a442149ac1a314947a3188c4a4e5524544cf40a2cd303008242047185103530ca0e5524544cf40a2cd3020082430471851035308a0e00,0x15254285a4109066a1828488c82a843288d0ab22a850b5088908401a854a1a94615145466a189452511d,0x248b483020a0832c8f483120a482b485954110495691a046411255544d24113c938d30b20a1461c40c20400d8c5245544d24113c938d30b20a1061c50c20400d8c424,0x495461908542126092acc2a8432cad30a8c287064812559855086595a6151850a089024ab30aa10cb2bcc2a30a2c292049566154219657985461448424,0x1521948489551245320f40e34c2ca0c95821c61440400dac3202a4329090aaa248a641e81c698594112b0638c2880801b595219484842205544d148f40e34c2c814a2441c60c20400d9c5205544d148f40e34c2c810a2451c60c20400d9c4205544d244f40e34c2c81ca2461440c20400d9c7205544d244f40e34c2c818a2471440c20400d9c620,0x72c3490ab22c90ca2234e5869215645921944468218,0x149659182450912a5955114d240f28e34c14b2481841c30810037314a165544534903ca38d3042c92061470c20400dcc428,0xad0c8422108115a19084421022001218a3d140934c38b0c01d60811444c85540ddc30048628f45024d30e2c2007583045113215503770801218a4113c934c38b1401d61010c24c85540ddc50048629044f24d30e2c40075850430932155037710004a90c5207a269261c582380288184990aa81b7824890c5207a269261c580382288184990aa81b780489223147a069261c586384288990aa80801af86489223147a069261c584386288990aa80801af844892231481e69261c58a388184990aa80801af8a4892231481e69261c58838a184990aa80801af88484287a11a8446522903d118d30e2c90475001440c24c80d3c1182143d08d4223291481e88c6987164803a808a2061264069e4287a11a844640184843d18d462898812421e8c6a3144c4189004843d18d46289882a421e8c6a3144c404850f4235088ca230e916a452974a3528c8a2c208882ac5a84a0184051011287a01a8056915474a3528c8a2c208882aae846a111948840f44d30638a2c90470051030944c34b046122103d134c18e28b2401c11440c25130d2c0182b42490c843d18d4620456864214207a31a8c4194002b42490c843d18d4620256864214107a31a8c418ad09243210f46351880a600ea16a856514761254461d10d44309090a481e89009a7185163123a89802881841a389219087a45a914141207443510c242429207a240069c61458c48e9a808a2061068e8487a21a88484490c843d22d48a02010248a078e71461669231098a206102006869447a45a9158511d1c80628,0x4503ce30b34a1894881c51030810037b74235088ca279c62059a50c09240038a2061066608c2279c62059a50c01240238a2061066600c15a14686121048408ad0a342c40824344083060056851a184841210144738640f24b34c2820084830551445130c9c2004473c640e24b34c2850084840550c25130c9c5004473c640e24b34c2840084850550c25130c9c4000b43d08d4223288e79c8123166985100a400a2061289864608c2239e72048c59a614400902288184a2619180308487a51a9447513ce4071892cd30a2014944c01440c20c4c4088b43d08d4223208e2121e946a511d44f3901c624b34c2880124d4045103083130143d28d4a23a1684411e846a11190071140f38824c18d28b1d24c51030810030f4222888f44b512b2a24230e3845a1149513ce40c24d2ca2060470051030830b049113ce40c24d2ca2060070451030830b0090818,0x2079c6984965103a230a206102006fe2540e34c3cb24a0481c0185103082f70491038d30f2c92802070461440c20bdc024,0x2422281c68e59879251098c28610202aa063e86856214845511e4469111149140e10734b30f24a2064d41430810031718410d0ac42908aa23c88d222224896151e6869a11d,0x39a5a694595265064d240e44934c3cb2842071430810165431b1090a48ac22a08f2c34b0c0c232698652106058412107921a4852415604c3110a442a9084a3d28d4a31288a923052456115047961a58606119,0x4243d08d4222888d08411287a41a904981184243d08d4222888c84411287a41a90499d08d4222888c803069456519045441e846a11610568340f40b502c20a920b082a4a2c21215a57a11a8445111924600d0c2c3d08d4223a9207a239c4186945920a632800a2061071608e01a18587a11a84475240f44738830d28b2404c65011440c20e2c0d0f4235088e80381a07a11a84561184458415203430b0b08bd08d4223a8485845e846a11191871d28d4a24292079a89c61059409230038a2061070e0902481e6a271841650048c08e2881841c3804092281e71269061650e98c28818408018798816117a41a90494720,0x12a2228b243ca8d2a32288d1121a8452118487911a44611111,0x2a050247905a4161051a44a9228f2a34a88b1585e956a558845211121050528,0x484a148b2224c4a54295a914a45918438324252a14ad48a522c8c21411212950a57a45291646116149094a852bd22948b2308908480a45911e906a41290544b08a2228d0f423508d222349a2824a0e79a714616302490b2a00a2061072e08c268a092839e69c51858c01242ca822881841cb80302415111e916a4529147534503d250d38728c2c904854018510308393047134503d250d38728c2c90085411851030839300707500522c88f4835209482a224a5132cffa89986907fd1a15845111e846a111a0d03d10d442d10b083220ad023024a5132cffa89986907fd1a15845111e846a11190d03d08d422d08b083220ad092944cb3fea2661a41ff5845685e846a1119006088a8522c88a8a6a04247a45a91529129,0x19845615084a51e946a518944784a2c042b08f30b4c2b30a2420e066115854212947a51a9462511d04c22b0aa42d28c4a2490f4a35288d1615198542189447551c,0x6615084a51e946a51894498b10f30b4c2b30a4a2c0420401214212947a51a94498b10a043cc2d30b0108302485885021e61698580840802438907a04ac6a3f984421158474119044411221e812b1a8fe61158474119044411220881624,0x2690c8a071469e598412a0e288184b2a0801d191114687a11a84465345048e18a34f2cc2090545470051030839f0460888a343d08d422329a282470c51a796610480a2a3822881841cf91114687a11a844640182142890c843d18d4628988310a14486421e8c6a3144c404888a343d08d4223290c3a45a915691294d245038f28d30b2062471440c20400d0c628,0x14831488523448ed03340ad05a12546451e54695125,0x540bc82d20ac889509515147951a546451644478628,0x49882c2810f2e34b8c8e2044e576a19a8615125,0xaa89a48a059e71a61252c40e30a206102007468697905a4152912d,0x130a843d28d4a2528930a515087a51a94498224128a108f30b4c2930b01091026109448518897a51a9449812004c212890a3112f4a352893004041216150986015508499624]
private theorem tf_ok5 : verifyRange 23 280 tf_gt 204 tf_s5 = true := by decide +kernel
private def tf_s6 : List Nat := [0xa1e946a51264d22103d124d38c2ca0d6087185115501003bb0c90050f4a352892a691081e89269c616504b0638c288aa80801dd80a1e946a51250891344840f48d38b30904a007185115503083b70491344840f48d38b30900a047185115503083b70091090f4635188a620412844611107a41a904a82004242b4af4635188a620450000a1e946a51254932103d138d24c2c32821c61445540400ecc3244932103d138d24c2c22831c61445540400ecc2244891d08d422426117a51a94499345440f48e34920b30a0401c61445950c20cfc1244d15103d238d2482cc2800471851165430833f0090bb2b10bd40d502c20952448e886a219485841514d140f49404d3882cc24a595007185103083af4242410b10bd02d40a0a0a83a21a88652161054534503d250034e20b3092955811c61440c20ebd290f443510b082a284848216217a05a814040500522d00c202080a523d00d402b49487a21a8854514d03d224d39420b301295007185103083ab054114d03d224d39420b300295047185103083ab014052af4a3528a8a24a8a681e91069c4966140a800e30a20610676092229a07a441a712598500a0238c28818419d80488a81240e846a11214d240f35138b3080ca0891c61440400e9c3204d240f35138b30808a0c91c61440400e9c2204d140f35238b30804a0091c61440c20e6c1204d140f35238b30800a0491c61440c20e6c020,0x248a079c6946164a640e30a2061020077e294903ce35128c2c12402071851030838f04a1240f38d44a30b0090481c61440c20e3c028,0x328ad02340c502ca0a282b28a4a2128ad1a6556851a1a284a65594545121,0xd108c429c8b4a2128ac42910911245a516a515915621694438320,0x69955a1a284a655945451265944d25514093cd30e2ca0481c6005103083cb0491651349545024f34c38b2802071811440c20f2c024,0xaa89a44a281e71869650e40c2ac2061020079e53948157a4469160556912555349445024f38c34b2870481850040c20f1c12455349445024f38c34b2870081850440c20f1c024,0x5282ca0ad0294085024a0ab3a01680562148842218484a015a1d514a0b282b40a5021409282aa76455914644191e844a111a18812aa87fc58156051810604a41295150b28a4a21289281e15386461654495164448944914c840734f24e30b2815465801440c20f3c12003c2a70c8c2ca892a2c8890a89229a039a79c498590014a8c08a206107a6010289a292039a79c498590194a8c10a202007a6190289a292039a79c498590114a8c18a202007a6110294590456854a14285284474724,0x3c43430b222488911e21a1859112444886203c42c88b50b4309222442901e216445a85a184911221080f109222cc2ab0b430b222441901e2124459855616861644488220,0xa2692242079a61c59448e32ca8a206102007b6788686129455516444911213442310d282aa0ac431108442890ab0c4078868612945551644491121,0x51349140f38d30b289207185103081003d74d44913d038d24c2ca2061c5103081003df4c91251344f40e34930b2881871440400c20f7d224,0x2e617884a5125459112444994a0ca833108c431108442890ad1048b985e212944951644491125,0x14e56055e9120562910a44a852a9142850b4ab2d094a2428910a5029548a14285a559684a51214488428,0x52824a0ad023408502ca0ad0c54a59443eac08b030c08302ba09728b059446510944a40f0d442a70b2a24a89a224caa89a29107207946984885ac28e306102007d62122aa2692241c81e51a612396b0c2881840801f58e48aa89a489072079469848c5ac38a206102007d63122945d0456851a142856844848285525134503ce28d30b2481c60c21440400f9d2285515134903ce28d30b2481440c21c60400f9d128,0x2c82320a482120ab3905591464549142456444911262550b208c829208482aa8a882691c79461a5aa41218408038c2881f7a2a88288a691c79461a5aa41218408028838c1f7a0a89a892281c7946985aa41238c2881840801f7a6a89289a281c7946985aa41238c2880801841f7a4a82951349044e3ca34c2c5209107183081003e314a144d241138f28d30b1082451c60c20400f8c42851349140e3ca34c2c7209185103081003e31ca144d245038f28d30b1882471440c20400f8c6285114124ce3ca30d2c1209003087185103d704a1445049338f28c34b0082410c21c61440f5c02851141348e3ca30d2c3209081007185103d70ca144504d238f28c34b0882430401c61440f5c228,0x1a91a1058415a052810a048415a42caca89222cc2ab0a522932ab04285a112915611484421121,0x5a4469146464515904641490424156414a482a1a2d42b20ab488d224c82a16911a4519191456411905241090554ad2a34a2b288ca3c8caa3228b22a42a268a44a041e69c59850828c3aa1840801fb8905444588564156911a4494420,0x2f223c8a3232a8b482b208c829208482b457951e515944655a4655191459552955449141328f38d2cc2422071851030400fdc228,0x57951e5159446595464512e2f423d0a342d22ac8a322848a0c09617a11e851a1691564519142450200b0bd08f428d0b48ab228c8a9228706585e847a14685a45591464549142822c,0x29428508a42210b2a24888d195124452850a1468018,0x5a446912e5944554d240b3ce34c24804a1c51001830840704b165115534902cf38d3092002871440460c2101c02c,0xa262a48a071a79859449038c20612ca820081656851a1158446164445544c529244e40d2cc3c81c91060c2595040101cc42ad2234894882856851a1158446164445544d149034f38c2c62852472040c20400fec614,0x56851a11584461165121103d338d44c2c500a2480471965430840b005144c440f48e35130b1432892021c6595040102c3145131103d238d44c2c508a2480c71965410040b085144d21103cd39130b1482891c65950c2040100c8142b428d08ac22308895a1468456111848811651210540f39334b311289001207196543084070050ad0a3422b088c24408aa892681e21a7226162905120aa38c006107fe40a022056851a115844611151240f4d138d30b1002892050471830840f004144d03d244e34c2c40ca2481421c6040103c31051340f49138d30b1022892050c71810040f084144d21503cd39130b1082891c65950c2040100cad0a3422b088c22aa249a078a69c898588414482a8e3001841ff822856851a11584461155123d04cd44e30b20510024a047183083fb005144cf41235138c2c81440c92821c60400fec3145133d048d44e30b20510224a0c7181003fb0850810,0x6a4694165056814a042812505686204aca9ff660458156051810604a412a5560b52cac2d28aca292884a24aaa89a48a039c79269859442c30a2061020079ea51442190456854a14285284474724,0xb3acac2d28aca232884a24ca514461d0456851a14285684488824,0x12a8b482b208c829208482b4a2a9a48a079671a6144ac40e30a20610200836a2c26aa892281e59c698512b1038c28808018420da6b0e855a41285564149042415a4560b48b2aa5aaa49a282879671869409240038c18428820b8258aa49a282879671869401240238c18428820b8058aa4a2282679671869419240438c08028820b8658aa4a2282679671869411240638c08028820b8458a4459116a0565124452810a05692a8b342ad0a3420d0944254aac1a45e845645491424528446462c,0x1a915a446912e5944d245540f2ce30d04a2481c01851030840704b165134915503cb38c3402892070461440c2101c02c,0x52850a115844611a5944d141548f38d30600b28704920510308423006165534505123ce34c1832ca1c2248144040108c3185954d141448f38d30608b2870c9205101004230860b428d0a942850a3428c16851a152850a1468418,0x2b42a50a1422b088c22108514a1428456111844212204381082b42a50a1422b088c22108494a142845611184421210438ad08842b428d0a1200415a152850a11085941210438808,0x2b42a5088c22108915a152844611084482102b42a5088c2210ad0a2408815a152844611085685120040ad08842b42a50a2458804615a146854a1448a10,0xaa89a489e81671a6144ac39030a2061020085e0a452912d55449140f4cb38d3032890881c614404010ac32c55449140f4cb38d3022890c81c614404010ac22c,0x6544a9549345050f28e30d04b5890081c60c214410bc12832a252aa49a281ea1c61a50058249038c1842882198050aa4a2281e99c61a50658449038c0802882198650aa4a2281e99c61a50458649038c0802882198450aa89a489e52069c6105ac48e30a2061020084e4a142856544a48285544d240f44e34c2872c62481440c2040107c7285544d240f44e34c2862c72481440c2040107c628,0x289a48a079671a6144aa40e30a2061020086e4a442912d5134903d138b34c14a2442071830810041314b144d240f44e2cd3042891481c60c2040104c42c,0xd28aca292884a254a5164116a556854a14285284498928,0x59551349140f38d30b2892071851030810043f55651349044f28e34c2c8247185103081003db54a145954d24113ca38d30b2091c61440400c20f6d428,0x3259551245340c3ce34b14a1092071830810044314c165544914d030f38d2c42852481c60c2040110c43059551345240c3ce34b1ca189205103081004431cc165544d149030f38d2c62872481440c2040110c63059349445540c3cd38b04a0092030871851043f04c164d251155030f34e2c02812480c21c614410fc03059349545440c3cd38b0ca0892010071851043f0cc164d255151030f34e2c22832480401c614410fc230,0x4a44291325955124504cc3ce3452c42892071830810042714c1655449141330f38d10b14a2481c60c2040109c430,0xb944d240a3d138d30b1052485951c60c2040112c42c51349128f40e34c2c71892165451030810044b1cb144d244a3d038d30b1872485951440c2040112c62c51141228f4ce30d2c10092165430871851044b04b1445048a3d338c34b0012485950c21c6144112c02c51141328f48e30d2c30892165410071851044b0cb144504ca3d238c34b0832485950401c6144112c22c51349140a3ce34c2c92165471851030810044724b144d245028f38d30b2095951c61440c2040111c82c14a89a481e89471a60a5aa21240e3061020086e2940a544d240f44e34c2842c52481c60c204010ec4285134913d038d30a1cb1892051030810043b1ca144d244f40e34c2862c72481440c204010ec6285114123d338c34a04b0092030871851043b04a1445048f4ce30d2802c12480c21c614410ec0285114133d238c34a0cb0892010071851043b0ca144504cf48e30d2822c32480401c614410ec22851349140e3cd3092882c7185103081003f324a144d245038f34c20a24b1c61440c20400fcc828]
private theorem tf_ok6 : verifyRange 23 280 tf_gt 239 tf_s6 = true := by decide +kernel
private def tf_s7 : List Nat := [0x68c40a2185944861020248a899c3a07889e1534810c2c614a2504cf0c20404913870efd0140a9a40861631448a7a018408092270e1e19e2868c21859051229c3861020248a07878670a1a30861641448a39c18408092281e1e18e2868c40859851228200612489c3a0785b608a1a31021661448a00218492270e81e16d802868c40861651228610202489c3a0785b618a1a31021859448a10608092270e81e16d84281134830b18428940544f0c20403870dfd010089a41858c51221e2a018408070e1c19e2068c61641448870a386102020787067081a31859051220e29c18408081e1c18e2068c41651848220028611c3a0785c60881a31059461200808a18470e81e171802068c41851648620428201c3a0785c61881a31061459210818a08070e81e1718420193482ca18c24100f1440c2387062c1180c9a41651848c00228818470e097803069061459230610a20201c3825e18c1a41851648c10628808070e097843069061651230a20610201c3825e28c1a41859448c20a18408070e0978830213462ca20c2410071440c23ce062d448b1223269651031848009c38a2061002e00c2891624464120,0x818408a68c40e51261622985400c20442c530620728904dcb140040810ca1491881cc2c1372850010204324528620730b04dc9140040c108814718a24c2c137205001030421c520628930b04dc714]
private theorem tf_ok7 : verifyRange 23 280 tf_gt 276 tf_s7 = true := by decide +kernel

private theorem tf_all {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ctx : Context G 280) (hN : Fintype.card V ≤ 23) :
    ∀ eid < 278, ∀ gb, tf_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False := by
  have h0 : ∀ eid < 0, ∀ gb, tf_gt.get eid = some gb →
      let g := decodeGoal gb
      let res := buildInitE (1 <<< g.k) g.edges 0 0 0 0 g.exact3
      let X := buildMask g.nonedges 0
      ∀ f, Labelling G g.k res.1 X res.2.2.1 res.2.2.2.1 res.2.2.2.2 f → False :=
    fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := verifyRange_sound ctx hN 0 tf_s0 h0 tf_ok0
  have h2 := verifyRange_sound ctx hN 41 tf_s1 h1 tf_ok1
  have h3 := verifyRange_sound ctx hN 83 tf_s2 h2 tf_ok2
  have h4 := verifyRange_sound ctx hN 119 tf_s3 h3 tf_ok3
  have h5 := verifyRange_sound ctx hN 157 tf_s4 h4 tf_ok4
  have h6 := verifyRange_sound ctx hN 204 tf_s5 h5 tf_ok5
  have h7 := verifyRange_sound ctx hN 239 tf_s6 h6 tf_ok6
  have h8 := verifyRange_sound ctx hN 276 tf_s7 h7 tf_ok7
  exact h8

private theorem gen_hr2 : ∃ gb, gen_gt.get 194 = some gb ∧ decodeGoal gb = d4Tri2Goal := by
  refine ⟨(gen_gt.get 194).getD 0, ?_, ?_⟩ <;> decide

private theorem gen_hr1 : ∃ gb, gen_gt.get 195 = some gb ∧ decodeGoal gb = d4Tri1Goal := by
  refine ⟨(gen_gt.get 195).getD 0, ?_, ?_⟩ <;> decide

private theorem gen_hr0 : ∃ gb, gen_gt.get 196 = some gb ∧ decodeGoal gb = d4Tri0Goal := by
  refine ⟨(gen_gt.get 196).getD 0, ?_, ?_⟩ <;> decide

private theorem tf_hr0 : ∃ gb, tf_gt.get 277 = some gb ∧ decodeGoal gb = d4Tri0Goal := by
  refine ⟨(tf_gt.get 277).getD 0, ?_, ?_⟩ <;> decide

theorem r6h2_gen_bound (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v, 3 ≤ G.degree v) (hhi : ∃ v, 3 < G.degree v)
    (hHind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 4 ∧ c.length ≠ 8) :
    21 ≤ Fintype.card V := by
  have hctx : Context G 272 := context_of_gen hmin hHind hcyc
  exact d4_gen_card_ge_of_roots hctx hhi gen_hr2 gen_hr1 gen_hr0
    (fun hN => gen_all hctx hN 194 (by omega))
    (fun hN => gen_all hctx hN 195 (by omega))
    (fun hN => gen_all hctx hN 196 (by omega))

theorem r6h2_tf_bound (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin : ∀ v, 3 ≤ G.degree v) (hhi : ∃ v, 3 < G.degree v)
    (hHind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      c.length ≠ 3 ∧ c.length ≠ 4 ∧ c.length ≠ 8) :
    24 ≤ Fintype.card V := by
  have hctx : Context G 280 := context_of_tf hmin hHind hcyc
  exact d4_tri0_card_ge_of_root hctx (by decide) (by decide) hhi tf_hr0
    (fun hN => tf_all hctx hN 277 (by omega))

end H2Certs

end R6H2Cert

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R1_H2_R1.H2 :=
  ⟨R6H2Cert.r6h2_gen_bound, R6H2Cert.r6h2_tf_bound⟩
