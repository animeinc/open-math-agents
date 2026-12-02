import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2
import Mathlib

/-! Classification of the middle six-point packet. The four central turns leave sixteen Boolean choices. Fifteen packet tests and a pair of opposite four-chains eliminate all but the listed profiles and their reflections. -/

private def classes : List Nat := [524289, 524291, 524295, 524303, 524307, 524311, 524319, 524343, 524351, 524415, 524927, 525183, 525311, 786435, 786439, 786447, 786451, 786455, 786463, 786959, 786975, 787039, 787071, 787295, 787327, 787455, 819219, 819731, 819739, 819743, 819803, 819807, 819839, 820059, 820063, 820095, 820223, 918367, 918399, 918527, 951135, 951167, 951295, 967551, 967679, 971775]
private def packetOK (a b c d : Bool) :=
  (a==b && b==c) || (a==b && c==d) || (b==c && c==d)
private theorem packet_ok {a b c d : Bool}
    (hp : (a=b ∧ b=c) ∨ (a=b ∧ c=d) ∨ (b=c ∧ c=d)) : packetOK a b c d = true := by
  simpa only [packetOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,or_assoc] using hp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part0000 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true false false false &&
     packetOK true false x024 x124 &&
     packetOK true false x025 x125 &&
     packetOK false false x034 x134 &&
     packetOK false false x035 x135 &&
     packetOK false false x045 x145 &&
     packetOK false x024 x034 false &&
     packetOK false x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(false && x145 && !false && !x235)) = true →
    ([true, false, false, false, false, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, false, false, x134, x034, x124, x024, false, false, false, false, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part0001 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true false true false &&
     packetOK true false x024 x124 &&
     packetOK true false x025 x125 &&
     packetOK false false x034 x134 &&
     packetOK false false x035 x135 &&
     packetOK false false x045 x145 &&
     packetOK true x024 x034 false &&
     packetOK true x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(false && x145 && !true && !x235)) = true →
    ([true, false, false, false, true, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, false, false, x134, x034, x124, x024, false, false, true, false, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part0010 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true false false false &&
     packetOK true false x024 x124 &&
     packetOK true true x025 x125 &&
     packetOK false false x034 x134 &&
     packetOK false true x035 x135 &&
     packetOK false true x045 x145 &&
     packetOK false x024 x034 false &&
     packetOK false x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(false && x145 && !false && !x235)) = true →
    ([true, false, false, true, false, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, true, false, x134, x034, x124, x024, false, false, false, false, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part0011 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true false true false &&
     packetOK true false x024 x124 &&
     packetOK true true x025 x125 &&
     packetOK false false x034 x134 &&
     packetOK false true x035 x135 &&
     packetOK false true x045 x145 &&
     packetOK true x024 x034 false &&
     packetOK true x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(false && x145 && !true && !x235)) = true →
    ([true, false, false, true, true, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, true, false, x134, x034, x124, x024, false, false, true, false, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part0100 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true false false false &&
     packetOK true true x024 x124 &&
     packetOK true false x025 x125 &&
     packetOK false true x034 x134 &&
     packetOK false false x035 x135 &&
     packetOK true false x045 x145 &&
     packetOK false x024 x034 false &&
     packetOK false x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(true && x145 && !false && !x235)) = true →
    ([true, false, true, false, false, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, false, false, x134, x034, x124, x024, true, false, false, false, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part0101 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true false true false &&
     packetOK true true x024 x124 &&
     packetOK true false x025 x125 &&
     packetOK false true x034 x134 &&
     packetOK false false x035 x135 &&
     packetOK true false x045 x145 &&
     packetOK true x024 x034 false &&
     packetOK true x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(true && x145 && !true && !x235)) = true →
    ([true, false, true, false, true, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, false, false, x134, x034, x124, x024, true, false, true, false, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part0110 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true false false false &&
     packetOK true true x024 x124 &&
     packetOK true true x025 x125 &&
     packetOK false true x034 x134 &&
     packetOK false true x035 x135 &&
     packetOK true true x045 x145 &&
     packetOK false x024 x034 false &&
     packetOK false x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(true && x145 && !false && !x235)) = true →
    ([true, false, true, true, false, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, true, false, x134, x034, x124, x024, true, false, false, false, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part0111 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true false true false &&
     packetOK true true x024 x124 &&
     packetOK true true x025 x125 &&
     packetOK false true x034 x134 &&
     packetOK false true x035 x135 &&
     packetOK true true x045 x145 &&
     packetOK true x024 x034 false &&
     packetOK true x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(true && x145 && !true && !x235)) = true →
    ([true, false, true, true, true, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, true, false, x134, x034, x124, x024, true, false, true, false, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part1000 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true true false false &&
     packetOK true false x024 x124 &&
     packetOK true false x025 x125 &&
     packetOK true false x034 x134 &&
     packetOK true false x035 x135 &&
     packetOK false false x045 x145 &&
     packetOK false x024 x034 false &&
     packetOK false x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(false && x145 && !false && !x235)) = true →
    ([true, true, false, false, false, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, false, false, x134, x034, x124, x024, false, false, false, true, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part1001 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true true true false &&
     packetOK true false x024 x124 &&
     packetOK true false x025 x125 &&
     packetOK true false x034 x134 &&
     packetOK true false x035 x135 &&
     packetOK false false x045 x145 &&
     packetOK true x024 x034 false &&
     packetOK true x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(false && x145 && !true && !x235)) = true →
    ([true, true, false, false, true, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, false, false, x134, x034, x124, x024, false, false, true, true, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part1010 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true true false false &&
     packetOK true false x024 x124 &&
     packetOK true true x025 x125 &&
     packetOK true false x034 x134 &&
     packetOK true true x035 x135 &&
     packetOK false true x045 x145 &&
     packetOK false x024 x034 false &&
     packetOK false x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(false && x145 && !false && !x235)) = true →
    ([true, true, false, true, false, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, true, false, x134, x034, x124, x024, false, false, false, true, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part1011 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true true true false &&
     packetOK true false x024 x124 &&
     packetOK true true x025 x125 &&
     packetOK true false x034 x134 &&
     packetOK true true x035 x135 &&
     packetOK false true x045 x145 &&
     packetOK true x024 x034 false &&
     packetOK true x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(false && x145 && !true && !x235)) = true →
    ([true, true, false, true, true, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, true, false, x134, x034, x124, x024, false, false, true, true, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part1100 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true true false false &&
     packetOK true true x024 x124 &&
     packetOK true false x025 x125 &&
     packetOK true true x034 x134 &&
     packetOK true false x035 x135 &&
     packetOK true false x045 x145 &&
     packetOK false x024 x034 false &&
     packetOK false x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(true && x145 && !false && !x235)) = true →
    ([true, true, true, false, false, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, false, false, x134, x034, x124, x024, true, false, false, true, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part1101 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true true true false &&
     packetOK true true x024 x124 &&
     packetOK true false x025 x125 &&
     packetOK true true x034 x134 &&
     packetOK true false x035 x135 &&
     packetOK true false x045 x145 &&
     packetOK true x024 x034 false &&
     packetOK true x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(true && x145 && !true && !x235)) = true →
    ([true, true, true, false, true, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, false, false, x134, x034, x124, x024, true, false, true, true, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part1110 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true true false false &&
     packetOK true true x024 x124 &&
     packetOK true true x025 x125 &&
     packetOK true true x034 x134 &&
     packetOK true true x035 x135 &&
     packetOK true true x045 x145 &&
     packetOK false x024 x034 false &&
     packetOK false x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(true && x145 && !false && !x235)) = true →
    ([true, true, true, true, false, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, true, false, x134, x034, x124, x024, true, false, false, true, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem part1111 : ∀ x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true true true false &&
     packetOK true true x024 x124 &&
     packetOK true true x025 x125 &&
     packetOK true true x034 x134 &&
     packetOK true true x035 x135 &&
     packetOK true true x045 x145 &&
     packetOK true x024 x034 false &&
     packetOK true x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(true && x145 && !true && !x235)) = true →
    ([true, true, true, true, true, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, true, false, x134, x034, x124, x024, true, false, true, true, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by decide +kernel

private theorem catalogue : ∀ x013 x014 x015 x023 x024 x025 x034 x035 x045 x124 x125 x134 x135 x145 x235 x245 : Bool,
    (packetOK true x013 x023 false &&
     packetOK true x014 x024 x124 &&
     packetOK true x015 x025 x125 &&
     packetOK x013 x014 x034 x134 &&
     packetOK x013 x015 x035 x135 &&
     packetOK x014 x015 x045 x145 &&
     packetOK x023 x024 x034 false &&
     packetOK x023 x025 x035 x235 &&
     packetOK x024 x025 x045 x245 &&
     packetOK x034 x035 x045 true &&
     packetOK false x124 x134 false &&
     packetOK false x125 x135 x235 &&
     packetOK x124 x125 x145 x245 &&
     packetOK x134 x135 x145 true &&
     packetOK false x235 x245 true &&
    !(x014 && x145 && !x023 && !x235)) = true →
    ([true, x013, x014, x015, x023, x024, x025, x034, x035, x045, false, x124, x125, x134, x135, x145, false, x235, x245, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes ∨
    ([true, x245, x145, x045, x235, x135, x035, x125, x025, x015, false, x134, x034, x124, x024, x014, false, x023, x013, true].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ classes := by
  intro x013 x014 x015 x023
  cases x013 <;> cases x014 <;> cases x015 <;> cases x023
  · exact part0000
  · exact part0001
  · exact part0010
  · exact part0011
  · exact part0100
  · exact part0101
  · exact part0110
  · exact part0111
  · exact part1000
  · exact part1001
  · exact part1010
  · exact part1011
  · exact part1100
  · exact part1101
  · exact part1110
  · exact part1111

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2.H1 := by
  unfold OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2.H1
  dsimp only
  intro h clean t0 t1 t2 t3
  obtain ⟨pk,_,_,mix,_⟩ := clean
  have avoid : (!((h 0 1 4) && (h 1 4 5) && !(h 0 2 3) && !(h 2 3 5))) = true := by
    cases a : h 0 1 4 <;> cases b : h 1 4 5 <;> cases c : h 0 2 3 <;> cases d : h 2 3 5 <;> first
      | decide
      | exact (mix ⟨0,1,4,5,2,3,by decide,by decide,by decide,by decide,by decide,by decide,a,b,c,d⟩).elim
  have p0123 := packet_ok (pk 0 1 2 3 (by decide) (by decide) (by decide))
  have p0124 := packet_ok (pk 0 1 2 4 (by decide) (by decide) (by decide))
  have p0125 := packet_ok (pk 0 1 2 5 (by decide) (by decide) (by decide))
  have p0134 := packet_ok (pk 0 1 3 4 (by decide) (by decide) (by decide))
  have p0135 := packet_ok (pk 0 1 3 5 (by decide) (by decide) (by decide))
  have p0145 := packet_ok (pk 0 1 4 5 (by decide) (by decide) (by decide))
  have p0234 := packet_ok (pk 0 2 3 4 (by decide) (by decide) (by decide))
  have p0235 := packet_ok (pk 0 2 3 5 (by decide) (by decide) (by decide))
  have p0245 := packet_ok (pk 0 2 4 5 (by decide) (by decide) (by decide))
  have p0345 := packet_ok (pk 0 3 4 5 (by decide) (by decide) (by decide))
  have p1234 := packet_ok (pk 1 2 3 4 (by decide) (by decide) (by decide))
  have p1235 := packet_ok (pk 1 2 3 5 (by decide) (by decide) (by decide))
  have p1245 := packet_ok (pk 1 2 4 5 (by decide) (by decide) (by decide))
  have p1345 := packet_ok (pk 1 3 4 5 (by decide) (by decide) (by decide))
  have p2345 := packet_ok (pk 2 3 4 5 (by decide) (by decide) (by decide))
  simp only [show (0 : Fin 6).rev=5 by decide, show (1 : Fin 6).rev=4 by decide, show (2 : Fin 6).rev=3 by decide, show (3 : Fin 6).rev=2 by decide, show (4 : Fin 6).rev=1 by decide, show (5 : Fin 6).rev=0 by decide]
  simp only [t0,t1,t2,t3] at p0123 p0124 p0125 p0134 p0135 p0145 p0234 p0235 p0245 p0345 p1234 p1235 p1245 p1345 p2345 ⊢
  apply catalogue (h 0 1 3) (h 0 1 4) (h 0 1 5) (h 0 2 3) (h 0 2 4) (h 0 2 5) (h 0 3 4) (h 0 3 5) (h 0 4 5) (h 1 2 4) (h 1 2 5) (h 1 3 4) (h 1 3 5) (h 1 4 5) (h 2 3 5) (h 2 4 5)
  simp only [p0123, p0124, p0125, p0134, p0135, p0145, p0234, p0235, p0245, p0345, p1234, p1235, p1245, p1345, p2345, avoid, Bool.and_self, Bool.true_and]
