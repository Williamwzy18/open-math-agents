import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Step Erdos677.erdos_677.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1
-- Credit: @Williamwzy18
-- H1 := forall m n, 300 < m -> m <= 600 -> 18 <= n -> n + 5 <= m -> (n + 3) % 3 = 0 -> (m + 3) % 3 != 0 ->
--   (n + 3) % 2 = 1 -> (m + 3) % 2 = 1 ->
--   (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) != 3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))
-- Method: bracketing between consecutive values of fiveProduct, verified by kernel computation.
-- (Hypothesis H2 of the same reduction, 600 < m, is not covered here: there n is unbounded.)

private def fiveProduct (n : Nat) : Nat :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

private theorem fiveProduct_mono : Monotone fiveProduct := by
  intro a b hab
  unfold fiveProduct
  gcongr

private def lowerIndex (target : Nat) : Nat -> Nat -> Nat -> Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if fiveProduct mid < target then lowerIndex target fuel mid hi
    else lowerIndex target fuel lo mid

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedBrackets :
    forall n : Fin 596, 18 <= n.val ->
      let target := 3 * fiveProduct n.val
      let k := lowerIndex target 10 0 1024
      fiveProduct k < target /\ target < fiveProduct (k + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro m n hm hm600 hn hsep _ _ _ _
  have hbound : n < 596 := by omega
  let k := lowerIndex (3 * fiveProduct n) 10 0 1024
  have hbracket : fiveProduct k < 3 * fiveProduct n /\ 3 * fiveProduct n < fiveProduct (k + 1) :=
    checkedBrackets ⟨n, hbound⟩ hn
  change fiveProduct m ≠ 3 * fiveProduct n
  by_cases h : m ≤ k
  · exact ne_of_lt (lt_of_le_of_lt (fiveProduct_mono h) hbracket.1)
  · have h' : k + 1 ≤ m := by omega
    exact ne_of_gt (lt_of_lt_of_le hbracket.2 (fiveProduct_mono h'))
