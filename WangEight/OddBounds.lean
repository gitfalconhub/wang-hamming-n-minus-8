import WangEight.OddShape

/-! Sharp upper bounds on all the lower support sizes in odd dimension. -/
namespace WangEight.Odd

def peak (b : Fin 3) (s : ℕ) : ℕ := hit (2*(b:ℕ)+1) s (if s % 2 = 0 then 1 else 0)

set_option maxRecDepth 6000 in
theorem hit_le_peak (b : Fin 3) (s : ℕ) (v : ℤ) (hs : s ≤ 6) :
    hit (2*(b:ℕ)+1) s v ≤ peak b s := by
  by_cases hr : -11 ≤ v ∧ v ≤ 11
  · obtain ⟨hl,hu⟩ := hr
    interval_cases s <;> interval_cases v <;> fin_cases b <;> decide
  · have hb := b.isLt
    rw [hit_zero_of_far (by omega)]
    exact Nat.zero_le _

def ceiling (b : Fin 3) : ℕ → ℕ → ℕ → ℕ
  | 0, s, used => if used+s%2 ≤ 6 then peak b s else 0
  | n+1, s, used => ceiling b n (s+1) (used+1) + ceiling b n s (used+2)

theorem patternHits_le (b : Fin 3) (h : ℤ) (xs : List ℤ) (s used : ℕ) (phase v : ℤ)
    (hs : s ≤ used) :
    patternHits (2*(b:ℕ)+1) h xs s used phase v ≤ ceiling b xs.length s used := by
  induction xs generalizing s used phase v with
  | nil =>
    simp only [List.length_nil, ceiling, patternHits]
    split
    · exact hit_le_peak b s _ (by omega)
    · exact le_rfl
  | cons x xs ih =>
    simp only [List.length_cons, ceiling, patternHits]
    exact Nat.add_le_add (ih _ _ _ _ (by omega)) (ih _ _ _ _ (by omega))

def lossCap (b : Fin 3) (j : ℕ) : ℤ :=
  (ceiling b j 0 0 : ℤ) - supportHits b 0 (List.replicate j 0)

theorem signed_lower_bound (b : Fin 3) (h : ℤ) (xs : List ℤ) (j : ℕ) :
    -(xs.length.choose j : ℤ)*lossCap b j ≤ signedDeficit b h xs j := by
  have step : ∀ ys ∈ xs.sublistsLen j, -lossCap b j ≤ supportDeficit b h ys := by
    intro ys hy
    have hl := List.length_of_sublistsLen hy
    have hi := patternHits_le b h ys 0 0 (-1) (-(2*h+1)) (by omega)
    change supportHits b h ys ≤ _ at hi
    rw [hl] at hi
    simp only [supportDeficit, hl, lossCap]
    omega
  have := List.sum_le_sum (f:=fun _ : List ℤ => -lossCap b j) (g:=supportDeficit b h) step
  simpa only [signedDeficit, List.map_const', List.sum_replicate, List.length_sublistsLen,
    nsmul_eq_mul, mul_neg, neg_mul] using this

def positiveCost (b : Fin 3) : ℕ := if b=2 then 6 else 14

theorem costAt_gap (b : Fin 3) (l : ℕ) : costAt b l = 0 ∨ positiveCost b ≤ costAt b l := by
  by_cases hl : 6 ≤ l
  · rw [costAt_ge_six b l hl]
    right
    fin_cases b <;> decide
  · interval_cases l <;> fin_cases b <;> decide

theorem positiveCost_le_topTotal (b : Fin 3) (w : Shape) (hpos : topTotal b w ≠ 0) :
    positiveCost b ≤ topTotal b w := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hc := (costAt_gap b (level (w i))).resolve_left hi
  exact hc.trans (Finset.single_le_sum (f:=fun t => costAt b (level (w t)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

end WangEight.Odd
