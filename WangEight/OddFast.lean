import WangEight.OddZero

/-! A bounded lookup table for the binomial rows used by the six-cut problem. -/
namespace WangEight.Odd

def bins : Nat → Nat → List Nat
  | 0, 0 => [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 1 => [2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 2 => [2, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 0, 3 => [6, 3, 4, 1, 1, 0, 0, 0, 0, 0, 0, 0]
  | 0, 4 => [6, 10, 4, 5, 1, 1, 0, 0, 0, 0, 0, 0]
  | 0, 5 => [20, 10, 15, 5, 6, 1, 1, 0, 0, 0, 0, 0]
  | 0, 6 => [20, 35, 15, 21, 6, 7, 1, 1, 0, 0, 0, 0]
  | 1, 0 => [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1, 1 => [2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0]
  | 1, 2 => [4, 4, 3, 3, 1, 1, 0, 0, 0, 0, 0, 0]
  | 1, 3 => [8, 7, 7, 4, 4, 1, 1, 0, 0, 0, 0, 0]
  | 1, 4 => [14, 15, 11, 11, 5, 5, 1, 1, 0, 0, 0, 0]
  | 1, 5 => [30, 25, 26, 16, 16, 6, 6, 1, 1, 0, 0, 0]
  | 1, 6 => [50, 56, 41, 42, 22, 22, 7, 7, 1, 1, 0, 0]
  | 2, 0 => [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
  | 2, 1 => [2, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0]
  | 2, 2 => [4, 4, 4, 4, 3, 3, 1, 1, 0, 0, 0, 0]
  | 2, 3 => [8, 8, 8, 7, 7, 4, 4, 1, 1, 0, 0, 0]
  | 2, 4 => [16, 16, 15, 15, 11, 11, 5, 5, 1, 1, 0, 0]
  | 2, 5 => [32, 31, 31, 26, 26, 16, 16, 6, 6, 1, 1, 0]
  | 2, 6 => [62, 63, 57, 57, 42, 42, 22, 22, 7, 7, 1, 1]
  | _, _ => []

def quick (b : Fin 3) (s : ℕ) (v : ℤ) : ℕ := (bins b.val s)[v.natAbs]?.getD 0

set_option maxHeartbeats 3000000 in
theorem hit_quick (b : Fin 3) (s : ℕ) (v : ℤ) (hs : s ≤ 6) : hit (2*b.val+1) s v = quick b s v := by
  by_cases hv : -11 ≤ v ∧ v ≤ 11
  · obtain ⟨hl, hr⟩ := hv
    interval_cases s <;> interval_cases v <;> fin_cases b <;> decide
  · have hb := b.isLt
    have hlen : (bins b.val s).length ≤ 12 := by interval_cases s <;> fin_cases b <;> decide
    have habs : 12 ≤ v.natAbs := by omega
    rw [hit_zero_of_far (by omega)]
    simp [quick, List.getElem?_eq_none_iff.mpr (by omega : (bins b.val s).length ≤ v.natAbs)]

def fastPatterns (b : Fin 3) (h : ℤ) : List ℤ → ℕ → ℕ → ℤ → ℤ → ℕ
  | [], s, used, _, v => if used + s%2 ≤ 6 then quick b s (v+if s%2=1 then 4*h else 0) else 0
  | x::xs, s, used, phase, v =>
    if 6 < used + xs.length + 1 then 0 else
      fastPatterns b h xs (s+1) (used+1) (-phase) (v + phase*(2*x+1)) +
        fastPatterns b h xs s (used+2) phase (v - 2*phase*direction x)

theorem pattern_eq_fast (b : Fin 3) (h : ℤ) (xs : List ℤ) (s used : ℕ) (phase v : ℤ) (hs : s ≤ used) :
    patternHits (2*b.val+1) h xs s used phase v = fastPatterns b h xs s used phase v := by
  induction xs generalizing s used phase v with
  | nil =>
    simp only [patternHits, fastPatterns]
    split <;> first | exact hit_quick b _ _ (by omega) | rfl
  | cons x xs ih =>
    rw [fastPatterns]
    split
    · apply patternHits_too_many; simp only [List.length_cons]; omega
    · rw [patternHits, ih _ _ _ _ (by omega), ih _ _ _ _ (by omega)]

def fastRef : Nat → Nat → Nat
  | 0, j => ([1,2,5,13,33,55,35] : List Nat)[j]?.getD 0
  | 1, j => ([1,3,8,22,57,93,56] : List Nat)[j]?.getD 0
  | _, j => ([1,3,9,26,69,109,63] : List Nat)[j]?.getD 0

def fastD (b : Fin 3) (h : ℤ) (xs : List ℤ) (j : ℕ) : ℤ :=
  (xs.length.choose j * fastRef b.val j : ℕ) - (((xs.sublistsLen j).map (fun t => fastPatterns b h t 0 0 (-1) (-(2*h+1)))).sum : ℕ)

theorem signed_eq_fast (b : Fin 3) (h : ℤ) (xs : List ℤ) (j : ℕ) (hj : j ≤ 6) :
    signedDeficit b h xs j = fastD b h xs j := by
  have ref : supportHits b 0 (List.replicate j 0) = fastRef b.val j := by
    interval_cases j <;> fin_cases b <;> decide
  unfold signedDeficit fastD
  have point (t : List ℤ) (ht : t ∈ xs.sublistsLen j) : supportDeficit b h t =
      (fastRef b.val j : ℤ) - fastPatterns b h t 0 0 (-1) (-(2*h+1)) := by
    rw [supportDeficit, List.length_of_sublistsLen ht, ref, supportHits, pattern_eq_fast b h t 0 0 _ _ (by omega)]
  rw [List.map_congr_left point]
  have sum_gap (ts : List (List ℤ)) (c : ℕ) (f : List ℤ → ℕ) :
      (ts.map (fun y => (c:ℤ) - f y)).sum = (ts.length*c : ℕ) - ((ts.map f).sum : ℕ) := by
    induction ts with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
        Nat.one_mul, Nat.cast_add, ih]; ring
  simpa only [List.length_sublistsLen] using sum_gap (xs.sublistsLen j) (fastRef b.val j) (fun t => fastPatterns b h t 0 0 (-1) (-(2*h+1)))

end WangEight.Odd
