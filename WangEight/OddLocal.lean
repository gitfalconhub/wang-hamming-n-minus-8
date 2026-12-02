import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Exact local support counts with the unpaired final boundary at odd length. -/

namespace WangEight.Odd

/-- Multiplicity of the band of half-width `width` in an offset binomial row. -/
def hit (width s : ℕ) (v : ℤ) : ℕ :=
  ∑ t ∈ Finset.range (s+1),
    if |v + 2 * (t : ℤ) - s| ≤ (width : ℤ) then s.choose t else 0

theorem hit_zero_of_far {width s : ℕ} {v : ℤ}
    (hv : v < -(width : ℤ) - s ∨ (width : ℤ) + s < v) :
    hit width s v = 0 := by
  unfold hit
  apply Finset.sum_eq_zero
  intro t ht
  have ht' : t ≤ s := by simpa using Finset.mem_range.mp ht
  have hf : ¬ |v + 2 * (t : ℤ) - s| ≤ (width : ℤ) := by
    rw [abs_le]
    omega
  simp [hf]

/-- Pair orientation at half-height `x`. -/
def direction (x : ℤ) : ℤ := if x % 2 = 0 then 1 else -1

/-- Accumulate singleton or doubled pair choices. When the number of singletons
is odd, the last position is forced. Its doubled prefix height is `4*h`. -/
def patternHits (width : ℕ) (h : ℤ) :
    List ℤ → ℕ → ℕ → ℤ → ℤ → ℕ
  | [], s, used, _, v =>
    if used + s % 2 ≤ 6 then
      hit width s (v + (if s % 2 = 1 then 4*h else 0))
    else 0
  | x :: xs, s, used, phase, v =>
    patternHits width h xs (s+1) (used+1) (-phase) (v + phase*(2*x+1)) +
      patternHits width h xs s (used+2) phase (v - 2*phase*direction x)

/-- A width index 0, 1 or 2 gives score half-width 1, 3 or 5. -/
def supportHits (b : Fin 3) (h : ℤ) (xs : List ℤ) : ℕ :=
  patternHits (2*(b : ℕ)+1) h xs 0 0 (-1) (-(2*h+1))

def supportDeficit (b : Fin 3) (h : ℤ) (xs : List ℤ) : ℤ :=
  (supportHits b 0 (List.replicate xs.length 0) : ℤ) - supportHits b h xs

theorem patternHits_too_many (width : ℕ) (h : ℤ) (xs : List ℤ)
    (s used : ℕ) (phase v : ℤ) (hm : 6 < xs.length + used) :
    patternHits width h xs s used phase v = 0 := by
  induction xs generalizing s used phase v with
  | nil =>
    simp only [List.length_nil, zero_add] at hm
    simp [patternHits, show ¬used+s%2 ≤ 6 by omega]
  | cons x xs ih =>
    simp only [List.length_cons] at hm
    rw [patternHits, ih (s+1) (used+1) _ _ (by omega),
      ih s (used+2) _ _ (by omega), Nat.add_zero]

theorem supportHits_six (b : Fin 3) (h a c d e f g : ℤ) :
    supportHits b h [a,c,d,e,f,g] =
      hit (2*(b : ℕ)+1) 6 (2*(-a+c-d+e-f+g-h)-1) := by
  simp [supportHits, patternHits]
  congr 1
  ring

/-- Sharp six-singleton deficits as a function of distance to the two maxima. -/
def costAt (b : Fin 3) (l : ℕ) : ℕ :=
  if b = 0 then
    match l with | 0 => 0 | 1 => 14 | 2 => 28 | 3 => 34 | _ => 35
  else if b = 1 then
    match l with | 0 => 0 | 1 => 14 | 2 => 34 | 3 => 49 | 4 => 55 | _ => 56
  else
    match l with | 0 => 0 | 1 => 6 | 2 => 21 | 3 => 41 | 4 => 56 | 5 => 62 | _ => 63

def level (w : ℤ) : ℕ := if w ≤ 0 then (-w).toNat else (w-1).toNat

def topRef (b : Fin 3) : ℕ := if b = 0 then 35 else if b = 1 then 56 else 63

theorem costAt_ge_six (b : Fin 3) (l : ℕ) (hl : 6 ≤ l) : costAt b l = topRef b := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm]
  fin_cases b <;> rfl

set_option maxRecDepth 4000 in
theorem hit_six_add_cost (b : Fin 3) (w : ℤ) :
    hit (2*(b : ℕ)+1) 6 (2*w-1) + costAt b (level w) = topRef b := by
  by_cases hlo : w < -7
  · have hb := b.isLt
    have hz : 2*w-1 < -((2*(b : ℕ)+1 : ℕ) : ℤ) - 6 := by omega
    rw [hit_zero_of_far (Or.inl hz), Nat.zero_add, costAt_ge_six]
    simp [level, show w ≤ 0 by omega]
    omega
  by_cases hhi : 8 < w
  · have hb := b.isLt
    have hz : ((2*(b : ℕ)+1 : ℕ) : ℤ) + 6 < 2*w-1 := by omega
    rw [hit_zero_of_far (Or.inr hz), Nat.zero_add, costAt_ge_six]
    simp [level, show ¬w ≤ 0 by omega]
    omega
  interval_cases w <;> fin_cases b <;> decide

theorem supportDeficit_six (b : Fin 3) (h a c d e f g : ℤ) :
    supportDeficit b h [a,c,d,e,f,g] = costAt b (level (-a+c-d+e-f+g-h)) := by
  have hr : hit (2*(b : ℕ)+1) 6 (-1) = topRef b := by fin_cases b <;> decide
  simp only [supportDeficit, List.length_cons, List.length_nil]
  change (supportHits b 0 [0,0,0,0,0,0] : ℤ) - supportHits b h [a,c,d,e,f,g] = _
  rw [supportHits_six, supportHits_six]
  norm_num only at *
  rw [hr]
  have hcost := hit_six_add_cost b (-a+c-d+e-f+g-h)
  omega

end WangEight.Odd
