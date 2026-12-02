import Mathlib.Data.List.Sublists
import Mathlib.Tactic

/-! Integer scores for even-length seven-pair incidence certificates.
The band parameter 0, 1, 2 denotes absolute correlation at most 0, 2, 4. -/
namespace WangEight.Even

def freeSigns (b : Fin 3) : ℕ → ℤ → ℕ
  | 0, z => if -(2 * (b.val : ℤ)) ≤ z ∧ z ≤ 2 * (b.val : ℤ) then 1 else 0
  | s+1, z => freeSigns b s (z-1) + freeSigns b s (z+1)

theorem freeSigns_le (b : Fin 3) (s : ℕ) (z : ℤ) :
    freeSigns b s z ≤ 2^s := by
  induction s generalizing z with
  | zero => simp only [freeSigns, pow_zero]; split <;> omega
  | succ s ih =>
    rw [freeSigns, pow_succ]
    have := ih (z-1)
    have := ih (z+1)
    omega

theorem freeSigns_symmetric (b : Fin 3) (s : ℕ) (z : ℤ) :
    freeSigns b s (-z) = freeSigns b s z := by
  induction s generalizing z with
  | zero =>
    simp only [freeSigns]
    split <;> split <;> omega
  | succ s ih =>
    rw [freeSigns, freeSigns, show -z-1= -(z+1) by ring,
      show -z+1= -(z-1) by ring, ih, ih, Nat.add_comm]

theorem freeSigns_vanish (b : Fin 3) (s : ℕ) (z : ℤ)
    (hz : 2*(b.val:ℤ)+s < z ∨ z < -(2*(b.val:ℤ)+s)) : freeSigns b s z = 0 := by
  induction s generalizing z with
  | zero => simp only [freeSigns]; split <;> omega
  | succ s ih =>
    rw [freeSigns, ih (z-1) (by omega), ih (z+1) (by omega), Nat.zero_add]

/-- The unique maximum of the six-single binomial band on even offsets. -/
theorem top_bound_strict (b : Fin 3) (w : ℤ) (hw : w ≠ 0) :
    freeSigns b 6 (2*w) < freeSigns b 6 0 := by
  have hb := b.isLt
  by_cases hr : -5 ≤ w ∧ w ≤ 5
  · obtain ⟨hlo,hhi⟩ := hr
    interval_cases w <;> first | omega | (fin_cases b <;> decide)
  · rw [freeSigns_vanish b 6 (2*w) (by omega)]
    fin_cases b <;> decide

def alternating : List ℤ → ℤ
  | [] => 0
  | x :: tail => -x - alternating tail

def orient (x : ℤ) : ℤ := if x % 2 = 0 then 1 else -1

/-- Number of admissible cuts using every supplied group. The running offset is
relative to the first midpoint. Single choices contribute one independent sign;
double choices contribute the signed difference of the two endpoints. -/
def countPatterns (b : Fin 3) : List ℤ → ℕ → ℕ → ℤ → ℤ → ℕ
  | [], s, used, _, z =>
      if s % 2 = 0 ∧ used ≤ 6 then freeSigns b s z else 0
  | x :: xs, s, used, phase, z =>
      countPatterns b xs (s+1) (used+1) (-phase) (z+phase*(2*x)) +
      countPatterns b xs s (used+2) phase (z-2*phase*orient x)

/-- Take a common origin for all midpoint heights and orient the new first
pair positively; both operations preserve the absolute even-cut score. -/
def supportHits (b : Fin 3) (h : ℤ) (xs : List ℤ) : ℕ :=
  if xs.length = 6 then freeSigns b 6 (2*(alternating xs-h))
  else
    let base := xs.headD 0
    let norm := orient base
    countPatterns b (xs.map (fun x => norm*(x-base))) 0 0 (-1) (-2*norm*h)

def supportDeficit (b : Fin 3) (h : ℤ) (xs : List ℤ) : ℤ :=
  (supportHits b 0 (List.replicate xs.length 0) : ℤ) - supportHits b h xs

def signedDeficit (b : Fin 3) (h : ℤ) (xs : List ℤ) (j : ℕ) : ℤ :=
  ((xs.sublistsLen j).map (supportDeficit b h)).sum

theorem alternating_zeroes (j : ℕ) : alternating (List.replicate j 0) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, alternating, ih]

theorem top_deficit_nonneg (b : Fin 3) (h : ℤ) (xs : List ℤ) (hx : xs.length = 6) :
    0 ≤ supportDeficit b h xs := by
  simp only [supportDeficit, supportHits, List.length_replicate, hx, if_true, alternating_zeroes,
    sub_zero, mul_zero]
  by_cases hw : alternating xs - h = 0
  · rw [hw, mul_zero]; omega
  · have := top_bound_strict b _ hw
    omega

theorem top_deficit_zero_iff (b : Fin 3) (h : ℤ) (xs : List ℤ) (hx : xs.length = 6) :
    supportDeficit b h xs = 0 ↔ alternating xs = h := by
  simp only [supportDeficit, supportHits, List.length_replicate, hx, if_true, alternating_zeroes,
    sub_zero, mul_zero]
  constructor
  · intro e
    by_contra hn
    have := top_bound_strict b (alternating xs-h) (by omega)
    omega
  · rintro e; rw [e, sub_self, mul_zero]; omega

end WangEight.Even
