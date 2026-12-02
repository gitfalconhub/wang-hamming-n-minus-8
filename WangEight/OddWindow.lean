import WangEight.OddZero

/-! Exact support-dependent tails of the common-translation parameter. -/
namespace WangEight.Odd

private def signAt (s : ℕ) : ℤ := if s%2=0 then -1 else 1

def tailWindow (h p : ℤ) : List ℤ → ℕ → ℕ → ℤ → ℕ
  | [], s, used, v =>
    if used+s%2 ≤ 6 ∧ s%2=1 then (v+4*h).natAbs+s else 0
  | x::xs, s, used, v =>
    max (tailWindow h p xs (s+1) (used+1) (v+signAt s*(2*x+1)))
      (tailWindow h p xs s (used+2) (v-2*signAt s*direction (x+p)))

private theorem orientation_eq (x z p : ℤ) (hp : z%2=p%2) :
    direction (x+z) = direction (x+p) := by
  unfold direction
  rw [Int.add_emod x z, Int.add_emod x p, hp]

theorem movingHits_window (width : ℕ) (h z z' p : ℤ) (xs : List ℤ)
    (s used : ℕ) (v : ℤ) (hp : z%2=p%2) (hp' : z'%2=p%2)
    (hz : tailWindow h p xs s used v + width < 2*z.natAbs)
    (hz' : tailWindow h p xs s used v + width < 2*z'.natAbs) :
    movingHits width h z xs s used v = movingHits width h z' xs s used v := by
  induction xs generalizing s used v with
  | nil =>
    by_cases hu : used+s%2 ≤ 6
    · by_cases hs : s%2=1
      · have hem : used+s%2 ≤ 6 ∧ s%2=1 := ⟨hu, hs⟩
        simp only [tailWindow, if_pos hem] at hz hz'
        have one (t : ℤ) (ht : (v+4*h).natAbs+s+width < 2*t.natAbs) :
            hit width s (v+(4*h-2*t))=0 := hit_zero_of_far (by omega)
        simp only [movingHits, if_pos hu, if_pos hs, one z hz, one z' hz']
      · simp [movingHits, hu, hs]
    · simp [movingHits, hu]
  | cons x xs ih =>
    simp only [tailWindow] at hz hz'
    have hb₁ := Nat.le_max_left (tailWindow h p xs (s+1) (used+1) (v+signAt s*(2*x+1)))
      (tailWindow h p xs s (used+2) (v-2*signAt s*direction (x+p)))
    have hb₂ := Nat.le_max_right (tailWindow h p xs (s+1) (used+1) (v+signAt s*(2*x+1)))
      (tailWindow h p xs s (used+2) (v-2*signAt s*direction (x+p)))
    simp only [movingHits]
    rw [orientation_eq x z p hp, orientation_eq x z' p hp']
    exact congrArg₂ Nat.add (ih (s+1) (used+1) (v+signAt s*(2*x+1)) (by omega) (by omega))
      (ih s (used+2) (v-2*signAt s*direction (x+p)) (by omega) (by omega))

def windowCheck (h p : ℤ) (xs : List ℤ) : Bool :=
  xs.sublists.all fun ys => decide (tailWindow h p ys 0 0 (-(2*h+1)) ≤ 13)

theorem signedDeficit_window (b : Fin 3) (h p z z' : ℤ) (xs : List ℤ) (j : ℕ)
    (hc : windowCheck h p xs = true) (hp : z%2=p%2) (hp' : z'%2=p%2)
    (hz : 10 ≤ z.natAbs) (hz' : 10 ≤ z'.natAbs) :
    signedDeficit b h (xs.map (·+z)) j = signedDeficit b h (xs.map (·+z')) j := by
  unfold signedDeficit
  rw [map_sublistsLen, map_sublistsLen, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ys hy
  have hy' := List.mem_sublists.mpr (List.mem_sublistsLen.mp hy).1
  have window := of_decide_eq_true (List.all_eq_true.mp hc ys hy')
  have hb := b.isLt
  simp only [Function.comp_apply, supportDeficit, List.length_map, supportHits_translate]
  rw [movingHits_window (2*b.val+1) h z z' p ys 0 0 _ hp hp' (by omega) (by omega)]

end WangEight.Odd
