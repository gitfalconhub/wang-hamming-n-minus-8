import WangEight.OddFast
import WangEight.OddLarge
import WangEight.EvenGlobal

/-! A translation-free upper bound for the odd six-cut certificate.
All patterns using the unpaired final position are bounded by their binomial
peak. The even-singleton patterns retain their actual scores. -/
namespace WangEight.Odd.Mixed
open WangEight.Odd

def phase (s : ℕ) : ℤ := if s%2=0 then -1 else 1

def cappedPatterns (b : Fin 3) (h : ℤ) : List ℤ → ℕ → ℕ → ℤ → ℕ
  | [],s,used,v =>
    if used+s%2≤6 then
      if s%2=1 then quick b s 0 else quick b s v
    else 0
  | x::xs,s,used,v =>
    if 6<used+xs.length+1 then 0 else
      cappedPatterns b h xs (s+1) (used+1) (v+phase s*(2*x+1)) +
      cappedPatterns b h xs s (used+2) (v-2*phase s*direction x)

private theorem shift_dir (x q : ℤ) : direction (x+2*q)=direction x := by
  unfold direction; split <;> split <;> omega

theorem patterns_le (b : Fin 3) (h : ℤ) (xs : List ℤ) (s used : ℕ) (v q : ℤ) (hs : s≤used) :
    patternHits (2*b.val+1) h (xs.map (·+2*q)) s used (phase s) (v-if s%2=1 then 4*q else 0) ≤
      cappedPatterns b h xs s used v := by
  induction xs generalizing s used v with
  | nil =>
    simp only [List.map_nil,patternHits,cappedPatterns]
    split
    · rename_i hv
      by_cases hp : s%2=1
      · simp only [if_pos hp]
        have pe := hit_le_peak b s (v-4*q+4*h) (by omega)
        have pq : peak b s=quick b s 0 := by
          unfold peak
          rw [if_neg (by omega),hit_quick b _ _ (by omega)]
        exact pe.trans_eq pq
      · simp only [if_neg hp,sub_zero,add_zero]
        exact (hit_quick b _ _ (by omega)).le
    · rfl
  | cons x xs ih =>
    rw [cappedPatterns]
    by_cases hu : 6<used+xs.length+1
    · rw [if_pos hu,patternHits_too_many]
      simp only [List.length_map,List.length_cons]; omega
    · simp only [if_neg hu,List.map_cons,patternHits,shift_dir]
      have pn : phase (s+1) = -phase s := by unfold phase; split <;> split <;> omega
      rw [←pn]
      apply Nat.add_le_add
      · have hi := ih (s+1) (used+1) (v+phase s*(2*x+1)) (by omega)
        convert hi using 2
        unfold phase
        split <;> split <;> split <;> omega
      · have hi := ih s (used+2) (v-2*phase s*direction x) (by omega)
        convert hi using 2; ring

def capMass (b : Fin 3) (h : ℤ) (xs : List ℤ) (j : ℕ) : ℕ :=
  ((xs.sublistsLen j).map (fun ys => cappedPatterns b h ys 0 0 (-(2*h+1)))).sum

theorem sublists_mass_le (b : Fin 3) (h : ℤ) (xs : List ℤ) (j : ℕ) (q : ℤ) :
    (((xs.map (·+2*q)).sublistsLen j).map (supportHits b h)).sum ≤ capMass b h xs j := by
  rw [WangEight.Even.sublistsLen_map_eq,List.map_map]
  apply List.sum_le_sum
  intro ys _
  simpa [phase,supportHits] using patterns_le b h ys 0 0 (-(2*h+1)) q (by decide)

def bound (b : Fin 3) (h : ℤ) (xs : List ℤ) (j : ℕ) : ℤ :=
  (xs.length.choose j * fastRef b.val j : ℕ) - (capMass b h xs j : ℕ)

theorem bound_le (b : Fin 3) (h : ℤ) (xs : List ℤ) (j : ℕ) (hj : j ≤ 6) (q : ℤ) :
    bound b h xs j ≤ signedDeficit b h (xs.map (·+2*q)) j := by
  have mass := sublists_mass_le b h xs j q
  rw [signed_eq_fast _ _ _ _ hj]
  unfold bound fastD
  simp only [List.length_map]
  apply sub_le_sub_left
  exact_mod_cast (show _ ≤ _ from (by
    convert mass using 1
    congr 1
    apply List.map_congr_left
    intro ys _
    exact (pattern_eq_fast b h ys 0 0 (-1) (-(2*h+1)) (by decide)).symm))

/-- Decoding at the parity of the first midpoint loses only an even translation. -/
theorem split_origin (x : Shape) (h : ℤ) :
    shapeList x = (shapeList (decodeX (omitOffsets x h) (x 0 % 2))).map (·+2*(x 0 / 2)) := by
  conv_lhs => rw [←decodeX_omit x h,decodeX_shift]
  rw [decodeX_shift (omitOffsets x h) (x 0 % 2),List.map_map]
  apply List.map_congr_left
  intro y _
  simp only [Function.comp_apply]
  omega

end WangEight.Odd.Mixed
