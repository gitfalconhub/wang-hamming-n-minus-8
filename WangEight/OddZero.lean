import WangEight.OddLarge
import WangEight.OddTranslate

/-! Shape and translation bounds in the zero leading-deficit case. -/
namespace WangEight.Odd

theorem cost_zero_iff (b : Fin 3) (w : ℤ) :
    costAt b (level w) = 0 ↔ w = 0 ∨ w = 1 := by
  have hl : ∀ l : ℕ, costAt b l = 0 ↔ l=0 := by
    intro l
    by_cases h : 6 ≤ l
    · rw [costAt_ge_six b l h]
      fin_cases b <;> simp [topRef] <;> omega
    · interval_cases l <;> fin_cases b <;> decide
  rw [hl]
  unfold level
  split <;> omega

theorem topTotal_zero_iff (b : Fin 3) (w : Shape) :
    topTotal b w = 0 ↔ ∀ i, w i = 0 ∨ w i = 1 := by
  simp [topTotal, Finset.sum_eq_zero_iff, cost_zero_iff]

theorem decodeX_shift (w : Shape) (z : ℤ) :
    shapeList (decodeX w z) = (shapeList (decodeX w 0)).map (·+z) := by
  simp [decodeX, shapeList]
  ring_nf
  simp

theorem normalized_bounds (w : Shape) (hw : ∀ i, w i=0 ∨ w i=1) :
    -4 ≤ decodeH w ∧ decodeH w ≤ 3 ∧
      ∀ x ∈ shapeList (decodeX w 0), -6 ≤ x ∧ x ≤ 6 := by
  have hi (i : Fin 7) : 0 ≤ w i ∧ w i ≤ 1 := by rcases hw i with hh | hh <;> omega
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have h3 := hi 3
  have h4 := hi 4
  have h5 := hi 5
  have h6 := hi 6
  simp [decodeH, decodeX, shapeList]
  omega

theorem map_sublistsLen {α β : Type*} (f : α → β) (xs : List α) (j : ℕ) :
    (xs.map f).sublistsLen j = (xs.sublistsLen j).map (List.map f) := by
  induction xs generalizing j with
  | nil => cases j <;> simp
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.map_cons, List.sublistsLen_succ_cons, ih, List.map_append, List.map_map]
      rfl

theorem signedDeficit_far (b : Fin 3) (h z z' : ℤ) (xs : List ℤ) (j : ℕ) (hj : j ≤ 6)
    (hh : -4 ≤ h ∧ h ≤ 4) (hz : z ≤ -64 ∨ 64 ≤ z) (hz' : z' ≤ -64 ∨ 64 ≤ z')
    (hp : z % 2 = z' % 2) (hx : ∀ x ∈ xs, -6 ≤ x ∧ x ≤ 6) :
    signedDeficit b h (xs.map (·+z)) j = signedDeficit b h (xs.map (·+z')) j := by
  unfold signedDeficit
  rw [map_sublistsLen, map_sublistsLen, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ys hy
  have hl := List.length_of_sublistsLen hy
  have hys : ∀ x ∈ ys, -6 ≤ x ∧ x ≤ 6 :=
    fun x hmem => hx x ((List.mem_sublistsLen.mp hy).1.subset hmem)
  simp only [Function.comp_apply, supportDeficit, List.length_map,
    supportHits_far_agree b h z z' ys hh hz hz' hp hys (by omega)]

/-- If the leading loss is zero, every real translation has a bounded integer
representative with identical subtotals at all support sizes through six. -/
theorem zero_top_compression (b : Fin 3) (h : ℤ) (x : Shape)
    (ht : topTotal b (omitOffsets x h) = 0) :
    ∃ (w : Shape) (z : ℤ), (∀ i, w i=0 ∨ w i=1) ∧ h = decodeH w ∧
      -65 ≤ z ∧ z ≤ 65 ∧ ∀ j ≤ 6, signedDeficit b h (shapeList x) j =
        signedDeficit b h (shapeList (decodeX w z)) j := by
  let w := omitOffsets x h
  have hw := (topTotal_zero_iff b w).mp ht
  have hh : h = decodeH w := (decodeH_omit x h).symm
  have hb := normalized_bounds w hw
  let raw := x 0
  have he : x = decodeX w raw := (decodeX_omit x h).symm
  by_cases hr : -65 ≤ raw ∧ raw ≤ 65
  · exact ⟨w, raw, hw, hh, hr.1, hr.2, fun j _ => congrArg (fun y => signedDeficit b h (shapeList y) j) he⟩
  let z := 64 + raw%2
  have hz : 64 ≤ z ∧ z ≤ 65 := by dsimp [z]; omega
  refine ⟨w, z, hw, hh, by omega, by omega, ?_⟩
  intro j hj
  have he' := congrArg (fun y => signedDeficit b h (shapeList y) j) he
  change signedDeficit b h (shapeList x) j = signedDeficit b h (shapeList (decodeX w raw)) j at he'
  rw [he', decodeX_shift w raw, decodeX_shift w z]
  apply signedDeficit_far b h raw z _ j hj (by omega) (by omega) (by omega) _ hb.2.2
  dsimp [z]
  omega

/-- At center spin-sum `2*h+1 ≥ 9` every seven-tuple has positive leading loss. -/
theorem nonneg_of_high_spin (b : Fin 3) (h : ℤ) (x : Shape) (m : ℕ)
    (hm : startAny b ≤ m) (hh : 4 ≤ h) : 0 ≤ localMargin b h (shapeList x) m := by
  apply nonnegAny b m h x hm
  intro hz
  have hw := (topTotal_zero_iff b _).mp hz
  have bounds := normalized_bounds _ hw
  rw [decodeH_omit] at bounds
  omega

end WangEight.Odd
