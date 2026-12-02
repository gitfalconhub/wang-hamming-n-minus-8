import WangEight.PhysicalLocal

/-! A kernel-reducible finite scan of the omitted offsets and the common
translation. A caller may use a different coordinate box for each parity. -/
namespace WangEight.Odd
open WangEight.Physical (Limits)

def closedInts (lo hi : ℤ) : List ℤ :=
  (List.range (hi-lo+1).toNat).map (fun k : ℕ => lo+(k:ℤ))

theorem in_closedInts {lo hi z : ℤ} (a : lo≤z) (b : z≤hi) : z ∈ closedInts lo hi := by
  unfold closedInts
  apply List.mem_map.mpr
  have hk : (z-lo).toNat < (hi-lo+1).toNat := by omega
  exact ⟨(z-lo).toNat, List.mem_range.mpr hk, by omega⟩

def offsetBox (m : ℕ) := closedInts (3-(m:ℤ)) ((m:ℤ)-3)
def shiftBox (m : ℕ) := closedInts (-2*((m:ℤ)-7)-1) (2*((m:ℤ)-7))
def charge (b : Fin 3) (v : ℤ) := costAt b (level v)

/-- Choices are ordered from omitted coordinate zero to coordinate six.
The callback can apply more inexpensive tests before checking translations. -/
def budgetScan (chargeFn : ℤ → ℕ) : List (List ℤ) → ℕ → (List ℤ → Bool) → Bool
  | [], _, f => f []
  | options :: rest, budget, f =>
    options.all fun w =>
      let c := chargeFn w
      if c ≤ budget then budgetScan chargeFn rest (budget-c) (fun t => f (w::t)) else true

theorem budgetScan_sound (c : ℤ→ℕ) {ws : List ℤ} {choices : List (List ℤ)}
    (inBox : List.Forall₂ (fun x box => x∈box) ws choices)
    {budget : ℕ} (afford : (ws.map c).sum ≤ budget)
    (f : List ℤ → Bool) (pass : budgetScan c choices budget f = true) : f ws = true := by
  induction inBox generalizing budget f with
  | nil => exact pass
  | @cons w a ws opts hw _ ih =>
    have cell := List.all_eq_true.mp pass w hw
    simp only [List.map_cons,List.sum_cons] at afford
    simp only [if_pos (show c w≤budget by omega)] at cell
    exact ih (by omega) (fun t => f (w::t)) cell

theorem charge_shape (b : Fin 3) (w : Shape) :
    ((shapeList w).map (charge b)).sum = topTotal b w := by
  simp [charge,topTotal,shapeList,Fin.sum_univ_succ]

theorem actual_coordinate {m h x} (lim : Limits m h x) (i : Fin 7) :
    omitOffsets x h i ∈ offsetBox m := by
  have hc := lim.offsets i
  have hh := abs_le.mp (show |omitOffsets x h i| ≤ (m:ℤ)-3 by omega)
  exact in_closedInts (by omega) hh.2

theorem shape_in_boxes (m : ℕ) (w : Shape) (hb : ∀ i, w i ∈ offsetBox m) :
    List.Forall₂ (fun x box => x∈box) (shapeList w) (List.replicate 7 (offsetBox m)) :=
  .cons (hb 0) (.cons (hb 1) (.cons (hb 2) (.cons (hb 3) (.cons (hb 4) (.cons (hb 5) (.cons (hb 6) .nil))))))

def onShape (f : Shape → Bool) : List ℤ → Bool
  | [a,b,c,d,e,g,j] => f ![a,b,c,d,e,g,j]
  | _ => false

@[simp] theorem onShape_list (f : Shape → Bool) (w : Shape) : onShape f (shapeList w) = f w := by
  change f ![w 0,w 1,w 2,w 3,w 4,w 5,w 6] = f w
  congr 1
  funext i
  fin_cases i <;> rfl

theorem actual_offset_row {m h x} (lim : Limits m h x) (b : Fin 3) (budget : ℕ)
    (low : topTotal b (omitOffsets x h) ≤ budget) (row : Shape → Bool)
    (scan : budgetScan (charge b) (List.replicate 7 (offsetBox m)) budget (onShape row) = true) :
    row (omitOffsets x h) = true := by
  have cv := budgetScan_sound (charge b)
    (shape_in_boxes m _ (actual_coordinate lim)) (by rwa [charge_shape]) (onShape row) scan
  simpa only [onShape_list] using cv

private theorem gap_length (h : ℤ) (xs : List ℤ) : (xs.length : ℤ) ≤ Physical.gaps h xs := by
  induction xs with
  | nil => simp [Physical.gaps]
  | cons a t ih =>
    have nn (v u : ℤ) : 0 ≤ Physical.near v u := le_min (abs_nonneg _) (abs_nonneg _)
    have hv := nn (Physical.first h t-Physical.level a) (Endpoints.direction a)
    simp only [List.length_cons,Physical.gaps,Nat.cast_add,Nat.cast_one]
    omega

theorem actual_shift {m h x} (lim : Limits m h x) : x 0 ∈ shiftBox m := by
  have hb := lim.anchored
  have hg := gap_length h (shapeList x)
  change (7 : ℤ) ≤ _ at hg
  change |Physical.level (x 0)-0| + Physical.gaps h (shapeList x) ≤ (m:ℤ) at hb
  have levelBound : |Physical.level (x 0)| ≤ (m:ℤ)-7 := by rw [sub_zero] at hb; omega
  obtain ⟨lo,hi⟩ := abs_le.mp levelBound
  unfold Physical.level at lo hi
  apply in_closedInts <;> omega

/-- For an omitted-offset row which already passes a universal envelope, this
scan can be skipped. The anchored constraint is tested before the callback. -/
def checkShifts (m : ℕ) (w : Shape) (row : ℤ → Shape → Bool) : Bool :=
  let h := decodeH w
  (shiftBox m).all fun z =>
    let x := decodeX w z
    if Physical.anchoredCost x h ≤ (m:ℤ) then row h x else true

theorem actual_shift_row {m h x} (lim : Limits m h x) (row : ℤ→Shape→Bool)
    (pass : checkShifts m (omitOffsets x h) row = true) : row h x = true := by
  have cv := List.all_eq_true.mp pass (x 0) (actual_shift lim)
  simpa only [decodeH_omit,decodeX_omit,if_pos lim.anchored] using cv

end WangEight.Odd
