import WangEight.EvenShape

namespace WangEight.Even

/-- Integer offsets on the small-box short certificate. -/
def smallBox : List ℤ := [-5,-4,-3,-2,-1,0,1,2,3,4,5]

def sparseRows (b : Fin 3) : ℕ → ℤ → List (List ℤ)
  | 0, budget => if 0≤budget then [[]] else []
  | n+1, budget => smallBox.flatMap fun w =>
      if singleCost b w ≤ budget then
        (sparseRows b n (budget-singleCost b w)).map (w::·)
      else []

theorem row_mem (b : Fin 3) (ws : List ℤ) (budget : ℤ)
    (bound : ∀ w∈ws, w∈smallBox)
    (loss : (ws.map (singleCost b)).sum ≤ budget) :
    ws ∈ sparseRows b ws.length budget := by
  induction ws generalizing budget with
  | nil => simp [sparseRows, show 0≤budget by simpa using loss]
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons] at loss
    have nn : 0 ≤ (ws.map (singleCost b)).sum :=
      List.sum_nonneg (fun t ht => by obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht; exact cost_nonneg b v)
    have h := ih (budget-singleCost b w) (fun v hv => bound v (by simp [hv])) (by omega)
    simp only [List.length_cons, sparseRows, List.mem_flatMap]
    exact ⟨w,bound w (by simp),by simp [show singleCost b w≤budget by omega,h]⟩

def shortBudget (b : Fin 3) : ℤ := if b.val=0 then 19 else if b.val=1 then 35 else 19
def shortBase (b : Fin 3) : ℕ := if b.val=0 then 30 else if b.val=1 then 26 else 19

theorem one_le_six (b : Fin 3) (h : ℤ) (x : Shape) (i : Fin 7) :
    singleCost b (offsets x h i) ≤ signedDeficit b h (shapeList x) 6 := by
  rw [top_shape]; exact Finset.single_le_sum
    (f:= fun j : Fin 7 => singleCost b (offsets x h j)) (fun j _ => cost_nonneg b _) (Finset.mem_univ i)

theorem within_box (b : Fin 3) (w : ℤ) (hw : singleCost b w ≤ shortBudget b) :
    w ∈ smallBox := by
  by_cases hr : -5 ≤ w ∧ w ≤ 5
  · obtain ⟨h₁,h₂⟩ := hr; interval_cases w <;> decide
  · have hb := b.isLt
    have hz := freeSigns_vanish b 6 (2*w) (by omega)
    simp only [singleCost,hz,Nat.cast_zero,sub_zero] at hw
    fin_cases b <;> norm_num [shortBudget,freeSigns] at hw

theorem short_row_mem (b : Fin 3) (h : ℤ) (x : Shape)
    (hl : signedDeficit b h (shapeList x) 6 ≤ shortBudget b) :
    shapeList (offsets x h) ∈ sparseRows b 7 (shortBudget b) := by
  change shapeList (offsets x h) ∈ sparseRows b (shapeList (offsets x h)).length (shortBudget b)
  apply row_mem
  · have good (i : Fin 7) := within_box b _ ((one_le_six b h x i).trans hl)
    simp only [shapeList,WangEight.Odd.shapeList,List.mem_cons,List.not_mem_nil,or_false]
    intro w hmem
    rcases hmem with h|h|h|h|h|h|h <;> subst w <;> apply good
  · rw [top_shape] at hl
    simpa [shapeList,WangEight.Odd.shapeList,Fin.sum_univ_succ] using hl

end WangEight.Even
