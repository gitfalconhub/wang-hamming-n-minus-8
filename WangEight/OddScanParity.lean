import WangEight.OddPhysicalScan
import WangEight.OddBinary

namespace WangEight.Odd
open WangEight.Physical (Limits)

def parities (w : Shape) : Shape := fun i => w i % 2

def choicesFor (box : List ℤ) (p : Shape) : List (List ℤ) :=
  (shapeList p).map fun j => box.filter fun w => w%2=j

theorem parity_scan_sound (b : Fin 3) (box : List ℤ) (budget : ℕ) (w : Shape)
    (inBox : ∀ i, w i ∈ box) (low : topTotal b w ≤ budget) (row : Shape → Bool)
    (pass : budgetScan (charge b) (choicesFor box (parities w)) budget (onShape row) = true) :
    row w = true := by
  have each (i : Fin 7) : w i ∈ box.filter (fun v => decide (v%2 = parities w i)) := by
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨inBox i,rfl⟩
  have all : List.Forall₂ (fun x t => x∈t) (shapeList w) (choicesFor box (parities w)) :=
    .cons (each 0) (.cons (each 1) (.cons (each 2) (.cons (each 3) (.cons (each 4) (.cons (each 5) (.cons (each 6) .nil))))))
  have result := budgetScan_sound (charge b) all (by rwa [charge_shape]) (onShape row) pass
  simpa only [onShape_list] using result

theorem physical_parity_scan {m h x} (lim : Limits m h x) (b : Fin 3)
    (budget : Shape → ℕ) (low : topTotal b (omitOffsets x h) ≤ budget (parities (omitOffsets x h)))
    (row : Shape → Bool)
    (scan : ∀ a c d e f g j : Bool,
      let p := bits7 a c d e f g j
      budgetScan (charge b) (choicesFor (offsetBox m) p) (budget p) (onShape row)=true) :
    row (omitOffsets x h)=true := by
  let w := omitOffsets x h
  have bits (i : Fin 7) : parities w i = 0 ∨ parities w i = 1 := by unfold parities; omega
  obtain ⟨a,c,d,e,f,g,j,he⟩ := bits7_surjective (parities w) bits
  apply parity_scan_sound b _ _ w (actual_coordinate lim) low row
  simpa only [he] using scan a c d e f g j

end WangEight.Odd
