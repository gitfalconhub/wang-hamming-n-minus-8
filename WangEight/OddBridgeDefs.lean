import WangEight.OddStageDefs

namespace WangEight.Odd

/-- One selected value of the initial offset bounds the temporary memory
needed to replay the largest fixed-length certificates. -/
def firstCell (b : Fin 3) (m : ℕ) (p : Shape) (e v : ℤ) : Bool :=
  let s := setup b m p e
  let cap := lossBudget m s
  let tail := (choicesFor (offsetBox m) p).tail
  let used := charge b v
  if used ≤ cap then budgetScan (charge b) tail (cap-used) (fun xs => onShape (fixedRow b m s e) (v::xs))
  else true

def bandFirst (b : Fin 3) (m : ℕ) (p : Shape) (e : ℤ) (which : Fin 4) : Bool :=
  ((offsetBox m).filter fun v => v%2=p 0 ∧ ((v/2)%4).toNat=which.val).all (firstCell b m p e)

theorem sector_of_first (b : Fin 3) (m : ℕ) (p : Shape) (e : ℤ)
    (every : ∀ t : Fin 4, bandFirst b m p e t = true) : sector b m p e = true := by
  unfold sector
  simp only [choicesFor,shapeList,List.map_cons,budgetScan]
  apply List.all_eq_true.mpr
  intro v hv
  have mem := List.mem_filter.mp hv
  let t : Fin 4 := ⟨((v/2)%4).toNat,by omega⟩
  have h := List.all_eq_true.mp (every t) v (List.mem_filter.mpr
    ⟨mem.1,by simpa [t] using mem.2⟩)
  exact h

def fixedChecks (b : Fin 3) (m : ℕ) : Prop :=
  ∀ a c d f g j k e : Bool, sector b m (bits7 a c d f g j k) (e.toNat:ℤ) = true

end WangEight.Odd
