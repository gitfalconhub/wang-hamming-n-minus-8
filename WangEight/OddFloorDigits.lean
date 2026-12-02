import WangEight.OddMidPackedDefs
import WangEight.OddStageDefs

namespace WangEight.Odd.FloorCheck
open Middle

def remaining (b : Fin 3) (m : ℕ) (r : Shape) (e : ℤ) : Bool :=
  let s := setup b m (parities r) e
  let choices := (shapeList r).map (fun u => (offsetBox m).filter (fun v => v%4=u))
  budgetScan (charge b) choices (lossBudget m s) (onShape (fixedRow b m s e))

def tested (b : Fin 3) (m : ℕ) (p : Shape) (e : ℤ) (c : Candidate) (bad : List ℕ) : Prop :=
  3≤c.start ∧ c.start≤6 ∧ c.credit=startCredit false b m p e c.start ∧
  ((List.range 128).all fun i=>lanePass false b m c.start i c.credit c.third c.fourth c.fifth || bad.contains i)=true ∧
  (bad.all fun i=>remaining b m (combined p (binaryDigits i)) e)=true

instance testedDecidable (b : Fin 3) (m : ℕ) (p : Shape) (e : ℤ) (c : Candidate) (bad : List ℕ) :
    Decidable (tested b m p e c bad) := by unfold tested; infer_instance

end WangEight.Odd.FloorCheck
