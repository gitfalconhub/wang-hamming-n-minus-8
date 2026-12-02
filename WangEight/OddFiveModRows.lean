import WangEight.OddFiveRows
import WangEight.OddFineTable

/-! At width five, all low-loss rows reduce to seven residues modulo four.
The inexpensive orientation test precedes the progressively finer ranks. -/
namespace WangEight.Odd.Five
open WangEight.Odd

def residues (a b c d e f g : Fin 4) : Shape := fun i => ((![a,b,c,d,e,f,g] i).val:ℤ)

def smallCost (w : ℤ) : ℕ := if w%4<2 then 0 else 6

def minimumCost (w : Shape) : ℕ := ((shapeList w).map smallCost).sum

def cheap (h : ℤ) (x : Shape) (j : ℕ) : ℤ :=
  ((7:ℕ).choose j*fastRef 2 j : ℕ) - (cachedCap 2 h x j:ℤ)

def fine (h : ℤ) (x : Shape) (j : ℕ) : ℤ :=
  ((7:ℕ).choose j*fastRef 2 j : ℕ) - (fineSum 2 h x j:ℤ)

def stages (h : ℤ) (x : Shape) (t : ℕ) : Bool :=
  let a := cheap h x 3
  let c := cheap h x 4
  let d := cheap h x 5
  decide (Coefficients a c d t) ||
    (let d' := fine h x 5
     decide (Coefficients a c d' t) || decide (Coefficients a (fine h x 4) d' t))

def checkResidues (w : Shape) (p : Fin 2) : Bool :=
  let t := minimumCost w
  t==0 || stages (decodeH w) (decodeX w (p.val:ℤ)) t

private theorem smallCost_sound (w : ℤ) (h : -2≤w ∧ w≤3) :
    smallCost w≤costAt 2 (level w) ∧ (smallCost w=0 ↔ costAt 2 (level w)=0) := by
  obtain ⟨ha,hb⟩ := h
  interval_cases w <;> decide

theorem minimum_sound (w v : Shape) (hv : ∀ i, w i%4=v i%4) (ht : topTotal 2 w<39) :
    minimumCost v≤topTotal 2 w ∧ (minimumCost v=0 ↔ topTotal 2 w=0) := by
  have point (i : Fin 7) : smallCost (v i)≤costAt 2 (level (w i)) ∧
      (smallCost (v i)=0 ↔ costAt 2 (level (w i))=0) := by
    have le : costAt 2 (level (w i)) ≤ topTotal 2 w :=
      Finset.single_le_sum (f:=fun i : Fin 7 => costAt 2 (level (w i))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have eq : smallCost (v i)=smallCost (w i) := by simp [smallCost,hv i]
    rw [eq]; apply smallCost_sound _ (digit_bounds _ (by omega))
  have h0 := point 0; have h1 := point 1; have h2 := point 2; have h3 := point 3
  have h4 := point 4; have h5 := point 5; have h6 := point 6
  simp [minimumCost,shapeList,topTotal,Fin.sum_univ_succ]
  omega

theorem represented (w : Shape) : ∃ a c d e f g k : Fin 4,
    ∀ i, w i%4=(residues a c d e f g k i)%4 := by
  let digit (i : Fin 7) : Fin 4 := ⟨(w i%4).toNat, by omega⟩
  have good (i : Fin 7) : w i%4=(↑(digit i).val:ℤ)%4 := by dsimp [digit]; omega
  refine ⟨digit 0,digit 1,digit 2,digit 3,digit 4,digit 5,digit 6,?_⟩
  intro i
  fin_cases i <;> apply good

/-- Only the 32,768 closed residue-and-orientation conditions remain. -/
def allRows : Prop := ∀ a c d e f g k : Fin 4, ∀ p : Fin 2,
    checkResidues (residues a c d e f g k) p=true

end WangEight.Odd.Five
