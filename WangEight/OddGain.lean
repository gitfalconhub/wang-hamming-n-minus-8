import WangEight.OddGroups
import WangEight.OddFast

namespace WangEight.Odd

def arg (h : ℤ) (x : Shape) (g : Group) :=
  halfOffset g.singles.length h (Even.alternating (g.singles.map x))

def capTerm (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (g : Group) : ℕ :=
  envelope b j g (fun i => direction (x i)) ((arg h x g)%2)

def exactTerm (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (g : Group) : ℕ :=
  groupValue b j g (fun i => direction (x i)) (arg h x g)

def selectedGain (j : ℕ) (g : Group) : Bool :=
  decide (g.singles.length%2=0 ∧ g.singles.length≤j ∧ 2*j≤6+g.singles.length)

def gain (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) : ℤ :=
  ((groups.filter (selectedGain j)).map fun g => (capTerm b h x j g : ℤ)-exactTerm b h x j g).sum

theorem group_gain_bound (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : j≤5) :
    (groupValues b h x j : ℤ) + gain b h x j ≤ caps b h x j := by
  have term (g : Group) : exactTerm b h x j g ≤ capTerm b h x j g := by
    apply groupValue_le_envelope _ _ _ _ _ hj
    intro i; unfold direction; split <;> simp
  unfold groupValues caps gain
  change (((groups.map (exactTerm b h x j)).sum : ℕ) : ℤ) + _ ≤ (((groups.map (capTerm b h x j)).sum : ℕ) : ℤ)
  generalize groups = gs
  induction gs with
  | nil => simp
  | cons a gs ih =>
    have ht := term a
    by_cases v : selectedGain j a = true
    · simp only [List.filter_cons_of_pos v, List.map_cons,List.sum_cons, Nat.cast_add]
      omega
    · simp only [List.filter_cons_of_neg v,List.map_cons,List.sum_cons,Nat.cast_add]
      omega

theorem alt_add (xs : List ℤ) (z : ℤ) : Even.alternating (xs.map (·+z)) =
    Even.alternating xs - (if xs.length%2=0 then 0 else z) := by
  induction xs with
  | nil => simp [Even.alternating]
  | cons a xs ih =>
    simp only [List.map_cons,Even.alternating,List.length_cons,ih]
    split <;> split <;> omega

private theorem term_gain_shift (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (g : Group)
    (ev : g.singles.length%2=0) (q : ℤ) :
    (capTerm b h (fun i => x i+2*q) j g : ℤ)-exactTerm b h (fun i=>x i+2*q) j g =
      (capTerm b h x j g : ℤ)-exactTerm b h x j g := by
  have dirs : (fun i => direction (x i+2*q)) = (fun i => direction (x i)) := by
    funext i; unfold direction; split <;> split <;> omega
  have val : arg h (fun i => x i+2*q) g = arg h x g := by
    unfold arg
    have e : g.singles.map (fun i=> x i+2*q) = (g.singles.map x).map (·+2*q) := by simp
    rw [e,alt_add,List.length_map,if_pos ev,sub_zero]
  simp only [capTerm,exactTerm,dirs,val]

theorem gain_shift (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (q : ℤ) :
    gain b h (fun i=>x i+2*q) j = gain b h x j := by
  unfold gain
  congr 1
  apply List.map_congr_left
  intro g hg
  have sel := of_decide_eq_true (List.mem_filter.mp hg).2
  exact term_gain_shift _ _ _ _ g sel.1 q

theorem gain_origin (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) :
    gain b h x j = gain b h (decodeX (omitOffsets x h) (x 0%2)) j := by
  let w := omitOffsets x h
  have he : x = (fun i => decodeX w (x 0%2) i + 2*(x 0/2)) := by
    have hx := decodeX_omit x h
    change decodeX w (x 0) = x at hx
    funext i
    have hv := congrFun hx i
    fin_cases i <;> simp [decodeX] at hv ⊢ <;> omega
  calc
    _ = gain b h (fun i => decodeX w (x 0%2) i+2*(x 0/2)) j := congrArg (fun v => gain b h v j) he
    _ = _ := gain_shift _ _ _ _ _

end WangEight.Odd
