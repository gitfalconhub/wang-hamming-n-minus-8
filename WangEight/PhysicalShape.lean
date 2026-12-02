import WangEight.Physical

namespace WangEight.Physical
open WangEight.Endpoints
open WangEight.Odd (Shape shapeList omitOffsets)

/-- Cumulative variation in the half-levels after the first selected pair. -/
def travel (h : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::xs => |first h xs-level x| + travel h xs

theorem Walk.travel_le {m a h xs} (w : Walk m a h xs) : |first h xs-a|+travel h xs ≤ m := by
  induction w with
  | nil a => simp [first,travel]
  | @skip m a b h xs step rest ih =>
    have ht := abs_add_le (first h xs-b) (b-a)
    rw [show first h xs-b+(b-a)=first h xs-a by ring] at ht
    omega
  | @take m b h x xs step rest ih =>
    have hs : |b-level x|≤1 := by
      have : direction x=1 ∨ direction x= -1 := by unfold direction; split <;> simp_all
      rw [abs_le]; rcases this with u|u <;> rcases step with e|e <;> omega
    have ht := abs_add_le (first h xs-b) (b-level x)
    rw [show first h xs-b+(b-level x)=first h xs-level x by ring] at ht
    change |level x-level x| + (|first h xs-level x|+travel h xs) ≤ (m+1:ℕ)
    rw [sub_self,abs_zero,zero_add]; omega

private theorem near_add (a b u : ℤ) : near (a+b) u ≤ |b|+near a u := by
  unfold near
  by_cases h : |a| ≤ |a-u|
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by simpa only [add_comm] using abs_add_le a b)
  · rw [min_eq_right (le_of_not_ge h)]
    apply (min_le_right _ _).trans
    rw [show a+b-u=(a-u)+b by ring]
    exact (abs_add_le _ _).trans_eq (add_comm _ _)

/-- Minimum cost with the absolute initial half-prefix level retained. -/
def anchoredCost (x : Shape) (h : ℤ) : ℤ := cost 0 h (shapeList x)

/-- Necessary even-length cost after removing the common height translation. -/
def cyclicCost (x : Shape) (h : ℤ) : ℤ :=
  7 + near (level (x 1)-level (x 0)) (direction (x 0)) + near (level (x 2)-level (x 1)) (direction (x 1)) + near (level (x 3)-level (x 2)) (direction (x 2)) + near (level (x 4)-level (x 3)) (direction (x 3)) + near (level (x 5)-level (x 4)) (direction (x 4)) + near (level (x 6)-level (x 5)) (direction (x 5)) + near (h-level (x 6)+level (x 0)) (direction (x 6))

theorem Walk.anchored_bound {m h} {x : Shape} (w : Walk m 0 h (shapeList x)) :
    anchoredCost x h ≤ m := w.cost_le

theorem Walk.cyclic_bound {m h} {x : Shape} (w : Walk m 0 h (shapeList x)) :
    cyclicCost x h ≤ m := by
  have hc := w.cost_le
  simp only [shapeList,cost,first,gaps,sub_zero,add_zero] at hc
  have ht := near_add (h-level (x 6)) (level (x 0)) (direction (x 6))
  unfold cyclicCost; omega

theorem Walk.offset_bound {m h} {x : Shape} (w : Walk m 0 h (shapeList x)) (i : Fin 7) :
    |omitOffsets x h i|+3 ≤ m := by
  fin_cases i
  · have e : Walk m 0 h [x 1,x 2,x 3,x 4,x 5,x 6] := w.sublist (List.Sublist.cons _ (List.Sublist.refl _))
    simpa [omitOffsets] using e.six_offsets
  · have e : Walk m 0 h [x 0,x 2,x 3,x 4,x 5,x 6] := w.sublist (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _)))
    simpa [omitOffsets] using e.six_offsets
  · have e : Walk m 0 h [x 0,x 1,x 3,x 4,x 5,x 6] := w.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))))
    simpa [omitOffsets] using e.six_offsets
  · have e : Walk m 0 h [x 0,x 1,x 2,x 4,x 5,x 6] := w.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _)))))
    simpa [omitOffsets] using e.six_offsets
  · have e : Walk m 0 h [x 0,x 1,x 2,x 3,x 5,x 6] := w.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))))))
    simpa [omitOffsets] using e.six_offsets
  · have e : Walk m 0 h [x 0,x 1,x 2,x 3,x 4,x 6] := w.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _)))))))
    simpa [omitOffsets] using e.six_offsets
  · have e : Walk m 0 h [x 0,x 1,x 2,x 3,x 4,x 5] := w.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))))))))
    simpa [omitOffsets] using e.six_offsets

private theorem spread (a b c : ℤ) :
    |b-a-2*c| ≤ 2*|level b-level a-c|+1 := by
  have ha : 2*level a-1≤a ∧ a≤2*level a := by unfold level; omega
  have hb : 2*level b-1≤b ∧ b≤2*level b := by unfold level; omega
  rw [abs_le]
  have := neg_abs_le (level b-level a-c)
  have := le_abs_self (level b-level a-c)
  omega

def variation (w : Shape) : ℤ :=
  |w 1-w 0| + |w 2-w 1| + |w 3-w 2| + |w 4-w 3| + |w 5-w 4| + |w 6-w 5| + |w 0+w 6|

theorem Walk.variation_bound {m h} {x : Shape} (w : Walk m 0 h (shapeList x)) :
    variation (omitOffsets x h) ≤ 2*(m:ℤ)+7 := by
  have walk := w.travel_le
  simp only [shapeList,first,travel,sub_zero,add_zero] at walk
  have e0 : |omitOffsets x h 1-omitOffsets x h 0| ≤ 2*|level (x 1)-level (x 0)|+1 := by
    have hx : |omitOffsets x h 1-omitOffsets x h 0| = |x 1-x 0| := by
      rw [abs_eq_abs]; simp [omitOffsets]; omega
    rw [hx]; simpa only [mul_zero,sub_zero] using spread (x 0) (x 1) 0
  have e1 : |omitOffsets x h 2-omitOffsets x h 1| ≤ 2*|level (x 2)-level (x 1)|+1 := by
    have hx : |omitOffsets x h 2-omitOffsets x h 1| = |x 2-x 1| := by
      rw [abs_eq_abs]; simp [omitOffsets]
    rw [hx]; simpa only [mul_zero,sub_zero] using spread (x 1) (x 2) 0
  have e2 : |omitOffsets x h 3-omitOffsets x h 2| ≤ 2*|level (x 3)-level (x 2)|+1 := by
    have hx : |omitOffsets x h 3-omitOffsets x h 2| = |x 3-x 2| := by
      rw [abs_eq_abs]; simp [omitOffsets]
    rw [hx]; simpa only [mul_zero,sub_zero] using spread (x 2) (x 3) 0
  have e3 : |omitOffsets x h 4-omitOffsets x h 3| ≤ 2*|level (x 4)-level (x 3)|+1 := by
    have hx : |omitOffsets x h 4-omitOffsets x h 3| = |x 4-x 3| := by
      rw [abs_eq_abs]; simp [omitOffsets]
    rw [hx]; simpa only [mul_zero,sub_zero] using spread (x 3) (x 4) 0
  have e4 : |omitOffsets x h 5-omitOffsets x h 4| ≤ 2*|level (x 5)-level (x 4)|+1 := by
    have hx : |omitOffsets x h 5-omitOffsets x h 4| = |x 5-x 4| := by
      rw [abs_eq_abs]; simp [omitOffsets]
    rw [hx]; simpa only [mul_zero,sub_zero] using spread (x 4) (x 5) 0
  have e5 : |omitOffsets x h 6-omitOffsets x h 5| ≤ 2*|level (x 6)-level (x 5)|+1 := by
    have hx : |omitOffsets x h 6-omitOffsets x h 5| = |x 6-x 5| := by
      rw [abs_eq_abs]; simp [omitOffsets]
    rw [hx]; simpa only [mul_zero,sub_zero] using spread (x 5) (x 6) 0

  have ew : omitOffsets x h 0+omitOffsets x h 6=x 6-x 0-2*h := by simp [omitOffsets]; ring
  have endBound := spread (x 0) (x 6) h
  have tri : |level (x 6)-level (x 0)-h| ≤ |h-level (x 6)|+|level (x 0)| := by
    rw [show level (x 6)-level (x 0)-h = -((h-level (x 6))+level (x 0)) by ring,abs_neg]
    exact abs_add_le _ _
  unfold variation
  rw [ew]
  omega

/-- The half-spin budget also applies with all the marked groups discarded. -/
theorem Walk.total_bound {m h xs} (w : Walk m 0 h xs) : |h|≤m := by
  have wn : Walk m 0 h [] := w.sublist (List.nil_sublist _)
  simpa [cost,first,gaps] using wn.cost_le

private theorem level_shift (x c : ℤ) : level (x+2*c) = level x+c := by
  unfold level; omega

private theorem direction_shift (x c : ℤ) : direction (x+2*c) = direction x := by
  unfold direction; split <;> split <;> omega

/-- The even checker can retain just the common translation modulo two. -/
theorem cyclicCost_shift (x : Shape) (h c : ℤ) :
    cyclicCost (fun i => x i+2*c) h = cyclicCost x h := by
  simp only [cyclicCost,level_shift,direction_shift,add_sub_add_right_eq_sub]
  rw [show h-(level (x 6)+c)+(level (x 0)+c) = h-level (x 6)+level (x 0) by ring]

end WangEight.Physical
