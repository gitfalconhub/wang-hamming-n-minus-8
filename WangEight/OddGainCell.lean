import WangEight.OddCapCache

namespace WangEight.Odd

/-- For rank five only four singles and one double improve the parity
envelope. At rank four the even patterns are four singles or two singles
and two doubles. -/
def cellValue (b : Fin 3) (j s pos : ℕ) (a : ℤ) : ℕ :=
  if -10 ≤ a ∧ a ≤ 10 then
    let H := fun t : ℤ => quick b s (2*(a+t)-1)
    if j=5 then pos*H 1+(3-pos)*H (-1)
    else if s=4 then H 0
    else pos.choose 2 * H 2 + pos*(5-pos)*H 0 + (5-pos).choose 2 * H (-2)
  else 0

private def smallCells : Prop :=
  ∀ (b : Fin 3) (rank : Fin 2) (ss : Fin 5) (p : Fin 6) (v : Fin 21),
    let j := 4+rank.val
    let s := ss.val
    let a := (v.val:ℤ)-10
    (j=5 ∧ s=4 ∨ j=4 ∧ (s=4 ∨ s=2)) → s+p.val≤7 →
      cellValue b j s p.val a = layer b s (j-s) a (Even.canonical p.val (7-s-p.val))

set_option maxHeartbeats 0 in
private theorem table : smallCells := by unfold smallCells; decide +kernel

theorem cell_eq_layer (b : Fin 3) {j s p : ℕ} (a : ℤ)
    (form : j=5 ∧ s=4 ∨ j=4 ∧ (s=4 ∨ s=2)) (hp : s+p≤7) :
    cellValue b j s p a = layer b s (j-s) a (Even.canonical p (7-s-p)) := by
  have hj : 4≤j ∧ j≤5 := by omega
  have hs : s≤4 := by omega
  by_cases hr : -10≤a ∧ a≤10
  · have hv : ((a+10).toNat:ℤ)-10 = a := by omega
    have h := table b ⟨j-4,by omega⟩ ⟨s,by omega⟩ ⟨p,by omega⟩ ⟨(a+10).toNat,by omega⟩
    simpa only [Nat.add_sub_of_le hj.1,hv] using h (by simpa only [Nat.add_sub_of_le hj.1] using form) hp
  · rw [cellValue, if_neg hr]
    symm
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨ds,hds,rfl⟩ := List.mem_map.mp hz
    obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp hds
    have hu (v) (hm : v ∈ ds) : v=1 ∨ v=(-1:ℤ) := by
      have mem := sub.subset hm
      simp only [Even.canonical,List.mem_append] at mem
      rcases mem with m|m
      · exact Or.inl (List.eq_of_mem_replicate m)
      · exact Or.inr (List.eq_of_mem_replicate m)
    have bd := Even.sum_abs_bound ds hu
    have hb := b.isLt
    rw [len] at bd
    apply hit_zero_of_far
    split <;> omega

/-- The double-sign histogram suffices for each even singleton pattern. -/
theorem cell_exact (b : Fin 3) {j : ℕ} (g : Group) (x : Shape) (a : ℤ)
    (form : j=5 ∧ g.singles.length=4 ∨ j=4 ∧ (g.singles.length=4 ∨ g.singles.length=2))
    (size : g.singles.length+g.doubles.length=7) :
    cellValue b j g.singles.length (posCount g x) a = groupValue b j g (fun i=>direction (x i)) a := by
  let u := fun i => direction (x i)
  have hu (i) : u i=1 ∨ u i= -1 := by unfold u direction; split <;> simp
  have perm := Even.signs_perm _ (Even.marked_unit u hu g)
  have len := perm.length_eq
  simp only [List.length_map,Even.canonical,List.length_append,List.length_replicate] at len
  let p := posCount g x
  let q := (g.doubles.map (Even.marked u)).count (-1)
  change g.doubles.length = p+q at len
  have hc : g.singles.length+p≤7 := by omega
  have hq : 7-g.singles.length-p=q := by omega
  rw [cell_eq_layer b a form hc, hq]
  unfold groupValue
  rw [if_pos (by omega)]
  exact layer_perm _ _ _ _ perm.symm

end WangEight.Odd
