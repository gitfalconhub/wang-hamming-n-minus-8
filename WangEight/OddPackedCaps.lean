import WangEight.OddPackedData

namespace WangEight.Odd.Packed
open WangEight.ResidueLanes
set_option maxRecDepth 50000

private theorem pack_lookup {α : Type} (n : ℕ) (gs : List α) (cell : α→Bool→ℕ) (bit : α→ℕ→Bool)
    (masks : List ℕ) (u : ℕ) (result : ℕ→ℕ)
    (hm : masks=gs.map (fun g=>pack n (fun i=>bitDigit (bit g i))))
    (hu : u=pack n (fun _=>1))
    (hr : ∀ i, result i=(gs.map (fun g=>cell g (bit g i))).sum) :
    (gs.zipWith (fun g v=>cell g false*(u-v)+cell g true*v) masks).sum = pack n result := by
  subst masks u
  rw [List.zipWith_map_right,List.zipWith_self,funext hr,pack_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g _
  have switch : (fun i=>cell g (bit g i))=(fun i=>if bit g i then cell g true else cell g false) := by
    funext i; cases bit g i <;> rfl
  rw [switch,pack_switch]

theorem caps_eq (b : Fin 3) (j : ℕ) (p : Shape) (z : ℤ) :
    caps b j p z=pack 128 (fun i=>fineSum b (decodeH (addHigh p (digits i))) (decodeX (addHigh p (digits i)) z) j) :=
  pack_lookup 128 groups (groupCell b j p z) (fun g i=>highBit g (digits i)) maskData unitMask _
    maskData_eq unitMask_eq (fun i=>fineSum_high b j p (digits i) z)

private theorem sizes : groups.all (fun g=>decide (g.singles.length≤5 ∧ g.doubles.length≤7))=true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem capBound : ∀ (b : Fin 3) (j s : Fin 6) (p : Fin 8) (r : Fin 4),
    fineQuick b j.val s.val p.val (r.val:ℤ)≤48 := by decide +kernel

private theorem fine_bound (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj' : j≤5) : fineSum b h x j<base := by
  let cell (g : Group) := fineQuick b j g.singles.length (posCount g x) ((arg h x g)%period g.singles.length)
  have small (g : Group) (hg : g∈groups) : cell g≤48 := by
    obtain ⟨hs,hd⟩ := of_decide_eq_true (List.all_eq_true.mp sizes _ hg)
    let r := (arg h x g)%period g.singles.length
    have hp : posCount g x≤7 := by
      unfold posCount
      have t := List.count_le_length (a:=(1:ℤ)) (l:=g.doubles.map (WangEight.Even.marked (fun i=>direction (x i))))
      simpa only [List.length_map] using t.trans (by simpa only [List.length_map] using hd)
    have hr : 0≤r ∧ r<4 := by
      unfold r period
      split <;> constructor <;> omega
    have d := capBound b ⟨j,by omega⟩ ⟨g.singles.length,by omega⟩ ⟨posCount g x,by omega⟩ ⟨r.toNat,by omega⟩
    simpa only [Int.toNat_of_nonneg hr.1] using d
  have total (xs : List Group) (sub : ∀ g∈xs, g∈groups) : (xs.map cell).sum≤48*xs.length := by
    induction xs with
    | nil => simp
    | cons g xs ih =>
      have v := small g (sub g (by simp))
      have e := ih (by intro a ha; exact sub a (by simp [ha]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have u := total groups (by simp)
  have count : groups.length=120 := by decide
  change (groups.map cell).sum < base
  rw [count] at u
  dsimp only [base]; omega

theorem fine_lane (b : Fin 3) (j : ℕ) (p : Shape) (z : ℤ) {i : ℕ} (hi : i<128)
    (_hj : 3≤j) (hj' : j≤5) :
    lane i (caps b j p z) = fineSum b (decodeH (addHigh p (digits i))) (decodeX (addHigh p (digits i)) z) j := by
  rw [caps_eq]
  exact lane_pack _ (fun _ _=>fine_bound _ _ _ _ hj') hi

end WangEight.Odd.Packed
