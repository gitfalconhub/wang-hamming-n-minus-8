import WangEight.OddFiveModRows
import WangEight.OddParityBounds

namespace WangEight.Odd.Five
open WangEight.Odd

theorem from_lowers (x : Shape) (h : ℤ) (m : ℕ) (hm : 11≤m) (a c d : ℤ) (t : ℕ)
    (ok : Coefficients a c d t) (ha : a≤signedDeficit 2 h (shapeList x) 3)
    (hc : c≤signedDeficit 2 h (shapeList x) 4) (hd : d≤signedDeficit 2 h (shapeList x) 5)
    (ht : t≤topTotal 2 (omitOffsets x h)) : 0≤localMargin 2 h (shapeList x) m := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm]
  apply (polynomial _ _ _ _ (Int.natCast_nonneg _) ok.1 ok.2 ok.3 z).trans
  apply weightedSum_mono
  intro j hj h6
  interval_cases j
  · exact signed_lower_bound 2 h (shapeList x) 1
  · exact signed_lower_bound 2 h (shapeList x) 2
  · exact ha
  · exact hc
  · exact hd
  · rw [signedDeficit_six]; change (t:ℤ) ≤ _; exact_mod_cast ht

theorem positive_of_residues (tests : capChecks 2) (rows : allRows) (x : Shape) (h : ℤ)
    (m : ℕ) (hm : 11≤m) (ht : 0<topTotal 2 (omitOffsets x h)) : 0≤localMargin 2 h (shapeList x) m := by
  by_cases high : 39≤topTotal 2 (omitOffsets x h)
  · exact nonnegHigh 2 m h x hm high
  obtain ⟨a,c,d,e,f,g,k,hw⟩ := represented (omitOffsets x h)
  let w := residues a c d e f g k
  let p : Fin 2 := ⟨(x 0%2).toNat,by omega⟩
  have hp : (p.val:ℤ)=x 0%2 := by dsimp [p]; omega
  let y := decodeX w (p.val:ℤ)
  let H := decodeH w
  have bridge := decode_residue x h w hw
  have e4 (i : Fin 7) : x i%4=(y i+2*(x 0/2))%4 := by simpa [y,hp] using bridge.2 i
  have e2 (i : Fin 7) : x i%2=y i%2 := by have := e4 i; omega
  have HH : h%4=H%4 := bridge.1
  have mincost := minimum_sound _ _ hw (by omega)
  have Hc (j : ℕ) (hj : 3≤j) (hj' : j≤5) : cheap H y j ≤ signedDeficit 2 h (shapeList x) j := by
    have r := caps_congr 2 h H x y j e2 (by omega)
    rw [←cached_eq_caps _ _ _ _ (by omega) hj' tests,←cached_eq_caps _ _ _ _ (by omega) hj' tests] at r
    unfold cheap
    rw [←r]
    exact cachedLower_le _ _ _ _ (by omega) hj' tests
  have Hf (j : ℕ) (hj : 3≤j) (hj' : j≤5) : fine H y j ≤ signedDeficit 2 h (shapeList x) j := by
    rw [fine,fineSum_eq _ _ _ _ hj hj',←finerCaps_congr 2 h H x y j (x 0/2) e4 HH,
      signed_eq_ref_sub_mass _ _ _ _ (by omega), Regroup.mass_grouped _ _ _ _ (by omega) hj']
    have le := groupValues_le_finerCaps 2 h x j hj'
    exact sub_le_sub_left (by exact_mod_cast le) _
  have ok := rows a c d e f g k p
  change (minimumCost w==0 || stages H y (minimumCost w))=true at ok
  have mpos : minimumCost w ≠ 0 := by intro eq; exact (Nat.ne_of_gt ht) (mincost.2.mp eq)
  simp only [beq_iff_eq, Bool.or_eq_true, mpos, false_or,stages,decide_eq_true_eq] at ok
  rcases ok with ok | ok | ok
  · exact from_lowers x h m hm _ _ _ _ ok (Hc 3 (by decide) (by decide)) (Hc 4 (by decide) (by decide)) (Hc 5 (by decide) (by decide)) mincost.1
  · exact from_lowers x h m hm _ _ _ _ ok (Hc 3 (by decide) (by decide)) (Hc 4 (by decide) (by decide)) (Hf 5 (by decide) (by decide)) mincost.1
  · exact from_lowers x h m hm _ _ _ _ ok (Hc 3 (by decide) (by decide)) (Hf 4 (by decide) (by decide)) (Hf 5 (by decide) (by decide)) mincost.1

end WangEight.Odd.Five
