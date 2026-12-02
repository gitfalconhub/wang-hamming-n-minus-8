import WangEight.OddParityBounds
import WangEight.OddFineTable
import WangEight.OddResidueTop
import WangEight.OddClipped

namespace WangEight.Odd.Middle

def clipped (clip : Bool) (d : ℤ) : ℤ := if clip then min 0 d else d

private theorem clipped_le (clip : Bool) (d : ℤ) : clipped clip d≤d := by
  cases clip <;> simp [clipped]

def rowLower (clip : Bool) (b : Fin 3) (h : ℤ) (x : Shape) (start top j : ℕ) : ℤ :=
  if j=6 then top else
    clipped clip (if start≤j then ((7:ℕ).choose j * fastRef b.val j : ℕ)-(fineSum b h x j : ℤ)
      else cachedLower b h x j)

def passAt (clip : Bool) (m : ℕ) (b : Fin 3) (w : Shape) (z : ℤ) : Bool :=
  let h:=decodeH w
  let x:=decodeX w z
  let top:=positiveMinimum b w
  [6,5,4,3].any fun start=>decide (0≤weightedSum m (rowLower clip b h x start top))

def passes (b : Fin 3) (w : Shape) (z : ℤ) : Bool := passAt true (startHigh b) b w z

def fixedPasses (b : Fin 3) (m : ℕ) (w : Shape) (z : ℤ) : Bool := passAt false m b w z

private theorem residueBounds (clip : Bool) (b : Fin 3) (h : ℤ) (x w : Shape)
    (hw : ∀ i, (omitOffsets x h i)%4 = w i%4) (checks : capChecks b)
    (start top : ℕ) (hs : 3≤start) (ht : top≤topTotal b (omitOffsets x h)) (j : ℕ)
    (one : 1≤j) (six : j≤6) :
    rowLower clip b (decodeH w) (decodeX w (x 0%2)) start top j ≤ signedDeficit b h (shapeList x) j := by
  let y:=decodeX w (x 0%2)
  obtain ⟨dh,dx⟩:=decode_residue x h w hw
  unfold rowLower
  split
  · rename_i hj
    subst j
    rw [signedDeficit_six]
    exact_mod_cast ht
  · rename_i hj
    have five : j≤5 := by omega
    apply le_trans (clipped_le _ _)
    split
    · rename_i use
      rw [signed_eq_ref_sub_mass b h x j six,Regroup.mass_grouped b h x j one five,
        fineSum_eq _ _ _ _ (by omega) five]
      have eq := finerCaps_congr b h (decodeH w) x y j (x 0/2) dx dh
      have le := groupValues_le_finerCaps b h x j five
      dsimp only [y] at eq
      omega
    · have eh : h%2=(decodeH w)%2 := by omega
      have ex (i) : x i%2=y i%2 := by have hi:=dx i; dsimp [y]; omega
      have c:=cachedLower_le b h x j one five checks
      change cachedLower b (decodeH w) y j ≤ _
      rwa [show cachedLower b (decodeH w) y j=cachedLower b h x j by
        unfold cachedLower; rw [cachedCap_congr b h (decodeH w) x y j ex eh]]

theorem positive_of_passes (b : Fin 3) (h : ℤ) (x : Shape) (m : ℕ) (hm : startHigh b≤m)
    (checks : capChecks b) (hp : topTotal b (omitOffsets x h)≠0)
    (pass : passes b (modShape (omitOffsets x h)) (x 0%2) = true) :
    0≤localMargin b h (shapeList x) m := by
  let w:=modShape (omitOffsets x h)
  let t:=positiveMinimum b w
  let y:=decodeX w (x 0%2)
  obtain ⟨start,mem,p⟩ := List.any_eq_true.mp pass
  have hs : 3≤start := by simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; omega
  let d:=rowLower true b (decodeH w) y start t
  have c : 0≤weightedSum (startHigh b) d := of_decide_eq_true p
  have low (j : ℕ) (_ : 1≤j) (hj : j≤5) : d j≤0 := by
    simp only [d,rowLower,if_neg (show j≠6 by omega),clipped,if_true]
    exact min_le_left _ _
  apply (clipped_future b d m hm low c).trans (weightedSum_mono _ _ _ _)
  intro j j1 j6
  apply residueBounds true _ _ _ _ _ checks _ _ hs (positiveMinimum_le _ _ hp) j j1 j6
  intro i; simp [w,modShape]

theorem fixed_of_passes (b : Fin 3) (h : ℤ) (x : Shape) (m : ℕ)
    (checks : capChecks b) (hp : topTotal b (omitOffsets x h)≠0)
    (pass : fixedPasses b m (modShape (omitOffsets x h)) (x 0%2) = true) :
    0≤localMargin b h (shapeList x) m := by
  let w:=modShape (omitOffsets x h)
  let t:=positiveMinimum b w
  let y:=decodeX w (x 0%2)
  obtain ⟨start,mem,p⟩ := List.any_eq_true.mp pass
  have hs : 3≤start := by simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; omega
  let d:=rowLower false b (decodeH w) y start t
  have c : 0≤weightedSum m d := of_decide_eq_true p
  apply c.trans (weightedSum_mono _ _ _ _)
  intro j j1 j6
  apply residueBounds false _ _ _ _ _ checks _ _ hs (positiveMinimum_le _ _ hp) j j1 j6
  intro i; simp [w,modShape]

end WangEight.Odd.Middle
