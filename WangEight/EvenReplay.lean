import WangEight.EvenCache

namespace WangEight.Even

def costSum (b : Fin 3) (ws : List ℤ) : ℤ := (ws.map (singleCost b)).sum
def least (b : Fin 3) (r : ℤ) : ℤ := if r=0 then 0 else topGain b

def leastSum (b : Fin 3) (r : List ℤ) : ℤ := (r.map (least b)).sum

theorem least_cost (b : Fin 3) (w : ℤ) : least b (w%2) ≤ singleCost b w := by
  unfold least
  split
  · exact cost_nonneg b w
  · have h := top_gain_gap b w (by omega)
    unfold singleCost; omega

theorem least_costSum (b : Fin 3) (ws : List ℤ) : leastSum b (ws.map (·%2)) ≤ costSum b ws := by
  simp only [leastSum,costSum,List.map_map,Function.comp_def]
  exact List.sum_le_sum (fun w _ => least_cost b w)

def options (m : ℕ) (p : ℤ) : List ℤ :=
  let r := (m-3:ℕ)
  (((List.range (2*r+1)).map (fun k : ℕ => (k:ℤ)-(r:ℤ)))).filter (fun w=>w%2=p)

theorem mem_option (m : ℕ) (w : ℤ) (hw : |w|+3≤(m:ℤ)) : w∈options m (w%2) := by
  have h := abs_le.mp (show |w|≤(m:ℤ)-3 by omega)
  unfold options
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(w+(m-3:ℕ)).toNat, List.mem_range.mpr ?_, ?_⟩,by simp⟩ <;> omega

def rough (m : ℕ) (lo : ℕ→ℤ) : ℤ :=
  weight m 1*lo 1 + weight m 2*lo 2 + weight m 3*lo 3 + weight m 4*lo 4 + weight m 5*lo 5

def finish (b : Fin 3) (m : ℕ) (lo : ℕ→ℤ) (base : ℤ) (e : ℤ) (ws : List ℤ) (loss : ℤ) : Bool :=
  if loss=0 then true else
    let w := fromList ws
    let h := decodeH w
    let xs := shapeList (decodeX w e)
    let withFive := base+weight m 6*loss + weight m 5*(fastD5 b h xs - lo 5)
    if 0≤withFive then true else decide (0≤withFive+weight m 4*(signedDeficit b h xs 4 - lo 4))

def replay (b : Fin 3) (m : ℕ) (lo : ℕ→ℤ) (base : ℤ) (e : ℤ) :
    List ℤ → List ℤ → ℤ → Bool
  | [],rev,loss =>
    if 0≤base+weight m 6*loss then true else finish b m lo base e rev.reverse loss
  | p::ps,rev,loss =>
    if 0≤base+weight m 6*(loss+leastSum b (p::ps)) then true
    else (options m p).all (fun w => replay b m lo base e ps (w::rev) (loss+singleCost b w))

theorem replay_sound (b : Fin 3) (m : ℕ) (lo : ℕ→ℤ) (base e : ℤ) (ws rev : List ℤ) (acc : ℤ)
    (box : ∀ w∈ws, |w|+3≤(m:ℤ))
    (ok : replay b m lo base e (ws.map (·%2)) rev acc=true) :
    0≤base+weight m 6*(acc+costSum b ws) ∨
      finish b m lo base e (rev.reverse++ws) (acc+costSum b ws)=true := by
  induction ws generalizing rev acc with
  | nil =>
    simp only [List.map_nil,replay] at ok
    simp only [costSum,List.map_nil,List.sum_nil,add_zero,List.append_nil]
    split at ok <;> simp_all
  | cons w ws ih =>
    simp only [List.map_cons,replay] at ok
    split at ok
    · rename_i hi
      left
      have h := least_costSum b (w::ws)
      have non : 0≤weight m 6 := by unfold weight; positivity
      apply hi.trans
      gcongr; exact h
    · have applyw := List.all_eq_true.mp ok w (mem_option m w (box w (by simp)))
      have reduced := ih (w::rev) (acc+singleCost b w) (fun q hq=>box q (by simp [hq])) applyw
      simpa only [costSum, List.map_cons,List.sum_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append,add_assoc] using reduced

def sector (b : Fin 3) (m : ℕ) (r : List ℤ) (e : ℤ) : Bool :=
  let lo := cached b r e
  replay b m lo (rough m lo) e r [] 0

def checkLength (b : Fin 3) (m : ℕ) : Bool :=
  (bitRows 7).all (fun r => ([0,1] : List ℤ).all (fun e=>sector b m r e))

end WangEight.Even
