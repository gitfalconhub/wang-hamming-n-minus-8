import WangEight.OddCapCache

/-! Even numbers of singleton positions preserve their half-score modulo four under any even translation. Odd singleton counts retain a modulus of two. -/
namespace WangEight.Odd

def period (s : ℕ) : ℤ := if s%2=0 then 4 else 2

def finerEnvelope (b : Fin 3) (j : ℕ) (g : Group) (u : Shape) (parity : ℤ) : ℕ :=
  WangEight.Even.maxNat (permitted.map (fun a => if a%period g.singles.length=parity then groupValue b j g u a else 0))

theorem groupValue_le_finerEnvelope (b : Fin 3) (j : ℕ) (g : Group) (u : Shape) (a : ℤ)
    (hj : j≤5) (hu : ∀ i, u i=1 ∨ u i= -1) :
    groupValue b j g u a ≤ finerEnvelope b j g u (a%period g.singles.length) := by
  by_cases ha : -10 ≤ a ∧ a ≤ 10
  · apply WangEight.Even.member_le_max
    apply List.mem_map.mpr
    refine ⟨a,?_,by simp⟩
    obtain ⟨hl,hr⟩ := ha
    interval_cases a <;> decide
  · simp only [groupValue]
    split
    · rename_i h
      have s : g.singles.length ≤ 5 := by omega
      have l : j-g.singles.length≤3 := by omega
      unfold layer
      have eq : (((List.map (WangEight.Even.marked u) g.doubles).sublistsLen (j-g.singles.length)).map
        (fun ds => hit (2*b.val+1) g.singles.length (2*(a+ds.sum) - if g.singles.length%2=0 then 1 else 0))).sum=0 := by
        apply List.sum_eq_zero
        intro term hterm
        obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp hterm
        obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp hd
        have bd := WangEight.Even.sum_abs_bound ds (by
          intro d hds
          obtain ⟨p,_,rfl⟩ := List.mem_map.mp (sub.subset hds)
          have z := hu p.1
          unfold WangEight.Even.marked
          split <;> omega)
        have hb := b.isLt
        apply hit_zero_of_far
        split <;> omega
      rw [eq]
      omega
    · omega

def finerTable (b : Fin 3) (j s p n : ℕ) (par : ℤ) : ℕ :=
  if s≤j ∧ 2*j+s%2≤6+s then
    WangEight.Even.maxNat (permitted.map (fun a => if a%period s=par then layer b s (j-s) a (WangEight.Even.canonical p n) else 0))
  else 0

theorem finerEnvelope_table (b : Fin 3) (j : ℕ) (g : Group) (u : Shape)
    (hu : ∀ i, u i=1 ∨ u i= -1) (par : ℤ) :
    finerEnvelope b j g u par =
    finerTable b j g.singles.length ((g.doubles.map (WangEight.Even.marked u)).count 1)
      ((g.doubles.map (WangEight.Even.marked u)).count (-1)) par := by
  unfold finerEnvelope finerTable
  split
  · rename_i hs
    congr 1
    apply List.map_congr_left
    intro a _
    split
    · simp only [groupValue,if_pos hs]
      exact layer_perm b _ _ _ (WangEight.Even.signs_perm _ (WangEight.Even.marked_unit u hu g))
    · rfl
  · rename_i hn
    have e : ∀ a : ℤ, (if a%period g.singles.length=par then groupValue b j g u a else 0)=0 := by
      intro a; simp [groupValue,hn]
    simp [e,permitted,WangEight.Even.maxNat]

def finerCaps (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) : ℕ :=
  (groups.map (fun g => finerEnvelope b j g (fun i => direction (x i))
    ((halfOffset g.singles.length h (WangEight.Even.alternating (g.singles.map x)))%period g.singles.length))).sum

theorem groupValues_le_finerCaps (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : j≤5) :
    groupValues b h x j ≤ finerCaps b h x j := by
  apply List.sum_le_sum
  intro g _
  apply groupValue_le_finerEnvelope _ _ _ _ _ hj
  intro i
  unfold direction
  split <;> simp

theorem alt4 (l : List (Fin 7)) (x y : Shape) (q : ℤ)
    (eq : ∀ i, x i%4=(y i+2*q)%4) :
    WangEight.Even.alternating (l.map x)%4 =
    (WangEight.Even.alternating (l.map y) - if l.length%2=1 then 2*q else 0)%4 := by
  induction l with
  | nil => simp [WangEight.Even.alternating]
  | cons i l ih =>
    simp only [List.map_cons,WangEight.Even.alternating,List.length_cons]
    have e := eq i
    by_cases hp : l.length%2=1
    · rw [if_pos hp] at ih; rw [if_neg (by omega : ¬(l.length+1)%2=1)]; omega
    · rw [if_neg hp] at ih; rw [if_pos (by omega : (l.length+1)%2=1)]; omega

theorem finerCaps_congr (b : Fin 3) (h h' : ℤ) (x y : Shape) (j : ℕ) (q : ℤ)
    (eq : ∀ i, x i%4=(y i+2*q)%4) (eh : h%4=h'%4) :
    finerCaps b h x j=finerCaps b h' y j := by
  unfold finerCaps
  congr 1
  apply List.map_congr_left
  intro g _
  have orient : (fun i => direction (x i))=(fun i => direction (y i)) := by
    funext i; have e := eq i; unfold direction; split <;> split <;> omega
  rw [orient]
  congr 1
  have ae := alt4 g.singles x y q eq
  unfold halfOffset period
  by_cases hp : g.singles.length%2=0
  · simp only [if_pos hp,if_neg (by omega : ¬g.singles.length%2=1),sub_zero] at *; omega
  · simp only [if_neg hp,if_pos (by omega : g.singles.length%2=1)] at *; omega

/-- Omitted coordinates may be reduced modulo four before evaluation. -/
theorem decode_residue (x : Shape) (h : ℤ) (w : Shape)
    (hw : ∀ i, (omitOffsets x h i)%4 = w i%4) :
    h%4=(decodeH w)%4 ∧ ∀ i, (x i)%4=
      ((decodeX w (x 0%2)) i + 2*(x 0/2))%4 := by
  let v := omitOffsets x h
  have ev (i : Fin 7) : v i%4 = w i%4 := hw i
  have e0 := ev 0; have e1 := ev 1; have e2 := ev 2; have e3 := ev 3
  have e4 := ev 4; have e5 := ev 5; have e6 := ev 6
  constructor
  · have hh : h=decodeH v := (decodeH_omit x h).symm
    rw [hh]; unfold decodeH; omega
  · intro i
    have hi : x i = decodeX v (x 0) i := congrFun (decodeX_omit x h).symm i
    rw [hi]
    fin_cases i <;> simp [decodeX] <;> omega

end WangEight.Odd
