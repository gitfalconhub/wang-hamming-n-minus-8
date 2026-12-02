import WangEight.OddGain
import WangEight.OddGainCell

namespace WangEight.Odd

structure Entry where
  singles : List (Fin 7)
  positives : ℕ
  peak : ℕ

def prepareGain (b : Fin 3) (j : ℕ) (h : ℤ) (x : Shape) : List Entry :=
  (groups.filter (selectedGain j)).map fun g =>
    let p := posCount g x
    ⟨g.singles,p,quickCap b j g.singles.length p ((arg h x g)%2)⟩

def entryGain (b : Fin 3) (j : ℕ) (h : ℤ) (x : Shape) (t : Entry) : ℤ :=
  ((t.peak - cellValue b j t.singles.length t.positives (Even.alternating (t.singles.map x)-h) : ℕ) : ℤ)

def rankGain (b : Fin 3) (j : ℕ) (tags : List Entry) (h : ℤ) (x : Shape) : ℤ :=
  (tags.map (entryGain b j h x)).sum

private theorem geometry (g : Group) (hg : g∈groups) :
    g.singles.length≤5 ∧ g.singles.length+g.doubles.length=7 := by
  have hs : groups.all (fun t => decide
    (t.singles.length≤5 ∧ t.singles.length+t.doubles.length=7)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hs _ hg)

private theorem capTerm_quick (b : Fin 3) (j : ℕ) (h : ℤ) (x : Shape) (g : Group)
    (hg : g∈groups) (hj : 1≤j) (hj' : j≤5) :
    quickCap b j g.singles.length (posCount g x) ((arg h x g)%2) = capTerm b h x j g := by
  let u := fun i=>direction (x i)
  have hu (i) : u i=1 ∨ u i= -1 := by dsimp [u,direction]; split <;> simp
  have ht := (Even.signs_perm _ (Even.marked_unit u hu g)).length_eq
  simp only [List.length_map,Even.canonical,List.length_append,List.length_replicate] at ht
  have geo := geometry g hg
  rw [capTerm,envelope_table _ _ _ _ hu]
  apply quickCap_sound _ _ _ _ _ _ hj hj' geo.1
  · unfold posCount
    dsimp only [u] at ht ⊢
    omega
  · omega

private theorem prepare_congr (b : Fin 3) (j : ℕ) (h h' : ℤ) (x y : Shape)
    (hp : ∀ i, x i%2=y i%2) (hh : h%2=h'%2) : prepareGain b j h x = prepareGain b j h' y := by
  unfold prepareGain
  apply List.map_congr_left
  intro g _
  have he := Even.alternating_mod_eq g.singles x y hp
  have directionEq : (fun i => direction (x i)) = (fun i => direction (y i)) := by
    funext i; simp [direction,hp i]
  have z : posCount g x = posCount g y := by simp only [posCount,directionEq]
  have a : arg h x g % 2 = arg h' y g % 2 := by
    unfold arg halfOffset; split <;> omega
  simp only [z,a]

theorem rankGain_eq (b : Fin 3) {j : ℕ} (jr : j=4 ∨ j=5) (h h' : ℤ) (x y : Shape)
    (hp : ∀ i, x i%2=y i%2) (hh : h%2=h'%2) :
    rankGain b j (prepareGain b j h' y) h x = gain b h x j := by
  rw [←prepare_congr b j h h' x y hp hh]
  unfold rankGain prepareGain gain
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro g hg
  obtain ⟨mem,ss⟩ := List.mem_filter.mp hg
  obtain ⟨ev,small,bound⟩ := of_decide_eq_true ss
  have geo := geometry g mem
  have form : j=5 ∧ g.singles.length=4 ∨ j=4 ∧ (g.singles.length=4 ∨ g.singles.length=2) := by omega
  have a : Even.alternating (g.singles.map x)-h = arg h x g := by simp [arg,halfOffset,ev,sub_eq_add_neg]
  simp only [Function.comp_apply,entryGain]
  rw [capTerm_quick _ _ _ _ _ mem (by omega) (by omega),a,cell_exact b g x _ form geo.2,exactTerm]
  apply Nat.cast_sub
  apply groupValue_le_envelope _ _ _ _ _ (by omega)
  intro i; unfold direction; split <;> simp

/-- Stop as soon as computed improvements pay the remaining deficit. -/
def accumulateUntil (f : Entry → ℤ) (weight : ℤ) : List Entry → ℤ → Bool
  | [], credit => decide (0≤credit)
  | t::ts, credit =>
    if 0≤credit then true else accumulateUntil f weight ts (credit+weight*f t)

theorem accumulateUntil_sound (f : Entry → ℤ) (weight : ℤ) (terms : List Entry) (credit : ℤ)
    (non : ∀ u∈terms, 0≤f u) (hw : 0≤weight) (pass : accumulateUntil f weight terms credit = true) :
    0≤credit+weight*(terms.map f).sum := by
  induction terms generalizing credit with
  | nil => simpa [accumulateUntil] using pass
  | cons t ts ih =>
    have nn := non t (by simp)
    have nns : ∀ u∈ts, 0≤f u := fun u hz => non u (by simp [hz])
    rw [accumulateUntil] at pass
    split at pass
    · have sum : 0 ≤ ((t::ts).map f).sum := List.sum_nonneg (fun z hz => by
        obtain ⟨v,hm,rfl⟩ := List.mem_map.mp hz; exact non v hm)
      positivity
    · have o := ih _ nns pass
      simpa [mul_add,add_assoc] using o

end WangEight.Odd
