module

public import DiskCovering.N29.Lower.Residual.Bridge.Trace
public import DiskCovering.N29.Lower.Residual.Bridge.WindowData
meta import DiskCovering.N29.Lower.Residual.Bridge.Trace
meta import DiskCovering.N29.Lower.Residual.Bridge.WindowData

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Floyd
open DiskCovering.N29.Lower.Classification

abbrev Mtx := Vector (Vector ℚ 17) 17
structure Graph where
  see : Vector (Vector Bool 17) 10
  touch : Vector (Vector Bool 10) 10

def graph (F : Rows) : Graph :=
  ⟨Vector.ofFn (fun x => Vector.ofFn (fun i => decide (CanSee F x i i ∨ CanSee F x (prevOwner i) i))),
   Vector.ofFn (fun x => Vector.ofFn (fun y => decide (x≠y ∧ edge F (inner x) (inner y))))⟩

def allowed (G : Graph) (w : Bool) (i j : I) :=
  (turnLimit w<(steps i j:ℚ)*arcTurnCap ∧ (steps i j:ℚ)*arcTurnCap<1-turnLimit w) ∧
  ∃ x y : S,(G.see.get x).get i=true ∧ (G.see.get y).get j=true ∧
    (if w then (G.touch.get x).get y=true else x=y)
instance (G : Graph) (w : Bool) (i j : I) : Decidable (allowed G w i j) := by unfold allowed; infer_instance

def initial (G : Graph) (i j : I) : ℚ :=
  min (if j=next17 i then (arcTurnCap-wrap i j) else 2)
    (min (if i=next17 j then wrap j i else 2)
      (min (if allowed G false i j then turnLimit false-wrap i j else 2)
           (if allowed G true i j then turnLimit true-wrap i j else 2)))

def relax (B : Mtx) (k : I) : Mtx := Vector.ofFn (fun i => Vector.ofFn (fun j =>
  min ((B.get i).get j) (((B.get i).get k)+((B.get k).get j))))
def matrix (F : Rows) : Mtx :=
  let G := graph F
  let M : Mtx := Vector.ofFn (fun i => Vector.ofFn (initial G i))
  (List.finRange 17).foldl relax M

def check (F : Rows) := decide (∀ i : I,0≤((matrix F).get i).get i)

noncomputable section
open scoped Classical
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17} {F : Rows}

private theorem get_fn {α : Type*} {k : ℕ} (f : Fin k→α) (i : Fin k) :
    (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=f i
  simp only [Vector.getElem_ofFn]

private theorem rod (Z : Realization D hb F) (hc : covers n d r) (hu : r≤(Root.cap:ℝ))
    (w : Bool) {i j : I} (h : allowed (graph F) w i j) :
    turn D hb j-turn D hb i≤((turnLimit w-wrap i j:ℚ):ℝ) := by
  obtain ⟨cut,x,y,xi,yj,link⟩ := h
  have choose (x : S) (i : I) (h : (((graph F).see.get x).get i)=true) :
      ∃ a,CanSee F x a i := by
    have v : CanSee F x i i ∨ CanSee F x (prevOwner i) i := by simpa [graph,get_fn] using h
    exact v.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨a,aa⟩ := choose x i xi
  obtain ⟨b,bb⟩ := choose y j yj
  apply Z.bound hc hu (g:=.rod w x y a b)
  refine ⟨aa,bb,?_,cut.2⟩
  cases w <;> simpa [graph,get_fn] using link

private theorem initial_bound (Z : Realization D hb F) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) (i j : I) :
    turn D hb j-turn D hb i≤(initial (graph F) i j:ℝ) := by
  have lo := (D.turns (finCongr hb.symm i).castSucc).property.1
  have hi := (D.turns (finCongr hb.symm j).castSucc).property.2
  have default : turn D hb j-turn D hb i≤2 := by dsimp only [turn]; linarith only [lo,hi]
  unfold initial
  simp only [Rat.cast_min]
  refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
  · split_ifs with h
    · exact Z.bound hc hu (g:=.forward) h
    · exact default
  · split_ifs with h
    · exact Z.bound hc hu (g:=.backward) h
    · exact default
  · split_ifs with h
    · exact rod Z hc hu false h
    · exact default
  · split_ifs with h
    · exact rod Z hc hu true h
    · exact default

theorem necessary (Z : Realization D hb F) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : check F=true := by
  let Valid := fun M : Mtx => ∀ i j : I,turn D hb j-turn D hb i≤((M.get i).get j:ℝ)
  have next (M : Mtx) (k : I) (h : Valid M) : Valid (relax M k) := by
    intro i j
    simp only [relax,get_fn]
    rw [Rat.cast_min,Rat.cast_add]
    exact le_min (h i j) (by linarith only [h i k,h k j])
  have fold (keys : List I) (M : Mtx) (h : Valid M) : Valid (keys.foldl relax M) := by
    induction keys generalizing M with
    | nil => exact h
    | cons k ks ih => exact ih _ (next _ _ h)
  have result : Valid (matrix F) := fold _ _ (by intro i j; simpa only [get_fn] using initial_bound Z hc hu i j)
  unfold check
  apply decide_eq_true
  intro i
  have h := result i i
  simp only [sub_self] at h
  exact_mod_cast h

/-- The entire six-face representative is rejected directly by the
17-pivot rational matrix, without a supplied loop or any word search. -/
theorem selected : check DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Selected.rows=false := by native_decide

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Floyd
