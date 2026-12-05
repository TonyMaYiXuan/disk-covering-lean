module

public import DiskCovering.N27.Lower.B14.Area14.RingCut

@[expose] public section

namespace DiskCovering.N27.Classification.Area14

open DiskCovering.N27.Area.B14

def ownerAt (w : List Nat) (i d : Nat) := 14 + ((w.take i).sum+d)%14
def shellAt (w : List Nat) (i : Nat) := 28+i%w.length

def «matches» (a b x y : Nat) := (a=x ∧ b=y) ∨ (a=y ∧ b=x)
instance (a b x y : Nat) : Decidable («matches» a b x y) := by unfold «matches»; infer_instance

def sectorEdge (c : Cut) (w : List Nat) (i : Nat) : Nat :=
  c.shellEdge w.length (if c.reverse then i+1 else i)

def sectorOffset (c : Cut) (v : List Nat) (i d : Nat) : Nat :=
  if c.reverse then v.getD i 0-(d+1) else d

/-- Check the two mapped shell endpoints and the two owner endpoints of
each step directly. Target face lists are never constructed or searched. -/
def Cut.Slots (c : Cut) (w : List Nat) : Prop :=
  let f := c.frame w
  let v := c.apply w
  v.length = w.length ∧
  (∀ i ∈ List.range 14, f.label i < 14 ∧
    ∀ e ∈ anchors i, f.edge e ∈ anchors (f.label i)) ∧
  ((cycleEdges 14 0).map f.oriented).Perm (cycleEdges 14 0) ∧
  ((cycleEdges v.length 28).map f.oriented).Perm (cycleEdges w.length 28) ∧
  ∀ i ∈ List.range v.length,
    let j := c.shellEdge w.length i
    let a := sectorEdge c w i
    j < w.length ∧ a < w.length ∧
    «matches» (f.label (shellAt v i)) (f.label (shellAt v (i+1))) (shellAt w j) (shellAt w (j+1)) ∧
    f.label (ownerAt v i 0) = ownerAt w j 0 ∧
    (∀ d ∈ List.range (v.getD i 0),
      let t := sectorOffset c v i d
      t < w.getD a 0 ∧ f.label (shellAt v (i+1)) = shellAt w (a+1) ∧
      «matches» (f.label (ownerAt v i d)) (f.label (ownerAt v i (d+1)))
        (ownerAt w a t) (ownerAt w a (t+1)))

instance (c : Cut) (w : List Nat) : Decidable (c.Slots w) := by
  unfold Cut.Slots
  infer_instance

private theorem perm_front {a b x y : Nat} (h : «matches» a b x y) (z : Nat) :
    ([a,b,z] : List Nat).Perm [x,y,z] := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .refl _
  · exact .swap _ _ _

private theorem perm_back {a b x y : Nat} (h : «matches» a b x y) (z : Nat) :
    ([z,a,b] : List Nat).Perm [z,x,y] := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .refl _
  · exact .cons _ (.swap _ _ [])

private theorem fan_eq (w : List Nat) (i : Nat) :
    fan w i = [shellAt w i,shellAt w (i+1),ownerAt w i 0] ::
      (List.range (w.getD i 0)).map fun d =>
        [shellAt w (i+1),ownerAt w i d,ownerAt w i (d+1)] := by
  simp [fan,shellAt,ownerAt,Nat.add_assoc]

theorem slots_bind (c : Cut) (w : List Nat) (h : c.Slots w) : c.Binds w := by
  obtain ⟨hlen,hunit,ha,hs,physical⟩ := h
  refine ⟨hlen,hunit,ha,hs,?_⟩
  intro i hi a hf
  obtain ⟨hj,hb,hpair,howner,steps⟩ := physical i hi
  rw [fan_eq] at hf
  obtain rfl|hstep := List.mem_cons.mp hf
  · let j := c.shellEdge w.length i
    refine ⟨j, by simp [j], hj, [shellAt w j, shellAt w (j+1), ownerAt w j 0], ?_, ?_⟩
    · rw [fan_eq]; simp
    · simpa only [List.map_cons,List.map_nil,howner] using perm_front hpair (ownerAt w j 0)
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hstep
    obtain ⟨ht,hsite,hpair⟩ := steps d hd
    let b := sectorEdge c w i
    let t := sectorOffset c (c.apply w) i d
    refine ⟨b, ?_, hb, [shellAt w (b+1), ownerAt w b t, ownerAt w b (t+1)], ?_, ?_⟩
    · cases hr : c.reverse <;> simp [b,sectorEdge,hr]
    · rw [fan_eq]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩)
    · simpa only [List.map_cons,List.map_nil,hsite] using perm_back hpair (shellAt w (b+1))

end DiskCovering.N27.Classification.Area14
