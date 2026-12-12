module

public import DiskCovering.N25.Lower.B15.NonWheel.HubIndex

@[expose] public section

/-! Reindex an actual core without changing its word, origin, ear or any
physical adjacencies. Numerical evidence is checked on one canonical core.
The relative frame is changed through a proved graph automorphism. -/
namespace DiskCovering.N25.Lower.B15.NonWheel.ActiveCores
open DiskCovering.N25.Lower.Classification K9.Exterior.NineExterior K9.Core.NineCore DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def asMap (p : Frame) : CyclicMap 9 := ⟨p.1,p.2⟩
def base (k : Fin 97) : Core := ⟨k,(0,false)⟩

theorem inverse_right (p : Frame) (v : Vertex) :
    K9.Core.NineCore.Frame.vertex p (K9.Core.NineCore.Frame.vertex (K9.Core.NineCore.Frame.inv p) v)=v := by
  have hh : K9.Core.NineCore.Frame.inv (K9.Core.NineCore.Frame.inv p)=p := by
    rcases p with ⟨j,r⟩
    cases r <;> apply Prod.ext
    all_goals simp [K9.Core.NineCore.Frame.inv]
    apply Fin.ext
    simp
    omega
  apply Fin.ext
  have eqn := K9.Core.NineCore.Frame.turn_inverse (K9.Core.NineCore.Frame.inv p) v.val
  rw [hh] at eqn
  exact eqn

theorem id_vertex (i : Vertex) : K9.Core.NineCore.Frame.vertex (0,false) i=i := by
  apply Fin.ext
  have := i.isLt
  simp [K9.Core.NineCore.Frame.vertex,K9.Core.NineCore.Frame.turn]

theorem combine_center (m q : CyclicMap 9) (i : Vertex) :
    K9.Exterior.NineExterior.Relabel.centerIndex (joinMap m q) i=
      K9.Exterior.NineExterior.Relabel.centerIndex m (K9.Core.NineCore.Frame.vertex (liftFrame q) i) := by
  rw [center_index]
  by_cases hi : i.val<9
  · let j : Shell := ⟨i.val,hi⟩
    have lifted : K9.Exterior.NineExterior.Relabel.centerIndex q i=shellVertex (K9.Exterior.NineExterior.Relabel.rim q j) := by
      simp only [K9.Exterior.NineExterior.Relabel.centerIndex,dite_eq_left hi,j]
    rw [lifted]
    have enough : (shellVertex (K9.Exterior.NineExterior.Relabel.rim q j)).val<9 := (K9.Exterior.NineExterior.Relabel.rim q j).isLt
    conv_rhs => rw [K9.Exterior.NineExterior.Relabel.centerIndex,dite_eq_left enough]
    simp only [K9.Exterior.NineExterior.Relabel.centerIndex,dite_eq_left hi,join_rim,shellVertex,Fin.val_mk,j]
  · simp only [K9.Exterior.NineExterior.Relabel.centerIndex,dite_eq_right hi]

theorem SameEdges.faces {a b : Core} (same : ∀i j,a.edge i j ↔ b.edge i j) : a.faces=b.faces := by
  simp only [DiskCovering.N25.Lower.B15.NonWheel.Core.faces]
  apply congrArg (Finset.image K9.Core.NineCore.faceVertices)
  apply Finset.filter_congr
  intro f _
  simp only [same]

def FrameSym (k : Fin 97) (a : Frame) : Prop :=
  (graph k).1.image (K9.Core.NineCore.Frame.edge a)=(graph k).1 ∧ (graph k).2.image (K9.Core.NineCore.Frame.turn a)=(graph k).2

instance (k : Fin 97) (a : Frame) : Decidable (FrameSym k a) := by
  dsimp only [FrameSym]
  infer_instance

theorem same_of_sym (k : Fin 97) (a f : Frame) (ok : FrameSym k a)
    (hm : (graph k).1⊆chordPool) (hn : (graph k).2⊆Finset.range 9) :
    ∀i j,(⟨k,composed a f⟩:Core).edge i j ↔ (⟨k,f⟩:Core).edge i j := by
  intro i j
  have h := K9.Core.NineCore.Frame.adj_iff a hm hn (K9.Core.NineCore.Frame.vertex f i) (K9.Core.NineCore.Frame.vertex f j)
  rw [ok.1,ok.2] at h
  simpa only [DiskCovering.N25.Lower.B15.NonWheel.Core.edge,composed_vertex] using h

noncomputable section
variable {ρ : ℝ} {C : Prepared25 ρ} {D : Data C.center C.centralBlock}
    {P : K9.Core.NineCore.Actual.Parameters C} {hB : C.boundary.count=15}

theorem source_base (s : Source C D P hB) :
    Matches (K9.Exterior.NineExterior.FanBook.actualBook C D P hB (joinMap s.map (asMap (K9.Core.NineCore.Frame.inv s.core.frame))) s.reversed)
      (base s.core.number) := by
  let q := asMap (K9.Core.NineCore.Frame.inv s.core.frame)
  let m := joinMap s.map q
  have align (i : Vertex) :
      (K9.Exterior.NineExterior.FanBook.actualBook C D P hB m s.reversed).site (inner i)=
        (K9.Exterior.NineExterior.FanBook.actualBook C D P hB s.map s.reversed).site (inner (K9.Core.NineCore.Frame.vertex (K9.Core.NineCore.Frame.inv s.core.frame) i)) := by
    have l := (DiskCovering.N25.Lower.B15.NonWheel.SourceFaces.labels C D P hB m s.reversed).binding i
    have r := (DiskCovering.N25.Lower.B15.NonWheel.SourceFaces.labels C D P hB s.map s.reversed).binding (K9.Core.NineCore.Frame.vertex (K9.Core.NineCore.Frame.inv s.core.frame) i)
    change _=K9.Core.NineCore.Actual.label C D P (K9.Exterior.NineExterior.Relabel.centerIndex m i) at l
    change _=K9.Core.NineCore.Actual.label C D P (K9.Exterior.NineExterior.Relabel.centerIndex s.map (K9.Core.NineCore.Frame.vertex (K9.Core.NineCore.Frame.inv s.core.frame) i)) at r
    rw [l,r]
    exact congrArg (K9.Core.NineCore.Actual.label C D P) (combine_center s.map q i)
  intro i j
  have h := s.matches (K9.Core.NineCore.Frame.vertex (K9.Core.NineCore.Frame.inv s.core.frame) i) (K9.Core.NineCore.Frame.vertex (K9.Core.NineCore.Frame.inv s.core.frame) j)
  rw [←align,←align] at h
  simpa only [DiskCovering.N25.Lower.B15.NonWheel.Core.edge,base,id_vertex,inverse_right,m,q] using h

theorem canonical_short (s : Source C D P hB) : K9.Exterior.NineExterior.Pocket.long (base s.core.number).faces=false :=
  DiskCovering.N25.Lower.B15.NonWheel.SourceFaces.short C D P hB _ s.reversed (source_base s)

theorem canonical_nonwheel (s : Source C D P hB)
    (spokes : ∀i : Shell,(base s.core.number).edge 9 (shellVertex i)) : False := by
  apply s.nonWheel
  intro i
  have h := spokes (K9.Exterior.NineExterior.Relabel.rim (asMap s.core.frame) i)
  have j : K9.Core.NineCore.Frame.vertex s.core.frame (shellVertex i)=shellVertex (K9.Exterior.NineExterior.Relabel.rim (asMap s.core.frame) i) := by
    change K9.Core.NineCore.Frame.vertex (liftFrame (asMap s.core.frame)) (shellVertex i)=_
    rw [center_index]
    simp [K9.Exterior.NineExterior.Relabel.centerIndex,shellVertex,i.isLt]
  have z : K9.Core.NineCore.Frame.vertex s.core.frame 9=9 := by apply Fin.ext; simp [K9.Core.NineCore.Frame.vertex,K9.Core.NineCore.Frame.turn]
  simpa only [DiskCovering.N25.Lower.B15.NonWheel.Core.edge,base,id_vertex,j,z] using h

def sourceWith (s : Source C D P hB) (t : Core) (same : ∀i j,t.edge i j ↔ s.core.edge i j) :
    Source C D P hB where
  map := s.map
  reversed := s.reversed
  core := t
  key := s.key
  word_eq := s.word_eq
  book := s.book
  «matches» := fun i j=>(same i j).trans (s.matches i j)
  feasible := ⟨s.feasible.word,fun f hf=>s.feasible.shared f ((SameEdges.faces same) ▸ hf)⟩
  compatible := by simpa only [DiskCovering.N25.Lower.B15.NonWheel.Core.compatible,same] using s.compatible
  short := by rw [SameEdges.faces same]; exact s.short
  nonWheel := fun full=>s.nonWheel (fun i=>(same _ _).mp (full i))

inductive Rule where
  | pocket (start : Shell) (span : Nat)
  | wheel
  | active (actions : Array Frame) (items : Array (Fin 462 × Nat))
  deriving Inhabited

def slot (f : Frame) := 2*f.1.val+if f.2 then 1 else 0

def check (table : Fin 462 → Core) (k : Fin 97) : Rule → Bool
  | .pocket s n => decide (n∈([4,5,6,7]:List Nat)) && K9.Exterior.NineExterior.Pocket.folds (base k).faces s 0 n 6
  | .wheel => (List.finRange 9).all fun i=>decide ((base k).edge 9 (shellVertex i))
  | .active acts entries =>
      decide ((graph k).1⊆chordPool ∧ (graph k).2⊆Finset.range 9) &&
      acts.all (fun a=>decide (FrameSym k a)) &&
      (List.finRange 9).all fun j=>[false,true].all fun r=>
        let z := entries.getD (slot (j,r)) (0,0)
        decide (z.2<acts.size ∧ (table z.1).number=k ∧
          (table z.1).frame=composed (acts.getD z.2 (0,false)) (j,r))

theorem descend (table : Fin 462 → Core) (s : Source C D P hB) (r : Rule)
    (ok : check table s.core.number r=true) :
    ∃(j : Fin 462) (s' : Source C D P hB),s'.core=table j ∧ s'.key=s.key ∧ s'.book.mark=s.book.mark := by
  classical
  cases r with
  | pocket u n =>
    obtain ⟨inside,fold⟩ := Bool.and_eq_true_iff.mp ok
    have found : K9.Exterior.NineExterior.Pocket.long (base s.core.number).faces=true :=
      List.any_eq_true.mpr ⟨u,List.mem_finRange _,List.any_eq_true.mpr ⟨n,of_decide_eq_true inside,fold⟩⟩
    rw [canonical_short s] at found
    contradiction
  | wheel =>
    exact (canonical_nonwheel s (fun i=>of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_finRange i)))).elim
  | active acts entries =>
    obtain ⟨pair,labels⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨valid,aut⟩ := Bool.and_eq_true_iff.mp pair
    let f := s.core.frame
    let z := entries.getD (slot f) (0,0)
    have mem : f.2∈[false,true] := by cases h : f.2 <;> simp
    have q : z.2<acts.size ∧ (table z.1).number=s.core.number ∧
        (table z.1).frame=composed (acts.getD z.2 (0,false)) f :=
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp labels f.1 (List.mem_finRange _)) f.2 mem)
    have hh := of_decide_eq_true (Array.all_eq_true.mp aut z.2 q.1)
    have act : acts.getD z.2 (0,false)=acts[z.2]'(q.1) := by simp [Array.getD,q.1]
    have w := of_decide_eq_true valid
    have e : ∀i j,(table z.1).edge i j ↔ s.core.edge i j := by
      intro i j
      have h := same_of_sym s.core.number (acts[z.2]'(q.1)) f hh w.1 w.2 i j
      simpa only [DiskCovering.N25.Lower.B15.NonWheel.Core.edge,q.2.1,q.2.2,act,f] using h
    exact ⟨z.1,sourceWith s (table z.1) e,rfl,rfl,rfl⟩

end
end DiskCovering.N25.Lower.B15.NonWheel.ActiveCores
