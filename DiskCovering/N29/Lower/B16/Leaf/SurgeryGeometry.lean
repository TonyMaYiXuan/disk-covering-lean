module

public import DiskCovering.N29.Lower.B16.FourLeafSmall
public import DiskCovering.N29.Lower.Classification.OriginalDirectedFace
meta import DiskCovering.N29.Lower.B16.FourLeafSmall
meta import DiskCovering.N29.Lower.Classification.OriginalDirectedFace

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners tripleEdges)
open Geometry.Basic (length vsub)
open Geometry.Rod (orient orient_cyclic)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open DiskCovering.N29.Lower.Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows (Directed neighbor_dir)
open B17.Bridge.Classification.SeventeenBridgeCorner (Metric around)
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1}
variable {x y : Fin n}

def lastSlot (i : Slot) (v : Fin 6) := i+((v.val-1:ℕ):Slot)

private theorem slots : ∀ (i:Slot) (v:Fin 6),2≤v.val → lastSlot i v+1=finish i v ∧
    i∈innerPairs (window i v.val) ∧ lastSlot i v∈innerPairs (window i v.val) := by native_decide

def heads (E : SmallFan D Q hb P x y) := ownerAt D hb E.start
def tail (E : SmallFan D Q hb P x y) := ownerAt D hb (finish E.start E.width)

theorem parent_faces (E : SmallFan D Q hb P x y) :
    ({x,y,heads E}:Finset (Fin n))∈D.labels.1 ∧ ({x,y,tail E}:Finset (Fin n))∈D.labels.1 := by
  let o:=ownerAt D hb
  have use (j : Fin n) (hit : j∈({E.original.a,E.original.b}:Finset (Fin n))) : ({x,y,j}:Finset (Fin n))∈D.labels.1 := by
    rcases Finset.mem_insert.mp hit with eq|last
    · have face := E.original.bridgeA
      rw [E.parent] at face
      rwa [eq]
    · have face := E.original.bridgeB
      rw [E.parent] at face
      rwa [Finset.mem_singleton.mp last]
  constructor <;> apply use <;> rw [E.ends] <;> simp [heads,tail]

theorem parent_metric (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (E : SmallFan D Q hb P x y)
    (outside : x∉positiveOwners d) (yp : y∉positiveOwners d) (xy : x≠y) :
    Metric (scaled d y) (scaled d (heads E)) (scaled d x) (scaled d (tail E)) := by
  let o:=ownerAt D hb
  let i:=E.start
  let k:=lastSlot i E.width
  have hit:=slots i E.width (by rcases E.small with h|h <;> omega)
  have fin : o (k+1)=tail E := congrArg o hit.1
  obtain ⟨ori,pos⟩:=D.incidences.recurs.original_orientation M
  have own (s:Slot) : o s∈positiveOwners d := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem o (Finset.mem_univ s)
  have sep (s:Slot) : o s≠x ∧ o s≠y := ⟨fun e=>outside (e ▸ own s),fun e=>yp (e ▸ own s)⟩
  have real' (s:Slot) (m : s∈innerPairs (window i E.width.val)) : ({o s,o (s+1),x}:Finset (Fin n))∈D.labels.1 := by
    have f:=E.original.actual s
    have w:=(E.apex s).mpr m
    have eq : rimTriple D hb E.original.w s=({o s,o (s+1),x}:Finset (Fin n)) := by unfold rimTriple;rw [w];ext u;simp [o,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.nextOwner,or_comm,or_left_comm]
    exact eq ▸ f
  have f1:=real' i hit.2.1
  have f2:=real' k hit.2.2
  have front (s:Slot) (f : ({o s,o (s+1),x}:Finset (Fin n))∈D.labels.1) :
      (o (s+1),x)∈tripleEdges (ori.val ⟨_,f⟩) ∧ (x,o s)∈tripleEdges (ori.val ⟨_,f⟩) := by
    have rim : (o s,o (s+1))∈D.labels.2 := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s)
    have cu:=around (d:=d) ori (sep _).1 (sep _).1 f (rim_directed ori ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ((by decide : ∀ s:Slot,s≠s+1) s)) rim f)
    exact ⟨cu.1,cu.2.1⟩
  have rightRow : ({x,o (k+1),y}:Finset (Fin n))∈D.labels.1 := by rw [fin];simpa [Finset.insert_comm,Finset.pair_comm] using (parent_faces E).2
  have leftRow : ({o i,x,y}:Finset (Fin n))∈D.labels.1 := by
    have order : ({o i,x,y}:Finset (Fin n))={x,y,heads E} := by
      change ({heads E,x,y}:Finset (Fin n))={x,y,heads E}
      ext u
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [order]
    exact (parent_faces E).1
  have diff (s:Slot) (f:Finset (Fin n)) (mem : y∈f) : ({o s,o (s+1),x}:Finset (Fin n))≠f := by
    intro eq;rw [←eq] at mem
    simp [Ne.symm (sep s).2,Ne.symm (sep (s+1)).2,Ne.symm xy] at mem
  have lf:=neighbor_dir ori (rev:=false) (i:=x) (j:=o i) (show Directed ori {o i,o (i+1),x} false x (o i) from ⟨f1,(front i f1).2⟩)
    leftRow (diff i _ (by simp)) (sep _).1.symm (by simp) (by simp)
  have rf:=neighbor_dir ori (rev:=false) (i:=o (k+1)) (j:=x) (show Directed ori {o k,o (k+1),x} false (o (k+1)) x from ⟨f2,(front k f2).1⟩)
    rightRow (diff k _ (by simp)) (sep _).1 (by simp) (by simp)
  obtain ⟨_,dl⟩:=lf;obtain ⟨_,dr⟩:=rf
  have l : 0<orient (d (o i)) (d x) (d y) := (around (d:=d) ori (sep i).2 xy leftRow dl).2.2.symm ▸ pos _
  have rr : 0<orient (d x) (d (o (k+1))) (d y) := (around (d:=d) ori xy (sep (k+1)).2 rightRow dr).2.2.symm ▸ pos _
  have sign {a b c : Fin n} (h : 0<orient (d a) (d b) (d c)) : 0<orient (scaled d c) (scaled d a) (scaled d b) := by
    change 0<orient (DiskCovering.N29.Lower.Classification.OriginalArea.p d c) (DiskCovering.N29.Lower.Classification.OriginalArea.p d a) (DiskCovering.N29.Lower.Classification.OriginalArea.p d b)
    simp only [DiskCovering.N29.Lower.Classification.OriginalArea.p,DiskCovering.N29.Lower.Classification.OriginalArea.scaled_orient]
    rw [orient_cyclic (d c) (d a) (d b)]
    exact mul_pos (by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]) h
  have leg (s : Slot) (f : ({x,y,o s}:Finset (Fin n))∈D.labels.1) :
      length (vsub (scaled d (o s)) (scaled d y))≤2 :=
    edge_legs D M.covering cap (adjacent_of_face f (sep s).2 (by simp) (by simp))
  have lft : 0<orient (scaled d y) (scaled d (heads E)) (scaled d x) := sign l
  have rgt:=sign rr
  rw [fin] at rgt
  exact B17.Bridge.Classification.SeventeenBridgeCorner.of_turns lft rgt (leg E.start (parent_faces E).1) (leg (finish E.start E.width) (parent_faces E).2)

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
