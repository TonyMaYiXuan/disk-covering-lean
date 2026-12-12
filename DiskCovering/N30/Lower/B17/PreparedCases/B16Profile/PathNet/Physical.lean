module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Placement
public import DiskCovering.N30.Lower.Classification.B16Profile.LabelDispatch

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile
open DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile (Core colour core junction leaf)
open DiskCovering.N30.Lower.Classification (StrictModel)
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile (mid ten_three)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.Classification.OwnerRealizations
open scoped Classical
noncomputable section

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable (K : Core M P) (C : Collar M P (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Core.order M P K))

def jun (j : Fin 4) : M.diagram.Face := (K.dds j).choose

def layout : Placement M P where
  rim:=DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Core.order M P K
  collar:=C
  deep:=K.deep
  extra h:=if h.val<10 then P.insideFace (K.edge (ten h.val)) else jun K ⟨(h.val-10)%4,by omega⟩

private theorem inner_apex : ∀ (s : Fin 3) (j : Fin 10),
    DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.apex s j.val=42+(colour s j).val := by decide +kernel

theorem fan_member (i : Fin 10) (b : Fin 3) :
    Incident M.diagram (.joint (Placement.witness (layout K C) (26+i.val))) (Placement.read (layout K C) (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.face K.split C.word (26+i.val) b.val)) := by
  let f:=P.insideFace (K.edge i)
  have h:=i.isLt
  have wf : Placement.witness (layout K C) (26+i.val)=f:=by
    simp [Placement.witness,layout,show ¬26+i.val<16 by omega,show ¬26+i.val<26 by omega,
      Nat.mod_eq_of_lt (by omega : i.val<14),h,ten,Nat.mod_eq_of_lt h,f]
  have lab:=K.dss i
  rw [wf]
  fin_cases b
  · simp only [DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.face,ite_eq_right (by omega : ¬26+i.val<16),ite_eq_right (by omega : ¬26+i.val<26),
      ite_eq_left (by omega : 26+i.val<36),Nat.add_sub_cancel_left,ite_true]
    rw [Placement.rim_small]; apply Incident.face; rw [lab]; simp [layout,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Core.order]
  · simp only [DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.face,ite_eq_right (by omega : ¬26+i.val<16),ite_eq_right (by omega : ¬26+i.val<26),
      ite_eq_left (by omega : 26+i.val<36),Nat.add_sub_cancel_left,ite_eq_right (by decide : (1:ℕ)≠0),ite_true]
    rw [Placement.rim_node]; apply Incident.face
    dsimp only [Placement.shell,layout,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Core.order]
    rw [lab,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    exact Or.inr (Or.inl (congrArg (P.vertex ∘ K.edge) (Fin.ext (by rw [finRotate_val]; dsimp only [ten]))))
  · simp only [DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.face,ite_eq_right (by omega : ¬26+i.val<16),ite_eq_right (by omega : ¬26+i.val<26),
      ite_eq_left (by omega : 26+i.val<36),Nat.add_sub_cancel_left,ite_eq_right (by decide : (2:ℕ)≠0),ite_eq_right (by decide : (2:ℕ)≠1)]
    rw [inner_apex,Placement.deep_node]; apply Incident.face; rw [lab]; simp [layout]

theorem port_member (j : Fin 4) (b : Fin 3) :
    Incident M.diagram (.joint (Placement.witness (layout K C) (36+j.val))) (Placement.read (layout K C) (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.face K.split C.word (36+j.val) b.val)) := by
  have h:=j.isLt
  have wf : Placement.witness (layout K C) (36+j.val)=jun K j:=by
    have eq : 36+j.val-26=10+j.val:=by omega
    simp [Placement.witness,layout,show ¬36+j.val<16 by omega,show ¬36+j.val<26 by omega,eq,
      Nat.mod_eq_of_lt (by omega : 10+j.val<14),show ¬10+j.val<10 by omega,Nat.mod_eq_of_lt h]
  have lab : (jun K j).val={K.deep (leaf j),K.deep 1,P.vertex (K.edge (junction K.split j))}:=(K.dds j).choose_spec
  have de (a : Fin 3) : Incident M.diagram (.joint (jun K j)) (Placement.read (layout K C) (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (42+a.val))) ↔
      K.deep a∈(jun K j).val:=by
    rw [Placement.deep_node]
    exact ⟨fun h=>by cases h with | face _ _ mem=>exact mem,Incident.face _ _⟩
  have atL:= (de (leaf j)).mpr (by rw [lab];simp)
  have mid:= (de 1).mpr (by rw [lab];simp)
  have endp : Incident M.diagram (.joint (jun K j)) (Placement.read (layout K C) (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (32+(junction K.split j).val))):=by
    rw [Placement.rim_small];apply Incident.face;rw [lab];dsimp only [layout,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Core.order];simp
  rw [wf]
  have sh : (4+K.split.val)%10=4+K.split.val:=Nat.mod_eq_of_lt (by have h:=K.split.isLt;omega)
  fin_cases j <;> fin_cases b <;> first
    | exact atL | exact mid | exact endp
    | simpa [DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.face,junction,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node,sh] using endp

/-- Every network rod is an actual switch-to-site or face-to-site incidence. -/
def physical (hb : M.diagram.B=16) : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.System K.split C.word := by
  apply DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.of_incident M.diagram hb (M.diagram.rho_lt.trans radius_lt_upperRadius) C.start (Placement.read (layout K C))
  · intro i;rw [Placement.pin (layout K C) _ i.isLt,Placement.period (layout K C) hb]; rfl
  · intro e he
    change e∈List.ofFn (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.edge K.split C.word) at he
    obtain ⟨k,rfl⟩:=List.mem_ofFn.mp he
    by_cases low : k.val<32
    · simpa only [DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.edge,ite_eq_left low] using Placement.anchor (layout K C) hb ⟨k.val,low⟩
    · let f:=(k.val-32)/3
      let b : Fin 3:=⟨(k.val-32)%3,by omega⟩
      have endbound:=k.isLt
      have h : f<40:=by dsimp only [f];omega
      change Incident M.diagram (Placement.read (layout K C) (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.edge K.split C.word k).1) (Placement.read (layout K C) (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.edge K.split C.word k).2)
      rw [DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.edge,ite_eq_right low]
      change Incident M.diagram (Placement.read (layout K C) (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (45+f))) (Placement.read (layout K C) (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.face K.split C.word f b.val))
      rw [Placement.face_node (layout K C) _ h]
      by_cases outer : f<16
      · exact Placement.outer_member (layout K C) K.split hb ⟨f,outer⟩ b
      by_cases band : f<26
      · let i : Fin 10:=⟨f-16,by omega⟩
        have eq : 16+i.val=f:=by change 16+(f-16)=f;omega
        exact eq ▸ Placement.collar_member (layout K C) K.split hb i b
      by_cases fan : f<36
      · let i : Fin 10:=⟨f-26,by omega⟩
        have eq : 26+i.val=f:=by change 26+(f-26)=f;omega
        exact eq ▸ fan_member K C i b
      · let j : Fin 4:=⟨f-36,by omega⟩
        have eq : 36+j.val=f:=by change 36+(f-36)=f;omega
        exact eq ▸ port_member K C j b

/-- The path branch of any actual 29/16 competitor supplies a concrete
85-node system and its true receiver total, without assuming a shell word
or prescribed incidences. -/
theorem network (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    {x y z : Fin M.diagram.m} (Z : deepSites M.diagram.center={x,y,z}) (xz : x≠z)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (no : ¬VoronoiAdjacent M.diagram.center x z) :
    ∃ s : Fin 3,∃ t : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Word,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t 10=16 ∧ Nonempty (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.System s t) := by
  obtain ⟨P,_,whole,hk,_,_,_⟩:=ten_three M hn hb
  obtain ⟨zero,sx,sy,sz⟩:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelDispatch.path_six M P hn hb whole hk Z xz xy yz no
  have all : Six M:=by
    intro v h
    rw [Z,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  obtain ⟨K⟩:=core M P hn hb whole hk zero Z xz xy yz no all
  obtain ⟨C⟩:=collar M P (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Core.order M P K) whole hn hb
  exact ⟨K.split,C.word,C.total,⟨physical K C hb⟩⟩

end
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile
