module

public import DiskCovering.N27.Lower.B16.Residual.B16EightRelabel
public import DiskCovering.N27.Lower.Residual.BoundaryGraphRealization
public import DiskCovering.N27.Lower.Residual.FramedSourceGraphMap
public import DiskCovering.N27.Lower.Residual.OrdinaryRodTable
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

namespace DiskCovering.N27.Residual.B16EightGraphTransport

open Classification B16EightRelabel BoundaryGraph

abbrev Label := Fin 24
abbrev G := SourceGraphMap.Graph 16 24
abbrev M := SourceGraphMap.Map 24

private theorem center_owner (r : B16EightRelabel.Data) (i : Fin 16) :
    center r (ownerLabel (k := 8) i)=ownerLabel (k := 8) (owner r i) := by
  simp only [center,ownerLabel,Fin.addCases_left]

private theorem center_shell (r : B16EightRelabel.Data) (i : Fin 8) :
    center r (shellLabel (b := 16) i)=shellLabel (b := 16) (shell r i) := by
  simp only [center,shellLabel,Fin.addCases_right]

private theorem corner_map (u : Support) (r : B16EightRelabel.Data) (j : Fin 8) (k : Fin 3) :
    ∃ l : Fin 3, center r (corner u j k)=corner (transport r u) (B16EightRelabel.edge r j) l := by
  fin_cases k
  · rcases shell_edge r j with ⟨_,h⟩ | ⟨_,h⟩
    · refine ⟨0,?_⟩
      change center r (shellLabel (b := 16) (finRotate 8 j))=shellLabel (b := 16) (finRotate 8 (B16EightRelabel.edge r j))
      simp only [center_shell,rotate_shell,h]
    · refine ⟨1,?_⟩
      change center r (shellLabel (b := 16) (finRotate 8 j))=shellLabel (b := 16) (B16EightRelabel.edge r j)
      rw [center_shell,rotate_shell,h]
  · rcases shell_edge r j with ⟨h,_⟩ | ⟨h,_⟩
    · refine ⟨1,?_⟩
      change center r (shellLabel (b := 16) j)=shellLabel (b := 16) (B16EightRelabel.edge r j)
      rw [center_shell,h]
    · refine ⟨0,?_⟩
      change center r (shellLabel (b := 16) j)=shellLabel (b := 16) (finRotate 8 (B16EightRelabel.edge r j))
      rw [center_shell,rotate_shell,h]
  · refine ⟨2,?_⟩
    change center r (ownerLabel (k := 8) (u j))=ownerLabel (k := 8) (transport r u (B16EightRelabel.edge r j))
    simp only [center_owner,transport,edge_left]

private theorem anchor_map (r : B16EightRelabel.Data) (j : Fin 16) {v : Label}
    (h : v=ownerLabel (k := 8) j ∨ v=ownerLabel (k := 8) (finRotate 16 j)) :
    center r v=ownerLabel (k := 8) ((frame r).anchor j) ∨
      center r v=ownerLabel (k := 8) (finRotate 16 ((frame r).anchor j)) := by
  rcases h with rfl|rfl <;> rcases owner_edge r j with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    · simp only [center_owner,rotate_owner,frame,ha,hb]
      simp

private def target (u : Support) (r : B16EightRelabel.Data) : G :=
  (BoundaryGraphRealization.graph (transport r u)).reframe (frame r)

private theorem related_map (u : Support) (r : B16EightRelabel.Data) (a b : Label)
    (h : (BoundaryGraphRealization.graph u).Related a b) :
    (target u r).Related (center r a) (center r b) := by
  rcases h with eq|adj
  · exact Or.inl (congrArg (center r) eq)
  by_cases same : center r a=center r b
  · exact Or.inl same
  right
  change BoundaryGraph.edge (transport r u) (center r a) (center r b) = true
  apply (BoundaryGraph.edge_iff _ _ _).mpr
  refine ⟨same,?_⟩
  rcases ((BoundaryGraph.edge_iff u a b).mp adj).2 with ⟨i,hi⟩|⟨j,k,l,ha,hb⟩
  · refine Or.inl ⟨anchor r i,?_⟩
    rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases owner_edge r i with ⟨left,right⟩|⟨left,right⟩ <;>
      · simp only [center_owner,rotate_owner,left,right]
        simp
  · obtain ⟨k',hk⟩ := corner_map u r j k
    obtain ⟨l',hl⟩ := corner_map u r j l
    exact Or.inr ⟨B16EightRelabel.edge r j,k',l',(congrArg (center r) ha).trans hk,
      (congrArg (center r) hb).trans hl⟩

def relabel (r : B16EightRelabel.Data) (m : M) : M where
  center := fun v => center r (m.center v)
  image := fun f j => center r (m.image f j)

theorem checked (r : B16EightRelabel.Data) (u : Support) (m : M) (d : Residual.Data)
    (h : m.check (BoundaryGraphRealization.graph u) d=true) :
    (relabel r m).check ((BoundaryGraphRealization.graph (transport r u)).reframe (frame r)) d=true := by
  have valid := (m.check_valid _ d h).2
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(Bool.and_eq_true_iff.mp h).1,decide_eq_true ?_⟩
  intro e he
  have src := valid e he
  rcases hr : d.geometry.rods.get e with ⟨hub,v⟩
  rw [hr] at src
  cases hub with
  | anchor a =>
    obtain ⟨j,hj,hv⟩ := src
    exact ⟨j,hj,anchor_map r j hv⟩
  | face f =>
    obtain ⟨⟨j,hj⟩,hh⟩ := src
    exact ⟨⟨j,congrArg (center r) hj⟩,fun k l => related_map u r _ _ (hh k l)⟩

/-- Materialize adjacency and physical rods once for the five canonical graphs. -/
def baseGate (m : M) (g : G) (d : Residual.Data) : Bool :=
  let table := OrdinaryRodTable.materialize d.geometry
  let adj := FiniteTable.materialize g.adjacency
  d.check && (List.finRange d.geometry.rods.length).all (fun e =>
    if d.Required e then
      match OrdinaryRodTable.arm table e with
      | (.anchor a,v) => if ha : a<16 then
          decide (m.center v=g.owner ⟨a,ha⟩ 0 ∨ m.center v=g.owner ⟨a,ha⟩ 1)
        else false
      | (.face f,v) => decide ((∃ j : Fin 3,m.center v=m.image f j) ∧
          ∀ i j,m.image f i=m.image f j ∨ adj.get (m.image f i) (m.image f j)=true)
    else true)

theorem base_checked (m : M) (g : G) (d : Residual.Data) (h : baseGate m g d=true) :
    m.check g d=true := by
  unfold baseGate at h
  obtain ⟨well,arms⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨well,decide_eq_true ?_⟩
  intro e he
  have ar := List.all_eq_true.mp arms e (List.mem_finRange e)
  simp only [ite_eq_left he,OrdinaryRodTable.arm_eq,FiniteTable.materialize_get] at ar
  rcases hr : d.geometry.rods.get e with ⟨hub,v⟩
  rw [hr] at ar
  cases hub with
  | anchor a =>
    by_cases ha : a<16
    · exact ⟨⟨a,ha⟩,rfl,of_decide_eq_true (by simpa only [dite_eq_left ha] using ar)⟩
    · simp [ha] at ar
  | face f => exact of_decide_eq_true ar

end DiskCovering.N27.Residual.B16EightGraphTransport
