module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleDispatch

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.Classification.SixteenProfile
open DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile (at_most_one_shell ten_three three_graph)
open DiskCovering.N30.Lower.Classification (StrictModel)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile B16.StarFaceGeometry
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

/-- The remaining strata carry their original sites and faces in the same
strict diagram. In the earless triangle exactly one of the degree bounds is seven. -/
inductive LastMother : Prop
  | path (x y z : Fin M.diagram.m) (xz : x≠z) (deep : deepSites M.diagram.center={x,y,z})
      (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
      (missing : ¬VoronoiAdjacent M.diagram.center x z) (free : shellTriangles M.diagram=∅)
      (six : ∀ v∈deepSites M.diagram.center,(neighbors M.diagram.center v).card=6)
  | triangle667 (t : M.diagram.Face) (deep : t.val=deepSites M.diagram.center) (free : shellTriangles M.diagram=∅)
      (w : Fin M.diagram.m) (marked : w∈t.val) (seven : (neighbors M.diagram.center w).card=7)
      (other : ∀ v∈t.val, v≠w → (neighbors M.diagram.center v).card=6)
  | triangle666 (t : M.diagram.Face) (deep : t.val=deepSites M.diagram.center) (one : (shellTriangles M.diagram).card=1)
      (six : ∀ v∈t.val,(neighbors M.diagram.center v).card=6)

theorem last_mother (hn : M.diagram.m=29) (hb : M.diagram.B=16) : LastMother M := by
  let D:=M.diagram
  let k:=fun v : Fin D.m=>(neighbors D.center v).card
  obtain ⟨x,y,z,G⟩:=three_graph M hn hb
  obtain ⟨xy,xz,yz⟩:=G.distinct
  obtain ⟨P,_,whole,hk,_,_,_⟩:=ten_three M hn hb
  have p {a b c : Fin D.m} (Z : deepSites D.center={a,b,c}) (ac : a≠c)
      (ab : VoronoiAdjacent D.center a b) (bc : VoronoiAdjacent D.center b c) (no : ¬VoronoiAdjacent D.center a c) :
      LastMother M:=by
    obtain ⟨empty,s₁,s₂,s₃⟩:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelDispatch.path_six M P hn hb whole hk Z ac ab bc no
    apply LastMother.path (M:=M) a b c ac Z ab bc no empty
    intro v hv
    rw [Z] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  by_cases tri : edgeCount D x y z=3
  · obtain ⟨t,td⟩:=G.triangle tri
    have all : t.val={x,y,z}:=td.trans G.deep
    have hitX : x∈t.val:=by rw [all]; simp
    have hitY : y∈t.val:=by rw [all]; simp
    have hitZ : z∈t.val:=by rw [all]; simp
    have deg (v : Fin D.m) (h : v∈t.val) : 6≤k v ∧ k v≤7 :=
      ⟨TriangleDispatch.six_le M hn hb t td (td ▸ h),DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.EightFive.seven_max M hn hb (td ▸ h)⟩
    have ex:=deg x hitX; have ey:=deg y hitY; have ez:=deg z hitZ
    have c:=G.census
    rw [ite_eq_left tri,tri] at c
    change (shellTriangles D).card+k x+k y+k z+1=14+2*3 at c
    rcases Nat.eq_zero_or_pos (shellTriangles D).card with zero|pos
    · have mark : ∃ u∈t.val,k u=7 ∧ ∀ v∈t.val,v≠u → k v=6:=by
        have choose (u : Fin D.m) (hu : u∈t.val) (val : k u=7)
            (others : ∀ v, v=x ∨ v=y ∨ v=z → v≠u → k v=6) :
            ∃ w∈t.val,k w=7 ∧ ∀ v∈t.val,v≠w → k v=6:=by
          refine ⟨u,hu,val,fun v hv=>others v ?_⟩
          simpa only [all,Finset.mem_insert,Finset.mem_singleton] using hv
        by_cases a : k x=7
        · apply choose x hitX a
          rintro v (rfl|rfl|rfl) ne <;> first | exact (ne rfl).elim | omega
        by_cases b : k y=7
        · apply choose y hitY b
          rintro v (rfl|rfl|rfl) ne <;> first | exact (ne rfl).elim | omega
        · apply choose z hitZ (by omega)
          rintro v (rfl|rfl|rfl) ne <;> first | exact (ne rfl).elim | omega
      obtain ⟨u,hu,seven,other⟩:=mark
      exact LastMother.triangle667 (M:=M) t td (Finset.card_eq_zero.mp zero) u hu seven other
    · have cap:=at_most_one_shell M hn hb
      have one : (shellTriangles D).card=1:=by omega
      apply LastMother.triangle666 (M:=M) t td one
      intro v hv
      rw [all] at hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      change k v=6
      rcases hv with rfl|rfl|rfl <;> omega
  · have edges:=G.links
    have le3 : edgeCount M.diagram x y z≤3:=by unfold edgeCount; split_ifs <;> omega
    dsimp only [D] at tri
    have edge2 : edgeCount M.diagram x y z=2:=by omega
    by_cases a : VoronoiAdjacent M.diagram.center x y
    · by_cases b : VoronoiAdjacent M.diagram.center x z
      · by_cases c : VoronoiAdjacent M.diagram.center y z
        · exact False.elim (by unfold edgeCount at edge2; rw [ite_eq_left a,ite_eq_left b,ite_eq_left c] at edge2; omega)
        · exact p (show deepSites D.center={y,x,z} by rw [G.deep]; ext u; simp [or_left_comm]) yz a.symm b c
      · by_cases c : VoronoiAdjacent M.diagram.center y z
        · exact p G.deep xz a c b
        · exact False.elim (by unfold edgeCount at edge2; rw [ite_eq_left a,ite_eq_right b,ite_eq_right c] at edge2; omega)
    · by_cases b : VoronoiAdjacent M.diagram.center x z <;> by_cases c : VoronoiAdjacent M.diagram.center y z
      · exact p (show deepSites D.center={x,z,y} by rw [G.deep]; ext u; simp [or_comm]) xy b c.symm a
      · exact False.elim (by unfold edgeCount at edge2; rw [ite_eq_right a,ite_eq_left b,ite_eq_right c] at edge2; omega)
      · exact False.elim (by unfold edgeCount at edge2; rw [ite_eq_right a,ite_eq_right b,ite_eq_left c] at edge2; omega)
      · exact False.elim (by unfold edgeCount at edge2; rw [ite_eq_right a,ite_eq_right b,ite_eq_right c] at edge2; omega)

end
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.Classification.SixteenProfile
