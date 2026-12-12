module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Receipts
public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Pins

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile
open DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile (OrientedRim)
open DiskCovering.N30.Lower.Classification (StrictModel)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.Classification.OwnerRealizations
open scoped Classical
noncomputable section

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
/-- The common node placement for the path and triangle networks. The
sixteen SOO and ten SSO joints are determined by the original oriented
rim. The caller gives the fourteen central faces in certificate order. -/
structure Placement (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) where
  rim : OrientedRim M P
  collar : Collar M P rim
  deep : Fin 3→Fin M.diagram.m
  extra : Fin 14→M.diagram.Face

namespace Placement
variable (G : Placement M P)

def ix (p : ℕ) := path M.diagram G.collar.start (p%16)
def shell (i : ℕ) := P.vertex (G.rim.edge (ten i))

def witness (f : ℕ) : M.diagram.Face :=
  if f<16 then DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face M.diagram (ix G f) else
  if f<26 then P.outsideFace (G.rim.edge (ten (f-16))) else
  G.extra ⟨(f-26)%14,by omega⟩

def read (j : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Node) : DiskCovering.N30.Lower.Classification.OwnerRealizations.Node M.diagram :=
  let v:=j.val
  if v<16 then .pin (ix G v) else if v<32 then .site (M.diagram.boundary.owner (ix G (v-16))) else
  if v<42 then .site (shell G (v-32)) else if v<45 then .site (G.deep ⟨(v-42)%3,by omega⟩) else
  .joint (witness G (v-45))

theorem pin (i : ℕ) (h : i<16) : read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node i)=.pin (ix G i):=by
  simp [read,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node,Nat.mod_eq_of_lt (by omega : i<85),h]

theorem owner (i : ℕ) : read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (16+(i%16)))=.site (M.diagram.boundary.owner (ix G i)):=by
  have a:=Nat.mod_lt i (by decide : 0<16)
  simp [read,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node,Nat.mod_eq_of_lt (by omega : 16+i%16<85),show ¬16+i%16<16 by omega,
    show 16+i%16<32 by omega,ix]

theorem rim_node (i : ℕ) : read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (32+(i%10)))=.site (shell G i):=by
  have a:=Nat.mod_lt i (by decide : 0<10)
  simp [read,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node,Nat.mod_eq_of_lt (by omega : 32+i%10<85),show ¬32+i%10<16 by omega,
    show ¬32+i%10<32 by omega,show 32+i%10<42 by omega,shell,ten]

theorem deep_node (j : Fin 3) : read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (42+j.val))=.site (G.deep j):=by
  have h:=j.isLt
  simp [read,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node,Nat.mod_eq_of_lt (by omega : 42+j.val<85),show ¬42+j.val<16 by omega,
    show ¬42+j.val<32 by omega,show ¬42+j.val<42 by omega,show 42+j.val<45 by omega,Nat.mod_eq_of_lt h]

theorem face_node (f : ℕ) (h : f<40) : read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (45+f))=.joint (witness G f):=by
  simp [read,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node,Nat.mod_eq_of_lt (by omega : 45+f<85),show ¬45+f<16 by omega,
    show ¬45+f<32 by omega,show ¬45+f<42 by omega,show ¬45+f<45 by omega]

theorem owner_small (i : ℕ) (h : i<16) : read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (16+i))=.site (M.diagram.boundary.owner (ix G i)):=by
  simpa only [Nat.mod_eq_of_lt h] using owner G i

theorem rim_small (i : Fin 10) : read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (32+i.val))=.site (P.vertex (G.rim.edge i)):=by
  simpa only [Nat.mod_eq_of_lt i.isLt,shell,ten,Fin.eta] using rim_node G i.val

theorem period (hb : M.diagram.B=16) (j : ℕ) : ix G j=path M.diagram G.collar.start j:=by
  apply Fin.ext
  simp only [ix,path,finRotate_iterate_val,hb,Nat.add_mod_mod]

theorem step_ix (hb : M.diagram.B=16) (i : ℕ) : ix G (i+1)=M.diagram.boundary.next (ix G i):=by
  rw [period G hb,period G hb];exact path_step _ _ _

theorem fin_turn (j : ℕ) : ten (j+1)=finRotate 10 (ten j):=by
  apply Fin.ext
  rw [finRotate_val];exact (Nat.mod_add_mod _ _ _).symm

theorem outer_member (s : Fin 3) (hb : M.diagram.B=16) (f : Fin 16) (b : Fin 3) :
    Incident M.diagram (.joint (witness G f.val)) (read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.face s G.collar.word f.val b.val)) := by
  let D:=M.diagram
  let v:=ix G f.val
  have labels:=boundary_labels D v
  have mem:=G.collar.soo f
  rw [←period G hb] at mem
  have wf : witness G f.val=DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face D v:=by simp [witness,f.isLt,v,D]
  rw [wf]
  fin_cases b
  · change Incident D (.joint (DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face D v)) (read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (if f.val<16 then 16+f.val else _)))
    rw [ite_eq_left f.isLt,owner_small G _ f.isLt]
    exact Incident.face _ _ labels.1
  · change Incident D (.joint (DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face D v)) (read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (if f.val<16 then 16+(f.val+1)%16 else _)))
    rw [ite_eq_left f.isLt,owner,step_ix G hb]
    exact Incident.face _ _ labels.2.1
  · change Incident D (.joint (DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face D v)) (read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (if f.val<16 then 32+(DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.receiver G.collar.word f.val).val else _)))
    rw [ite_eq_left f.isLt,rim_small]
    exact Incident.face _ _ mem

theorem collar_member (s : Fin 3) (hb : M.diagram.B=16) (i : Fin 10) (b : Fin 3) :
    Incident M.diagram (.joint (witness G (16+i.val))) (read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.face s G.collar.word (16+i.val) b.val)) := by
  let f:=P.outsideFace (G.rim.edge i)
  have h:=i.isLt
  have wf : witness G (16+i.val)=f:=by
    simp [witness,show ¬16+i.val<16 by omega,show 16+i.val<26 by omega,ten,Nat.mod_eq_of_lt h,f]
  have eq:=P.outside_vertices (G.rim.edge i)
  rw [←G.rim.step] at eq
  have lab:=G.collar.sso i
  rw [←period G hb] at lab
  rw [wf]
  fin_cases b
  · simp only [DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.face,ite_eq_right (by omega : ¬16+i.val<16),ite_eq_left (by omega : 16+i.val<26),
      Nat.add_sub_cancel_left,ite_true]
    rw [rim_small]; apply Incident.face; rw [eq]; simp
  · simp only [DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.face,ite_eq_right (by omega : ¬16+i.val<16),ite_eq_left (by omega : 16+i.val<26),
      Nat.add_sub_cancel_left,ite_eq_right (by decide : (1:ℕ)≠0),ite_true]
    rw [rim_node]; apply Incident.face
    dsimp only [shell]
    rw [eq,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    exact Or.inr (Or.inl (congrArg (P.vertex ∘ G.rim.edge) (Fin.ext (by rw [finRotate_val]; dsimp only [ten]))))
  · simp only [DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.face,ite_eq_right (by omega : ¬16+i.val<16),ite_eq_left (by omega : 16+i.val<26),
      Nat.add_sub_cancel_left,ite_eq_right (by decide : (2:ℕ)≠0),ite_eq_right (by decide : (2:ℕ)≠1)]
    rw [owner]; apply Incident.face; rw [eq,lab]; simp

theorem interior (v : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Node) (lo : 32≤v.val) (hi : v.val<45) :
    read G v=.site (if v.val<42 then P.vertex (G.rim.edge (ten (v.val-32)))
      else G.deep ⟨(v.val-42)%3,by omega⟩) := by
  simp only [read,ite_eq_right (by omega : ¬v.val<16),ite_eq_right (by omega : ¬v.val<32),ite_eq_left hi,shell]
  split <;> rfl

theorem inner_joint (h : Fin 14) : read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (45+(26+h.val)))=.joint (G.extra h):=by
  have n:=h.isLt
  rw [face_node G _ (by omega)]
  simp [witness,show ¬26+h.val<16 by omega,show ¬26+h.val<26 by omega,Nat.mod_eq_of_lt n]

theorem anchor (hb : M.diagram.B=16) (k : Fin 32) :
    Incident M.diagram (read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (k.val/2))) (read G (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (16+(k.val/2+k.val%2)%16))) := by
  have lt:=k.isLt
  rw [pin G _ (by omega),owner]
  rcases (show k.val%2=0 ∨ k.val%2=1 by omega) with even|odd
  · rw [even,Nat.add_zero];exact Incident.before _
  · rw [odd,step_ix G hb];exact Incident.after _

end Placement
end
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile
