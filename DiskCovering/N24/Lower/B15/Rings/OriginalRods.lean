module

public import DiskCovering.N24.Lower.B15.Rings.Terminal

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.N24.Lower.Candidate Candidate.CenterBalance DiskCovering.N24.Lower.B15.SharpMap

def pointId (v : Fin 80) := label24 v.val
def first (f : ℕ) := label24 (f/576)
def middle (f : ℕ) := label24 (f/24%24)
def last (f : ℕ) := label24 (f%24)
def isCorner (f : ℕ) (v : Fin 80) :=
  decide (v.val<24 ∧ (pointId v=first f ∨ pointId v=middle f ∨ pointId v=last f))

def compatible (r : DiskCovering.N24.Lower.B15.Packet.Row) (w : Fin 80) (f : ℕ) :=
  decide (faceCode (first f) (middle f) (last f)=f) &&
  r.base.rods.all (fun g=>g.witness != w || g.prices.all (fun x=>isCorner f x.1))

def chooseFace (r : DiskCovering.N24.Lower.B15.Packet.Row) (fs : List ℕ) (w : Fin 80) :=
  fs.find? (compatible r w)

def rodOK (r : DiskCovering.N24.Lower.B15.Packet.Row) (fs : List ℕ) (g : Group 80) : Bool :=
  if g.witness.val<39 then decide (24≤g.witness.val) &&
    g.prices.all (fun x=>decide (x.1.val=g.witness.val-24 ∨ x.1.val=(g.witness.val-24+1)%15))
  else (chooseFace r fs g.witness).isSome

def pinsOK (r : DiskCovering.N24.Lower.B15.Packet.Row) (fs : List ℕ) := r.base.rods.all (rodOK r fs)
def unitOK (r : DiskCovering.N24.Lower.B15.Packet.Row) := r.base.units.all (fun p=>decide (24≤p.1.val ∧ p.1.val<39))
def originOK (r : DiskCovering.N24.Lower.B15.Packet.Row) := r.base.inner.all (fun p=>decide (p.1.val=23))

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15} {fs : List ℕ}
variable (P : Placed D hb fs) (r : DiskCovering.N24.Lower.B15.Packet.Row)

def seam (i : Fin 15) := port D hb (if P.reversed then P.cut.val+15-(i.val+1) else P.cut.val+i.val)

def host (f : ℕ) : Option D.Face :=
  if h : ∃ t : D.Face, P.site (first f)∈t.val ∧ P.site (middle f)∈t.val ∧ P.site (last f)∈t.val
  then some (Classical.choose h) else none

def coords (w : Fin 80) : Point :=
  if w.val<24 then D.center (P.site (pointId w))
  else if w.val<39 then D.boundary.switch (seam P (label15 (w.val-24)))
  else (((chooseFace r fs w).bind (host P)).map D.witness).getD (0,0)

theorem seam_owners (i : Fin 15) :
    (P.site (i.castLE (by decide))=D.boundary.owner (seam P i) ∧
     P.site ((i+1).castLE (by decide))=D.boundary.owner (D.boundary.next (seam P i))) ∨
    (P.site ((i+1).castLE (by decide))=D.boundary.owner (seam P i) ∧
     P.site (i.castLE (by decide))=D.boundary.owner (D.boundary.next (seam P i))) := by
  have h := i.isLt
  have step : (i+1).val=(i.val+1)%15 := by simp [Fin.val_add]
  cases e : P.reversed with
  | false =>
    left
    constructor
    · simp [P.owner,seam,e]
    · rw [P.owner]
      simp only [seam,e,Bool.false_eq_true,ite_false,next_port]
      apply congrArg D.boundary.owner; apply Fin.ext
      change (P.cut.val+(i+1).val)%15=(P.cut.val+i.val+1)%15
      rw [step];omega
  | true =>
    right
    constructor <;> rw [P.owner] <;> simp only [seam,e,ite_true,next_port] <;>
      apply congrArg D.boundary.owner <;> apply Fin.ext <;> dsimp only [DiskCovering.N24.Lower.B15.SharpMap.port] <;>
      (try rw [step]) <;> omega

theorem pins (ok : pinsOK r fs=true) : ∀ g∈r.base.rods,DiskCovering.N24.Lower.B16.PinsOnCover D (coords P r) g := by
  intro g gm
  have h := List.all_eq_true.mp ok g gm
  by_cases boundary : g.witness.val<39
  · simp only [rodOK,ite_eq_left boundary] at h
    obtain ⟨low,ends⟩:=Bool.and_eq_true_iff.mp h
    have lo : 24≤g.witness.val := of_decide_eq_true low
    let i := label15 (g.witness.val-24)
    have iv : i.val=g.witness.val-24 := Nat.mod_eq_of_lt (by omega)
    left
    refine ⟨seam P i,by simp [coords,boundary,show ¬g.witness.val<24 by omega,i],?_⟩
    intro j p jp
    have hit := of_decide_eq_true (List.all_eq_true.mp ends (j,p) jp)
    have edge:=seam_owners P i
    have coordinate (u : Fin 15) (eq : j.val=u.val) :
        coords P r j = D.center (P.site (u.castLE (by decide))) := by
      have lt : j.val<24 := by have :=u.isLt;omega
      have num : pointId j=u.castLE (by decide) := Fin.ext (by
        change j.val%24=u.val
        rw [Nat.mod_eq_of_lt lt,eq])
      simp [coords,lt,num]
    rcases hit with a|a
    · have z := coordinate i (a.trans iv.symm)
      rcases edge with e|e <;> rw [z] <;> simp [e]
    · have z := coordinate (i+1) (by simpa [Fin.val_add,iv] using a)
      rcases edge with e|e <;> rw [z] <;> simp [e]
  · simp only [rodOK,ite_eq_right boundary] at h
    obtain ⟨f,ef⟩ := Option.isSome_iff_exists.mp h
    have member := List.mem_of_find?_eq_some ef
    have good := List.find?_some ef
    obtain ⟨encoded,groups⟩:=Bool.and_eq_true_iff.mp good
    have original : ∃ t : D.Face,P.site (first f)∈t.val ∧
        P.site (middle f)∈t.val ∧ P.site (last f)∈t.val :=
      P.faces _ _ _ (by rw [of_decide_eq_true encoded];exact member)
    let t:=Classical.choose original
    have actual:=Classical.choose_spec original
    have used:=List.all_eq_true.mp groups g gm
    simp at used
    right
    refine ⟨t,by simp [coords,show ¬g.witness.val<24 by omega,boundary,ef,host,original,t],?_⟩
    intro j p jp
    obtain ⟨lt,key⟩:=of_decide_eq_true (used j p jp)
    refine ⟨P.site (pointId j),?_,by simp [coords,lt]⟩
    rcases key with eq|eq|eq <;> rw [eq] <;> tauto

theorem units (ok : unitOK r=true) :
    ∀ e∈r.base.units,∃ i,coords P r e.1=D.boundary.switch i := by
  intro e mem
  obtain ⟨lo,hi⟩:=of_decide_eq_true (List.all_eq_true.mp ok e mem)
  exact ⟨seam P (label15 (e.1.val-24)),by simp [coords,show ¬e.1.val<24 by omega,hi]⟩

theorem origin (ok : originOK r=true) (deep : sqNorm (D.center (P.site 23))≤D.rho^2) :
    ∀ e∈r.base.inner,∃ v,coords P r e.1=D.center v ∧ sqNorm (D.center v)≤D.rho^2 := by
  intro e mem
  have eq : e.1.val=23 := of_decide_eq_true (List.all_eq_true.mp ok e mem)
  refine ⟨P.site 23,?_,deep⟩
  simp [coords,pointId,label24,eq]

end
end DiskCovering.N24.Lower.B15.Rings
