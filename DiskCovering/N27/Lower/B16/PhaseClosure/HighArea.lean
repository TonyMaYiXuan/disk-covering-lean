module

public import DiskCovering.N27.Lower.B16.PhaseClosure.Bundle01
meta import DiskCovering.N27.Lower.B16.PhaseClosure.Bundle01
public import DiskCovering.N27.Lower.B16.K8.Area.Anchor
meta import DiskCovering.N27.Lower.B16.K8.Area.Anchor

@[expose] public section

namespace DiskCovering.N27.Lower.B16.PhaseClosure.B16HighArea
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification K8.Area.Classification.B16AreaEight DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Elimination.Residual.B16EightRelabel

structure Frame where
  ownerBase : Fin 16
  shellBase : Nat
  reverse : Bool
  deriving DecidableEq, Repr

def Frame.owners (c : Frame) : Elimination.Residual.B16EightRelabel.Data := ⟨c.reverse,c.ownerBase,false,0⟩
def Frame.vertex (c : Frame) (k j : Nat) :=
  (if c.reverse then c.shellBase+k-(j%k) else c.shellBase+j)%k
def Frame.hub (c : Frame) (k j : Nat) :=
  c.vertex k (if c.reverse then j+1 else j)

inductive Port where
  | anchor (i : Fin 16)
  | owner (i : Fin 16)
  | shell (j : Nat)
  | hub (j : Nat)
  deriving DecidableEq, Repr

def port (s : Shape) (c : Frame) (k : Nat) (v : Fin 80) : Port :=
  if h : v.val<16 then .anchor (anchor c.owners ⟨v.val,h⟩)
  else if v.val<32 then .owner (owner c.owners (own (v.val-16)))
  else if v.val<32+s.centers then .shell (c.vertex k (v.val-32))
  else .hub (c.hub k (v.val-(32+s.centers)))

def attached (word : List Nat) : Port → Port → Bool
  | .anchor a,.owner i => decide (i=a ∨ i=nextOwner a)
  | .hub j,.owner i => if h : j < word.length then
      decide (Residual.PhaseClosure.CanonicalOII.label i.val ∈ Residual.PhaseClosure.CanonicalOII.face 16 word ⟨j,h⟩) else false
  | .hub j,.shell l => if h : j < word.length then
      decide (Residual.PhaseClosure.CanonicalOII.label (16+l) ∈ Residual.PhaseClosure.CanonicalOII.face 16 word ⟨j,h⟩) else false
  | _,_ => false

def mounted (s : Shape) (c : Frame) (w : List Nat) : Bool :=
  s.rods.all (fun e => attached w (port s c w.length e.1) (port s c w.length e.2))

theorem owner_agrees : ∀ rev : Bool, ∀ base i : Fin 16,
    Residual.PhaseClosure.OwnerFrames.owner base rev i = owner (⟨rev,base,false,0⟩ : Elimination.Residual.B16EightRelabel.Data) i := by
  native_decide

private theorem cast_owner {n : Nat} [NeZero n] (hn : n=16) (base : Fin n) (rev : Bool) (i : Fin 16) :
    Residual.PhaseClosure.OwnerFrames.owner base rev (Fin.cast hn.symm i) =
      Fin.cast hn.symm (owner (⟨rev,Fin.cast hn base,false,0⟩ :
        Elimination.Residual.B16EightRelabel.Data) i) := by
  subst n
  exact owner_agrees rev base i

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
variable (hb : C.owners.card=16)

local instance : NeZero C.ownerCycle.count := ⟨Nat.ne_of_gt C.ownerCycle.count_pos⟩

def absolute : Elimination.Residual.B16EightRelabel.Data :=
  ⟨P.A.reverse,Fin.cast (C.ownerCycle_count.trans hb) P.A.base,false,0⟩

private theorem actual_owner_id (i : Fin 16) :
    P.physical (Residual.PhaseClosure.CanonicalOII.label i.val) = actualOwner C hb (owner (absolute P hb) i) := by
  let hn := C.ownerCycle_count.trans hb
  let j := Fin.cast hn.symm i
  calc
    P.physical (Residual.PhaseClosure.CanonicalOII.label i.val) =
        C.ownerCycle.owner (Residual.PhaseClosure.OwnerFrames.owner P.A.base P.A.reverse j) :=
      Residual.PhaseClosure.ActualCanonicalTarget.physical_owner C P.D P.hsize P.A.f P.A.base P.A.reverse j
    _ = _ := congrArg C.ownerCycle.owner (cast_owner hn P.A.base P.A.reverse i)

def face (j : Fin P.word.length) :=
  P.D.outsideFace (Classification.SupportWordEncoding.shellEdge P.A.f.shift P.A.f.reverse
    (Fin.cast (Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j))

def point : Port → Point
  | .anchor i => actualAnchor C hb (anchor (absolute P hb) i)
  | .owner i => C.centers (P.physical (Residual.PhaseClosure.CanonicalOII.label i.val))
  | .shell j => C.centers (P.physical (Residual.PhaseClosure.CanonicalOII.label (16+j)))
  | .hub j => if h : j<P.word.length then C.faceWitness (face P ⟨j,h⟩) else (0,0)

include hb in
private theorem face_arm (j : Fin P.word.length) (v : Fin 27)
    (h : v ∈ Residual.PhaseClosure.CanonicalOII.face 16 P.word j) :
    sqDist (C.faceWitness (face P j)) (C.centers (P.physical v)) ≤ C.coveringRadius^2 := by
  apply C.faceWitness_rods
  dsimp only [face]
  rw [← P.original_oii_face (n := 15) (C.ownerCycle_count.trans hb) j]
  exact Finset.mem_image.mpr ⟨v,h,rfl⟩

private theorem rod {a b : Port} (h : attached P.word a b=true) :
    sqDist (point P hb a) (point P hb b) ≤ C.coveringRadius^2 := by
  cases a <;> cases b <;> simp only [attached,Bool.false_eq_true,decide_eq_true_eq] at h
  · rename_i i j
    rcases h with he|he
    · rw [he]
      simp only [point,actual_owner_id P hb]
      rcases owner_edge (absolute P hb) i with hd|hd
      · rw [hd.1]
        exact (actual_arms C hb _).1
      · rw [hd.1]
        exact (actual_arms C hb _).2
    · rw [he]
      simp only [point,actual_owner_id P hb]
      rcases owner_edge (absolute P hb) i with hd|hd
      · rw [hd.2]
        exact (actual_arms C hb _).2
      · rw [hd.2]
        exact (actual_arms C hb _).1
  · rename_i j i
    split at h
    next hj =>
      exact (by simpa only [point,dite_eq_left hj] using
        face_arm P hb ⟨j,hj⟩ (Residual.PhaseClosure.CanonicalOII.label i.val) (of_decide_eq_true h))
    next => contradiction
  · rename_i j i
    split at h
    next hj =>
      exact (by simpa only [point,dite_eq_left hj] using
        face_arm P hb ⟨j,hj⟩ (Residual.PhaseClosure.CanonicalOII.label (16+i)) (of_decide_eq_true h))
    next => contradiction

include hb in
theorem excludes (s : Shape) (ex : Refuted s) (c : Frame) (m : mounted s c P.word=true) : False := by
  let a := absolute P hb
  let q := fun i => K8.Area.Classification.B16AreaEight.mirror a.ownerReverse (actualAnchor C hb (anchor a i))
  let z := fun i => K8.Area.Classification.B16AreaEight.mirror c.reverse (K8.Area.Classification.B16AreaEight.mirror a.ownerReverse (point P hb (port s c P.word.length i)))
  have zq (i : Fin 16) : z (site i.val)  = K8.Area.Classification.B16AreaEight.mirror c.owners.ownerReverse (q (anchor c.owners i)) := by
    have hi : i.val%80=i.val := Nat.mod_eq_of_lt (by have := i.isLt; omega)
    simp [z,site,port,hi,i.isLt,point,q,a,Frame.owners]
  apply ex z C.coveringRadius C.radius_nonneg C.below_upper.le
  · intro i
    rw [zq, mirror_unit]
    dsimp only [q]
    rw [mirror_unit]
    exact C.ownerCycle.switch_unit _
  · intro e he
    dsimp only [z]
    rw [mirror_distance,mirror_distance]
    exact rod P hb (List.all_eq_true.mp m _ he)
  · have hz : (fun i : Fin 16 => z (site i.val)) =
        (fun i => K8.Area.Classification.B16AreaEight.mirror c.owners.ownerReverse (q (anchor c.owners i))) := funext zq
    rw [hz,frame_area]
    dsimp only [q]
    rw [frame_area]
    exact (actual_lower C hb).le

end
end DiskCovering.N27.Lower.B16.PhaseClosure.B16HighArea
