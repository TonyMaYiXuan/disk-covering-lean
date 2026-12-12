module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.Classification.AnnularReading
public import DiskCovering.N28.Lower.Minimality.FanArea16

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OwnerEarPairs
open DiskCovering.N28.Lower.Classification.ActualCentral Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Minimality.TwoSideCapacity DiskCovering.N28.Lower.Classification.AnnularReading
open scoped Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {C : BoundaryCycle d}

def Near (C : BoundaryCycle d) (a b : Fin C.count) :=
  b=C.next a ∨ a=C.next b ∨ b=C.next (C.next a) ∨ a=C.next (C.next b)
abbrev Consecutive (C : BoundaryCycle d) (f : OwnerFace d) (a : Fin C.count) :=
  Corner f.val (C.owner a) (C.owner (C.next a)) (C.owner (C.next (C.next a)))

private def close (k : Nat) (a b : Fin k) := b=finRotate k a ∨ a=finRotate k b ∨
  b=finRotate k (finRotate k a) ∨ a=finRotate k (finRotate k b)
private instance {k : Nat} (a b : Fin k) : Decidable (close k a b) := by unfold close;infer_instance
private def triangles (k : Nat) [NeZero k] := ∀ j l : Fin k,0≠j → 0≠l → j≠l →
  close k 0 j → close k 0 l → close k j l → ∃ t : Fin k,
    ({0,j,l}:Finset (Fin k))={t,finRotate k t,finRotate k (finRotate k t)}
private instance (k : Nat) [NeZero k] : Decidable (triangles k) := by unfold triangles;infer_instance
private theorem table16 : triangles 16:=by decide
private theorem table17 : triangles 17:=by decide
private theorem table18 : triangles 18:=by decide

theorem consecutive {r : ℝ} (hn : NormalizedCover d r) (hr : r<1/2) (sizes : C.count=16 ∨ C.count=17 ∨ C.count=18)
    (f : OwnerFace d) (around_face : ∀ i j,i≠j → C.owner i∈f.val.val → C.owner j∈f.val.val → Near C i j) :
    ∃ a : Fin C.count, Consecutive C f a := by
  let _ : NeZero C.count:=⟨Nat.ne_of_gt C.count_pos⟩
  have tests : triangles C.count:=by rcases sizes with h|h|h <;> simp only [h] <;> first | exact table16 | exact table17 | exact table18
  obtain ⟨x,y,z,xy,xz,yz,members⟩:=Finset.card_eq_three.mp f.val.card
  obtain ⟨a,ax⟩:=(C.owner_range _).mp (f.property (show x∈f.val.val by rw [members];simp))
  obtain ⟨b,by'⟩:=(C.owner_range _).mp (f.property (show y∈f.val.val by rw [members];simp))
  obtain ⟨c,cz⟩:=(C.owner_range _).mp (f.property (show z∈f.val.val by rw [members];simp))
  let E:=around (N:=C.count) rfl a false
  let j:=E.map.symm b;let l:=E.map.symm c
  let v (i : Fin C.count):=C.owner (E.map i)
  have map0:E.map 0=a:=around_zero rfl a false
  have vx:v 0=x:=(congrArg C.owner map0).trans ax
  have vy:v j=y:=(congrArg C.owner (E.map.apply_symm_apply b)).trans by'
  have vz:v l=z:=(congrArg C.owner (E.map.apply_symm_apply c)).trans cz
  have ij : (0:Fin C.count)≠j:=fun e=>xy (vx.symm.trans ((congrArg v e).trans vy))
  have il : (0:Fin C.count)≠l:=fun e=>xz (vx.symm.trans ((congrArg v e).trans vz))
  have jl : j≠l:=fun e=>yz (vy.symm.trans ((congrArg v e).trans vz))
  have go (i : Fin C.count) : E.map (finRotate _ i)=C.next (E.map i):=by
    simpa only [boundary_next_eq_finRotate C, Bool.false_eq_true, ite_false] using E.step i
  have short (s t : Fin C.count) (ne:s≠t) (u:v s∈f.val.val) (w:v t∈f.val.val) : close C.count s t:=by
    simpa only [Near,close,←go,E.map.injective.eq_iff] using around_face _ _ (E.map.injective.ne ne) u w
  have mx:v 0∈f.val.val:=by simp [members,vx]
  have my:v j∈f.val.val:=by simp [members,vy]
  have mz:v l∈f.val.val:=by simp [members,vz]
  obtain ⟨t,eq⟩:=tests j l ij il jl (short _ _ ij mx my) (short _ _ il mx mz) (short _ _ jl my mz)
  have face : f.val.val={C.owner (E.map t),C.owner (C.next (E.map t)),C.owner (C.next (C.next (E.map t)))}:=by
    have image:=congrArg (Finset.image v) eq
    simp only [Finset.image_insert,Finset.image_singleton,vx,vy,vz] at image
    simpa only [members,v,go] using image
  let t':=E.map t
  let u:=C.owner t';let w:=C.owner (C.next t');let h:=C.owner (C.next (C.next t'))
  have dir:=boundary_face_directed C hn hr t' f.val (by rw [face];simp [t']) (by rw [face];simp [t'])
  obtain ⟨s,F⟩:=corner_of_edge hn f.val dir
  have fmem : s∈f.val.val:=by rw [F.vertices];simp
  have mem : s∈({u,w,h}:Finset (Fin n)):=face ▸ fmem
  rcases Finset.mem_insert.mp mem with e|m
  · exact (F.ib e.symm).elim
  rcases Finset.mem_insert.mp m with e|m
  · exact (F.ab e.symm).elim
  · have eq : s = h := Finset.mem_singleton.mp m
    rw [eq] at F
    exact ⟨t',F⟩

/-- Two different consecutive original ears do not share an original directed
owner edge. They may meet at their two-step endpoints. -/
theorem pair {r : ℝ} (hn : NormalizedCover d r) (count : 2≤Fintype.card (OwnerFace d))
    (cuts : ∀ f : OwnerFace d,∃a,Consecutive C f a) :
    ∃ (a : Fin C.count) (t : Nat) (f g : OwnerFace d),
      f≠g ∧ 2≤t ∧ t+2≤C.count ∧ Consecutive C f a ∧ Consecutive C g (C.next^[t] a) := by
  let _ : NeZero C.count:=⟨Nat.ne_of_gt C.count_pos⟩
  obtain ⟨f,_,g,_,fg⟩:=Finset.one_lt_card.mp (show 1<(Finset.univ : Finset (OwnerFace d)).card by simpa only [Finset.card_univ] using (show 1 < Fintype.card (OwnerFace d) by omega))
  obtain ⟨a,K⟩:=cuts f;obtain ⟨b,L⟩:=cuts g
  have differ : f.val≠g.val:=Subtype.val_injective.ne fg
  have no (x y : Fin n) (u:(x,y)∈sides f.val) (v:(x,y)∈sides g.val) : False :=
    differ (directed_edge_unique hn _ _ _ u v)
  have ab : a≠b:=by
    rintro rfl
    exact no (C.owner a) (C.owner (C.next a)) (by rw [K.edges];simp) (by rw [L.edges];simp)
  have nab:C.next a≠b:=by
    rintro rfl
    exact no (C.owner (C.next a)) (C.owner (C.next (C.next a))) (by rw [K.edges];simp) (by rw [L.edges];simp)
  have nba:C.next b≠a:=by
    rintro rfl
    exact no (C.owner (C.next b)) (C.owner (C.next (C.next b))) (by rw [K.edges];simp) (by rw [L.edges];simp)
  let R:=around (N:=C.count) rfl a false
  let t:=R.map.symm b
  have start:R.map 0=a:=around_zero rfl a false
  have visit (k : Nat) : C.next^[k] a=R.map (Fin.ofNat C.count k):=by
    have h:=adds R 0 k
    have nx:C.next=⇑(finRotate C.count):=funext (boundary_next_eq_finRotate C)
    simpa only [nx,move,Bool.false_eq_true,ite_false,Fin.ofNat_zero,start,Nat.zero_add] using h
  have hits:C.next^[t.val] a=b:=by
    rw [visit,show Fin.ofNat C.count t.val=t from Fin.ext (Nat.mod_eq_of_lt t.isLt),R.map.apply_symm_apply]
  have end':C.next^[C.count] a=a:=by rw [visit,show Fin.ofNat C.count C.count=0 from Fin.ext (Nat.mod_self _),start]
  have size : 2≤t.val:=by
    by_contra! h
    rcases (show t.val=0 ∨ t.val=1 by omega) with e|e
    · rw [e,Function.iterate_zero_apply] at hits;exact ab hits
    · rw [e,Function.iterate_one] at hits;exact nab hits
  have last : t.val+2≤C.count:=by
    by_contra! h
    have e:t.val+1=C.count:=by have g:=t.isLt;omega
    have hsucc : C.next^[t.val+1] a = a :=
      (congrArg (fun k : Nat => C.next^[k] a) e).trans end'
    rw [Function.iterate_succ_apply',hits] at hsucc
    exact nba hsucc
  exact ⟨a,t.val,f,g,fg,size,last,K,hits.symm ▸ L⟩

end
end DiskCovering.N28.Lower.Classification.OwnerEarPairs
