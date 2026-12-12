module

public import DiskCovering.N27.Lower.B17.RingArea.Bundle01
public import DiskCovering.N27.Lower.Classification.Bundle01

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.N27.Root (upperRadius_lt_quarter upperRadius_lt_one upperRadius)
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length length_sq sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.Circle (mirror)

open Residual.PhaseClosure DiskCovering.N27.Lower.Classification.SupportWordEncoding DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
open scoped BigOperators

noncomputable section

variable {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
local instance : NeZero P.D.size := ⟨by have := P.D.size_ge_three; omega⟩
local instance : NeZero C.ownerCycle.count := ⟨ne_of_gt C.ownerCycle.count_pos⟩

def shellId (j : Nat) : Fin P.D.size :=
  ⟨j%P.D.size,Nat.mod_lt _ (by have := P.D.size_ge_three; omega)⟩

def hub (j : Nat) : C.Face :=
  P.D.outsideFace (shellEdge P.A.f.shift P.A.f.reverse (shellId P j))

def base (hc : C.ownerCycle.count=17) := Fin.cast hc P.A.base

def originalSectorLabel (w : List Nat) (j v : Nat) : Fin 27 :=
  Residual.PhaseClosure.CanonicalOII.label (if v=0 then 17+(j+1)%w.length else (oi ((w.take j).sum+(v-1))).val)

def sooLabels (j t : Nat) : List (Fin C.siteCount) :=
  (localIndices t).map (fun v => P.physical (originalSectorLabel P.word j v))

def fanPoints (j t : Nat) : List Point :=
  (sooLabels P j t).map (fun v => mirror P.A.reverse (C.centers v))

def Shared (qs : List Point) (r : ℝ) (x : Point) : Prop :=
  ∃ d : ℝ, d≤r^2 ∧ ∀ q∈qs, sqDist x q=d

def fanCenter (qs : List Point) (r : ℝ) : Point := by
  classical
  exact if h : ∃ x, Shared qs r x then h.choose else (0,0)

theorem fanCenter_spec (qs : List Point) (r : ℝ) (h : ∃ x, Shared qs r x) :
    Shared qs r (fanCenter qs r) := by
  classical
  simpa [fanCenter,h] using h.choose_spec

def centralIndices (code : Nat) : List Nat := [code/100,(code/10)%10,code%10]

def centralLabel (i : Nat) : Fin C.siteCount :=
  if i=9 then C.originLabel else P.physical (Residual.PhaseClosure.CanonicalOII.label (17+i))

def centralPoints (code : Nat) : List Point :=
  (centralIndices code).map (fun i => mirror P.A.reverse (C.centers (centralLabel P i)))

def point (hc : C.ownerCycle.count=17) : Port → Point
  | .anchor i => mirror P.A.reverse (C.ownerCycle.switch
      (Fin.cast hc.symm (Residual.PhaseClosure.OwnerFrames.anchor (base P hc) P.A.reverse i)))
  | .owner i => mirror P.A.reverse (C.centers (P.physical (Residual.PhaseClosure.CanonicalOII.label i.val)))
  | .shell j => mirror P.A.reverse (C.centers (P.physical (Residual.PhaseClosure.CanonicalOII.label (17+j))))
  | .witness j => mirror P.A.reverse (C.faceWitness (hub P j))
  | .fan j t => fanCenter (fanPoints P j t) C.coveringRadius
  | .deep => mirror P.A.reverse (C.centers C.originLabel)
  | .central code => fanCenter (centralPoints P code) C.coveringRadius

theorem owner_label (hc : C.ownerCycle.count=17) (i : Fin 17) :
    P.physical (Residual.PhaseClosure.CanonicalOII.label i.val) = C.ownerCycle.owner
        (Fin.cast hc.symm (Residual.PhaseClosure.OwnerFrames.owner (base P hc) P.A.reverse i)) := by
  have a := Residual.PhaseClosure.ActualCanonicalTarget.physical_owner C P.D P.hsize P.A.f P.A.base P.A.reverse (Fin.cast hc.symm i)
  have b := Residual.PhaseClosure.ActualCanonicalTarget.owner_cast hc P.A.base P.A.reverse i
  exact a.trans (congrArg C.ownerCycle.owner b)

theorem shell_label (hc : C.ownerCycle.count=17) (j : Fin P.D.size) :
    P.physical (Residual.PhaseClosure.CanonicalOII.label (17+j.val)) =
      P.D.vertex (shellVertex P.A.f.shift P.A.f.reverse j) := by
  have h := Residual.PhaseClosure.ActualCanonicalTarget.physical_shell C P.D P.hsize P.A.f P.A.base P.A.reverse j
  change P.physical (Residual.PhaseClosure.CanonicalOII.label (C.ownerCycle.count+j.val)) = _ at h
  exact (congrArg (fun n => P.physical (Residual.PhaseClosure.CanonicalOII.label (n+j.val))) hc.symm).trans h

private theorem original_face (hc : C.ownerCycle.count=17) (j : Fin P.word.length) :
    (hub P j.val).val =
      {P.physical (Residual.PhaseClosure.CanonicalOII.label (17+j.val)),
       P.physical (Residual.PhaseClosure.CanonicalOII.label (17+(j.val+1)%P.word.length)),
       P.physical (Residual.PhaseClosure.CanonicalOII.label ((oi (P.word.take j.val).sum).val))} := by
  have len : P.word.length = P.D.size := Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f
  have hj : shellId P j.val = Fin.cast len j := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by simpa only [len] using j.isLt)
  rw [hub,hj]
  calc
    _ = (Residual.PhaseClosure.CanonicalOII.face 17 P.word j).image P.physical := (P.original_oii_face hc j).symm
    _ = _ := by
      simp only [Residual.PhaseClosure.CanonicalOII.face,Residual.PhaseClosure.CanonicalOII.support,oi,Fin.val_mk,
        Finset.image_insert,Finset.image_singleton]

private theorem anchor_group (hc : C.ownerCycle.count=17) (i : Fin 17) :
    let z := point P hc
    let x := sqDist (z (.anchor i)) (z (.owner i))
    x = sqDist (z (.anchor i)) (z (.owner (successor i))) ∧ x ≤ C.coveringRadius^2 := by
  let hB : C.owners.card=17 := C.ownerCycle_count.symm.trans hc
  let a := Residual.PhaseClosure.OwnerFrames.anchor (base P hc) P.A.reverse i
  let u := DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerIndex C hB a
  have cells := C.ownerCycle.switch_cells u
  have t : sqDist (C.ownerCycle.switch u) (C.centers (C.ownerCycle.owner u)) =
      sqDist (C.ownerCycle.switch u) (C.centers (C.ownerCycle.owner (C.ownerCycle.next u))) :=
    le_antisymm (cells.1.2 _) (cells.2.2 _)
  have ends := frame_arms (base P hc) P.A.reverse i
  dsimp only
  simp only [point,mirror_dist]
  rw [owner_label P hc i, owner_label P hc (successor i)]
  have hnext : C.ownerCycle.next u = Fin.cast hc.symm (successor a) :=
    index_next C hB a
  rw [hnext] at t cells
  rcases ends with e|e
  · rw [e.1,e.2]
    exact ⟨t,cell_distance_le C.covers_actual cells.1⟩
  · rw [e.1,e.2]
    exact ⟨t.symm,cell_distance_le C.covers_actual cells.2⟩

private theorem same_radius (hc : C.ownerCycle.count=17) (g : List Arm) (h : g∈groups P.word) :
    ∃ d : ℝ, d≤C.coveringRadius^2 ∧ ∀ e∈g,
      sqDist (point P hc e.1) (point P hc e.2)=d := by
  obtain h|h := List.mem_append.mp h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨he,hb⟩ := anchor_group P hc i
    refine ⟨_,hb,?_⟩
    intro e he'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
    rcases he' with rfl|rfl
    · rfl
    · exact he.symm
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    let i : Fin P.word.length := ⟨j,List.mem_range.mp hj⟩
    let f := hub P j
    let x := P.physical (Residual.PhaseClosure.CanonicalOII.label (17+j))
    have ids := original_face P hc i
    have hx : x∈f.val := by rw [ids]; simp [x,i]
    refine ⟨_,C.faceWitness_rods f hx,?_⟩
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    all_goals
      simp only [point,mirror_dist]
      apply C.faceWitness_equal_distance f _ hx
      rw [ids]
      simp [i]
    simp [certificateSum]

private theorem shell_lower (hc : C.ownerCycle.count=17) (j : Fin P.D.size) :
    (1-3*upperRadius)^2 ≤ sqNorm (point P hc (.shell j.val)) := by
  rw [point,mirror_norm,shell_label P hc j,←length_sq]
  have hfar := C.interfaceShell_radial_lower (P.D.vertex_mem (shellVertex P.A.f.shift P.A.f.reverse j))
  have floor : 0≤1-3*upperRadius := by linarith [upperRadius_lt_quarter]
  exact pow_le_pow_left₀ floor (by linarith [C.below_upper]) 2

private theorem chord_cap (a b p : Point) (r : ℝ) (ha : sqDist p a≤r^2) (hb : sqDist p b≤r^2) :
    sqDist a b≤4*r^2 := by
  have id : 2*(sqDist p a+sqDist p b)-sqDist a b =
      (2*p.1-a.1-b.1)^2+(2*p.2-a.2-b.2)^2 := by dsimp [sqDist]; ring
  nlinarith only [id,ha,hb,sq_nonneg (2*p.1-a.1-b.1),sq_nonneg (2*p.2-a.2-b.2)]

theorem original (hc : C.ownerCycle.count=17) : Original P.word C.coveringRadius (point P hc) := by
  let hB : C.owners.card=17 := C.ownerCycle_count.symm.trans hc
  have len : P.word.length = P.D.size := Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [point,mirror_norm]
    exact C.ownerCycle.switch_unit _
  · intro g hg a ha b hb
    obtain ⟨d,_,h⟩ := same_radius P hc g hg
    exact (h a ha).trans (h b hb).symm
  · intro g hg a ha
    obtain ⟨d,hd,h⟩ := same_radius P hc g hg
    exact (h a ha).trans_le hd
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    let g : List Arm := [(.witness j,.shell j),(.witness j,.shell ((j+1)%P.word.length)),
      (.witness j,.owner (oi (P.word.take j).sum))]
    have gmem : g∈groups P.word := List.mem_append_right _
      (List.mem_map.mpr ⟨j,hj,rfl⟩)
    obtain ⟨d,hd,h⟩ := same_radius P hc g gmem
    apply chord_cap _ _ (point P hc (.witness j)) C.coveringRadius
    · exact (h (.witness j,.shell j) List.mem_cons_self).trans_le hd
    · exact (h (.witness j,.shell ((j+1)%P.word.length)) (by simp [g])).trans_le hd
  · intro i
    rw [point,mirror_norm,owner_label P hc i,←length_sq]
    let k := Fin.cast hc.symm (Residual.PhaseClosure.OwnerFrames.owner (base P hc) P.A.reverse i)
    have hfar := C.owner_far ((C.ownerCycle_exact (C.ownerCycle.owner k)).mpr ⟨k,rfl⟩)
    exact pow_le_pow_left₀ (by linarith [upperRadius_lt_one])
      (by linarith only [hfar,C.below_upper]) 2
  · intro j hj
    exact shell_lower P hc ⟨j,by simpa only [←len] using hj⟩
  · rw [len,rim_sum]
    have he (i : Fin P.D.size) :
        point P hc (.shell ((i.val+1)%P.D.size)) =
        mirror P.A.reverse (C.centers (P.D.vertex
          (shellVertex P.A.f.shift P.A.f.reverse (finRotate P.D.size i)))) := by
      rw [←DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      exact congrArg (fun v => mirror P.A.reverse (C.centers v)) (shell_label P hc _)
    have ha (i : Fin P.D.size) : point P hc (.shell i.val) =
        mirror P.A.reverse (C.centers (P.D.vertex (shellVertex P.A.f.shift P.A.f.reverse i))) :=
      congrArg (fun v => mirror P.A.reverse (C.centers v)) (shell_label P hc i)
    simp only [he,ha]
    exact actual_shell_budget C P.D hB P.A.f.shift P.A.f.reverse P.A.reverse
  · rw [switch_sum]
    change 2*(30323/10000 : ℝ) ≤ 2*area17 (fun i =>
      mirror P.A.reverse (actualAnchor C hB (Residual.PhaseClosure.OwnerFrames.anchor (base P hc) P.A.reverse i)))
    rw [frame_area]
    linarith only [actual_lower C hB]

end
end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
