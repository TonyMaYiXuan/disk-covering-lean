module

public import DiskCovering.N30.Lower.Candidate.Angles.Transport
meta import DiskCovering.N30.Lower.Candidate.Angles.Transport

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Angles
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open Geometry.Basic (length_le_of_sq_le)

open DiskCovering.N30.Lower.Candidate.Stress Force.Stress DiskCovering.N30.Lower.Candidate.Bernstein
open scoped BigOperators Matrix
noncomputable section

def inFace (v : Fin 30) (f : Face) : Prop := v.val=f.1 ∨ v.val=f.2.1 ∨ v.val=f.2.2

instance (v : Fin 30) (f : Face) : Decidable (inFace v f) := by unfold inFace; infer_instance

def Cech (c : Fin 30 → Point) (ρ : ℝ) (f : Face) : Prop :=
  ∃ w : Point, ∀ v : Fin 30, inFace v f → sqDist (c v) w ≤ ρ^2

def Rim (c : Fin 30 → Point) (φ : Anchor → ℝ) (ρ : ℝ) : Prop :=
  ∀ j : Anchor, sqDist (c (boundarySite j)) (polar (φ j)) ≤ ρ^2 ∧
    sqDist (c (boundarySite (j+1))) (polar (φ j)) ≤ ρ^2

def sourceFace (i : Fin 24) := tripleNat (sites (Fin.castAdd 16 i))

theorem source_checked :
    (∀ i : Fin 24, sourceFace i ∈ (referenceFaces.getD 0 #[]).toList) ∧
    (∀ v : Fin 30, reindexed 0 v = v) ∧
    (∀ e : Rod, let f := contactIndex e
      if h : f.val<24 then inFace (vertex f (slot e)) (sourceFace ⟨f.val,h⟩)
      else let j : Anchor := ⟨f.val-24,by omega⟩
           vertex f (slot e)=boundarySite j ∨ vertex f (slot e)=boundarySite (j+1)) ∧
    (∀ f ∈ (referenceFaces.getD 0 #[]).toList, translateFace (permTable 0) f = f) ∧
    (∀ t : SwitchChain, (selector t).1=0 → (selector t).2=0) := by native_decide

theorem original_network (c : Fin 30 → Point) (φ : Anchor → ℝ) (ρ : ℝ) (hρ : 0≤ρ)
    (hφ : Capped φ) (hrim : Rim c φ ρ)
    (hc : ∀ i : Fin 24, Cech c ρ (sourceFace i)) : radius ≤ ρ := by
  let w (i : Fin 24) := Classical.choose (hc i)
  let locations : Contact → Point := fun i =>
    Fin.addCases (motive := fun _ => Point) w (fun j : Anchor => polar (φ j)) i
  let z : Node → Point := fun i =>
    Fin.addCases (motive := fun _ => Point) c locations i
  have centerAt (i : Fin 30) : z (siteNode i)=c i := Fin.addCases_left _
  have witnessAt (f : Contact) : z (contactNode f)=locations f := Fin.addCases_right _
  apply radius_le_of_candidate_104 φ hφ z ρ
  · intro j
    rw [anchorVertex,witnessAt]
    exact Fin.addCases_right _
  · intro e
    apply length_le_of_sq_le hρ
    rw [rod_labels,centerAt,witnessAt]
    let f := contactIndex e
    have hb := source_checked.2.2.1 e
    by_cases h : f.val<24
    · let i : Fin 24 := ⟨f.val,h⟩
      have he : f=Fin.castAdd 16 i := Fin.ext rfl
      have hw : locations f=w i := by rw [he]; exact Fin.addCases_left _
      change sqDist (c (vertex f (slot e))) (locations f) ≤ ρ^2
      rw [hw]
      have contact_lt : (contactIndex e).val < 24 := h
      exact (Classical.choose_spec (hc i)) _ (by simpa only [dite_eq_left contact_lt] using hb)
    · let j : Anchor := ⟨f.val-24,by omega⟩
      have he : f=Fin.natAdd 24 j := Fin.ext (by change f.val=24+(f.val-24); omega)
      have hw : locations f=polar (φ j) := by rw [he]; exact Fin.addCases_right _
      change sqDist (c (vertex f (slot e))) (locations f) ≤ ρ^2
      rw [hw]
      have hv : vertex f (slot e)=boundarySite j ∨ vertex f (slot e)=boundarySite (j+1) := by
        have contact_ge : ¬(contactIndex e).val < 24 := h
        simpa only [dite_eq_right contact_ge] using hb
      rcases hv with hm|hm
      · rw [hm]; exact (hrim j).1
      · rw [hm]; exact (hrim j).2

def rowFace (m : Fin 6) (j : Fin 24) := (network m).faces.getD j.val default
def physicalFace (m : Fin 6) (g : Symmetry) (j : Fin 24) : Face :=
  translateFace (permTable g) (tripleNat (rowFace m j))
def triVertex (v : Sites) (i : Nat) : Fin 30 := if i=0 then v.1 else if i=1 then v.2.1 else v.2.2

theorem flip_faces : (∀ (m : Fin 6) (g : Symmetry) (j : Fin 24) (i : Fin 3),
    inFace (reindexed g (triVertex (rowFace m j) i.val)) (physicalFace m g j)) ∧
    (∀ (m : Fin 6) (g : Symmetry) (j : Fin 24), physicalFace m g j ∈
      ((referenceFaces.getD (m.val+1) #[]).map (translateFace (permTable g))).toList) ∧
    (∀ e : Rod, 72 ≤ e.val → let j : Anchor := ⟨(e.val-72)/2,by omega⟩
      (⟨(j.val+(e.val-72)%2)%16,by omega⟩ : Fin 30)=boundarySite j ∨
      (⟨(j.val+(e.val-72)%2)%16,by omega⟩ : Fin 30)=boundarySite (j+1)) := by native_decide

theorem flipped_network (m : Fin 6) (g : Symmetry) (c : Fin 30 → Point) (φ : Anchor → ℝ) (ρ : ℝ)
    (hρ : 0≤ρ) (hu : ρ≤upperRadius) (hlo : ∀ j,0≤cyclicGap φ j) (hφ : Capped φ)
    (hrim : Rim c φ ρ) (hc : ∀ j : Fin 24, Cech c ρ (physicalFace m g j)) : False := by
  let w (j : Fin 24) := Classical.choose (hc j)
  let c' (v : Fin 30) := iso g φ (c (reindexed g v))
  let q' (j : Anchor) := iso g φ (polar (φ (mappedAnchor g j)))
  let z : Fin 70 → Point := fun i =>
    Fin.addCases (motive := fun _ => Point) q'
      (fun j : Fin 54 => Fin.addCases (motive := fun _ => Point) c' (fun k => iso g φ (w k)) j) i
  have cz (v : Fin 30) : z (center v)=c' v := by simp [z,center,Fin.addCases_right]
  have qz (j : Anchor) : z (Fin.castAdd 54 j)=q' j := Fin.addCases_left _
  have wz (j : Fin 24) : z (Fin.natAdd 46 j)=iso g φ (w j) := by
    have h : Fin.natAdd 46 j = Fin.natAdd 16 (Fin.natAdd 30 j) := by
      apply Fin.ext
      change 46 + j.val = 16 + (30 + j.val)
      omega
    rw [h]
    simp [z,Fin.addCases_right]
  have ha (j : Anchor) : z (Fin.castAdd 54 j)=polar (2*Real.pi*turns g φ j) :=
    (qz j).trans (polar_transport g φ j)
  apply positive_flip_excluded m (gapTurns g φ) (turns g φ) (cap_transport g φ hlo hφ) z ha
  intro e
  have endpoint : upperRadius = (218039432 : ℝ) / 10^9 := by
    norm_num [upperRadius, upperRadiusQ]
  have hs := pow_le_pow_left₀ hρ hu 2
  rw [endpoint] at hs
  apply le_trans _ hs
  have swap (x y : Point) : sqDist x y = sqDist y x := by
    dsimp [sqDist]
    ring
  by_cases he : e.val<72
  · let j : Fin 24 := ⟨e.val/3,by omega⟩
    let i : Fin 3 := ⟨e.val%3,by omega⟩
    let v := triVertex (rowFace m j) i.val
    have hed : edge (network m) e=(Fin.natAdd 46 j,center v) := by simp [edge,he,j,i,v,rowFace,triVertex]
    rw [hed,wz,cz]
    change sqDist (iso g φ (w j)) (iso g φ (c (reindexed g v))) ≤ _
    rw [iso_distance]
    rw [swap (w j) (c (reindexed g v))]
    exact (Classical.choose_spec (hc j)) _ (flip_faces.1 m g j i)
  · let j : Anchor := ⟨(e.val-72)/2,by omega⟩
    let v : Fin 30 := ⟨(j.val+(e.val-72)%2)%16,by omega⟩
    have hed : edge (network m) e=(Fin.castAdd 54 j,center v) := by simp [edge,he,j,v]
    rw [hed,qz,cz]
    change sqDist (iso g φ (polar (φ (mappedAnchor g j)))) (iso g φ (c (reindexed g v))) ≤ _
    rw [iso_distance]
    rw [swap (polar (φ (mappedAnchor g j))) (c (reindexed g v))]
    have hv : v=boundarySite j ∨ v=boundarySite (j+1) := flip_faces.2.2 e (Nat.le_of_not_gt he)
    rcases label_transport.2.1 g j with forward | reversed
    · rcases hv with h | h
      · rw [h, forward.1]
        exact (hrim (mappedAnchor g j)).1
      · rw [h, forward.2]
        exact (hrim (mappedAnchor g j)).2
    · rcases hv with h | h
      · rw [h, reversed.1]
        exact (hrim (mappedAnchor g j)).2
      · rw [h, reversed.2]
        exact (hrim (mappedAnchor g j)).1

/-- Every labelled filling of the actual owner cycle, with shared physical triple witnesses,
forces the true-root lower bound on the entire necessary angle domain. -/
theorem complete_angle_cech_exit (c : Fin 30 → Point) (φ : Anchor → ℝ) (ρ : ℝ) (hρ : 0≤ρ)
    (hlo : ∀ j,0≤cyclicGap φ j) (hφ : Capped φ) (hrim : Rim c φ ρ)
    (x : FaceChain) (hx : boundaryMatrix *ᵥ x=ownerCycle)
    (hc : ∀ j : Fin 60, x j=1 → Cech c ρ (allowedFaces.getD j.val (30,30,30))) : radius≤ρ := by
  by_cases hu : ρ≤upperRadius
  · obtain ⟨t,_,hp⟩ := extract_actual_faces x hx (Cech c ρ) hc
    obtain ⟨hr,hg,_⟩ := branch_range t
    by_cases h : (selector t).1=0
    · apply original_network c φ ρ hρ hφ hrim
      intro j
      have hf := source_checked.1 j
      have h0 := source_checked.2.2.2.2 t h
      apply hp
      unfold selectedFaces
      simp only [h,h0,Array.toList_map]
      rw [← source_checked.2.2.2.1 _ hf]
      exact List.mem_map.mpr ⟨sourceFace j,hf,rfl⟩
    · let m : Fin 6 := ⟨(selector t).1-1, by omega⟩
      let g : Symmetry := ⟨(selector t).2,hg⟩
      have hm : (selector t).1=m.val+1 := by dsimp [m]; omega
      exfalso
      apply flipped_network m g c φ ρ hρ hu hlo hφ hrim
      intro j
      apply hp
      simpa only [selectedFaces,hm,permTable,g] using flip_faces.2.1 m g j
  · exact radius_lt_upperRadius.le.trans (le_of_lt (lt_of_not_ge hu))

end
end DiskCovering.N30.Lower.Candidate.Angles
