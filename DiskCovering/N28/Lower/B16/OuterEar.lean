module

public import DiskCovering.N28.Lower.B16.OuterBand

@[expose] public section

namespace DiskCovering.N28.Lower.B16.FlatLayers
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral
open scoped Classical

private def consecutive (a b : Fin 16) : Prop := b=a+1 ∨ a=b+1

private theorem three_ports {a b c : Fin 16} (hne : b≠c)
    (hab : consecutive a b) (hac : consecutive a c) :
    ∃ p : Fin 16, ({a,b,c} : Finset _) = {p,p+1,p+2} := by
  rcases hab with h | h <;> rcases hac with h' | h'
  · exact (hne (h.trans h'.symm)).elim
  · refine ⟨c,?_⟩
    rw [h,h',add_assoc]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨b,?_⟩
    rw [h',h,add_assoc]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  · exact (hne (add_right_cancel (h.symm.trans h'))).elim

/-- Every actual pure-owner face in the nine-shell layer is an ear on
three consecutive owners. Its long side is the sole original owner chord. -/
theorem ear_of_nine {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (F : Frame d σ C)
    (hb : C.count=16) (hQ : originalBlock F.root=interiorSites d) (h9 : F.rim.size=9)
    (hd : ∀ x∉unitBoundaryCells d,6≤(neighbors d x).card) (t : OwnerFace d) :
    let o := fun i : Fin 16 => C.owner (finCongr hb.symm i)
    ∃ p : Fin 16, t.val.val={o p,o (p+1),o (p+2)} ∧
      edges d (unitBoundaryCells d) \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) = {{o p,o (p+2)}} := by
  let port := finCongr hb.symm
  let o := C.owner ∘ port
  let chords := edges d (unitBoundaryCells d) \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)
  have hbound : chords.card≤1 := by
    have h := owner_chord_budget F hb hQ hd
    change chords.card+F.rim.size≤10 at h
    omega
  have oi : Function.Injective o := C.owner_injective.comp port.injective
  have step (a : Fin 16) : port (a+1)=C.next (port a) := by
    apply Fin.ext
    change (a.val+1)%16=(a.val+1)%C.count
    rw [hb]
  have boundary (a : Fin 16) : (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) (port a)={o a,o (a+1)} := by
    simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,o,step]
  have pair_iff {a b : Fin 16} (hne : a≠b) :
      ({o a,o b} : Finset _) ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) ↔ consecutive a b := by
    constructor
    · intro h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      let k := port.symm j
      have h' := (boundary k).symm.trans ((congrArg (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) (port.apply_symm_apply j)).trans hj)
      have ha : o a∈({o k,o (k+1)} : Finset _) := h'.symm ▸ (by simp : o a∈({o a,o b}:Finset _))
      have hb : o b∈({o k,o (k+1)} : Finset _) := h'.symm ▸ (by simp : o b∈({o a,o b}:Finset _))
      simp only [Finset.mem_insert,Finset.mem_singleton,oi.eq_iff] at ha hb
      rcases ha with ha|ha <;> rcases hb with hb|hb
      · exact (hne (ha.trans hb.symm)).elim
      · exact Or.inl (by rw [ha,hb])
      · exact Or.inr (by rw [ha,hb])
      · exact (hne (ha.trans hb.symm)).elim
    · rintro (rfl|rfl)
      · exact Finset.mem_image.mpr ⟨port a,Finset.mem_univ _,boundary a⟩
      · exact Finset.mem_image.mpr ⟨port b,Finset.mem_univ _,by rw [boundary,Finset.pair_comm]⟩
  have owner_pos {x : Fin 28} (hx : x∈t.val.val) : ∃ a, o a=x := by
    obtain ⟨a,ha⟩ := (C.owner_range x).mp (t.prop hx)
    exact ⟨port.symm a,(congrArg C.owner (port.apply_symm_apply a)).trans ha⟩
  obtain ⟨x,y,z,hxy,hxz,hyz,hface⟩ := Finset.card_eq_three.mp t.val.card
  obtain ⟨a,ha⟩ := owner_pos (x:=x) (by rw [hface]; simp)
  obtain ⟨b,hb'⟩ := owner_pos (x:=y) (by rw [hface]; simp)
  obtain ⟨c,hc⟩ := owner_pos (x:=z) (by rw [hface]; simp)
  simp only [←ha,←hb',←hc] at hface hxy hxz hyz
  have edge {i j : Fin 16} (hi : o i∈t.val.val) (hj : o j∈t.val.val) (hne : o i≠o j) :
      ({o i,o j} : Finset _) ∈ edges d (unitBoundaryCells d) :=
    face_pair_mem_edges (Finset.mem_filter.mpr ⟨t.val.prop,t.prop⟩) _
      (Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩) (by simp [hne])
  have absent {i j : Fin 16} (hi : o i∈t.val.val) (hj : o j∈t.val.val) (hne : o i≠o j)
      (h : ¬ consecutive i j) : ({o i,o j} : Finset _) ∈ chords :=
    Finset.mem_sdiff.mpr ⟨edge hi hj hne,fun hh => h ((pair_iff (fun q => hne (congrArg o q))).mp hh)⟩
  have two_chords {i j k : Fin 16} (hi : o i∈t.val.val) (hj : o j∈t.val.val) (hk : o k∈t.val.val)
      (hij : o i≠o j) (hik : o i≠o k) (hjk : o j≠o k)
      (hj' : ¬ consecutive i j) (hk' : ¬ consecutive i k) : False := by
    have h := Finset.card_le_one.mp hbound _ (absent hi hj hij hj') _ (absent hi hk hik hk')
    have hjk' : o j ∈ ({o i,o k} : Finset _) := h ▸ (by simp : o j∈({o i,o j}:Finset _))
    simp [hij.symm,hjk] at hjk'
  have ma : o a∈t.val.val := by rw [hface]; simp
  have mb : o b∈t.val.val := by rw [hface]; simp
  have mc : o c∈t.val.val := by rw [hface]; simp
  have shape : ∃ p : Fin 16, ({a,b,c} : Finset _)={p,p+1,p+2} := by
    by_cases hab : consecutive a b <;> by_cases hac : consecutive a c
    · exact three_ports (fun q => hyz (congrArg o q)) hab hac
    · have hbc : consecutive b c := by
        by_contra h
        exact two_chords mc ma mb hxz.symm hyz.symm hxy (fun e => hac e.symm) (fun e => h e.symm)
      obtain ⟨p,hp⟩ := three_ports (fun q => hxz (congrArg o q)) hab.symm hbc
      exact ⟨p,by rwa [Finset.insert_comm a b]⟩
    · have hbc : consecutive b c := by
        by_contra h
        exact two_chords mb ma mc hxy.symm hyz hxz (fun e => hab e.symm) h
      obtain ⟨p,hp⟩ := three_ports (fun q => hxy (congrArg o q)) hac.symm hbc.symm
      exact ⟨p,by rw [Finset.insert_comm c a,Finset.pair_comm c b] at hp; exact hp⟩
    · exact (two_chords ma mb mc hxy hxz hyz hab hac).elim
  obtain ⟨p,hp⟩ := shape
  have hface' : t.val.val={o p,o (p+1),o (p+2)} := by
    rw [hface]
    simpa only [Finset.image_insert,Finset.image_singleton] using congrArg (fun S => S.image o) hp
  have apart : ∀ i : Fin 16,i≠i+2 ∧ ¬ consecutive i (i+2) := by
    unfold consecutive
    decide +kernel
  have hlong := absent (i:=p) (j:=p+2) (by rw [hface']; simp) (by rw [hface']; simp)
    (oi.ne (apart p).1) (apart p).2
  refine ⟨p,hface',?_⟩
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hlong)
    (by rw [Finset.card_singleton]; exact hbound)).symm

/-- The inner face on the sole owner's ear chord is an advancing shell
face, with both endpoints inherited unchanged from the original diagram. -/
theorem ear_chord_has_shell {n : ℕ} {d : Fin n → Point} {C : BoundaryCycle d} {σ : ℝ} (F : Frame d σ C)
    (hQ : originalBlock F.root=interiorSites d) (hc : Fintype.card (OwnerFace d)=1)
    (t : OwnerFace d) {x y : Fin n} (hx : x∈t.val.val) (hy : y∈t.val.val) (hne : x≠y)
    (hchord : ({x,y} : Finset _) ∉ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)) :
    ∃ i j, ({x,y} : Finset _) ⊆ (F.middleFace i j).val := by
  obtain hcontact | ⟨g,hgf,hxg,hyg⟩ := face_pair_boundary_or_second F.diagram.normalized t.val hx hy hne
  · exact (hchord (((Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.pair_mem_boundaryEdges_iff C) F.diagram.normalized F.diagram.radius_lt_half hne).mpr hcontact)).elim
  have hg : ¬g.val⊆originalBlock F.root := fun h =>
    (mem_interiorSites.mp (originalBlock_subset F.root (h hxg))) (t.prop hx)
  rcases F.exterior_cases hQ g hg with hall|⟨i,hi⟩|⟨i,j,hij⟩
  · let e := (Fintype.equivFin (OwnerFace d)).trans (finCongr hc)
    exact (hgf (congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨g,hall⟩) (e t))))).elim
  · have h₁ := Finset.mem_inter.mpr ⟨hxg,t.prop hx⟩
    have h₂ := Finset.mem_inter.mpr ⟨hyg,t.prop hy⟩
    rw [←hi,rim_has_one_owner F i] at h₁ h₂
    exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
  · exact ⟨i,j,by rw [hij]; exact Finset.insert_subset_iff.mpr ⟨hxg,Finset.singleton_subset_iff.mpr hyg⟩⟩

end DiskCovering.N28.Lower.B16.FlatLayers
