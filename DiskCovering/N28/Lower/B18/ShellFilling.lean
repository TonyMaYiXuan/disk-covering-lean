module

public import DiskCovering.N28.Lower.B18.ClippedArea
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ExteriorBudget

@[expose] public section

/-! The same ordered nine original shell sites supply the patch boundary,
every removed ear, and all remaining faces at the central root. -/

namespace DiskCovering.N28.Lower.B18.ShellFilling
open Root (upperRadius)
open Geometry.Basic (cross length)

open Classification.ActualCentral Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralPatchIncidence Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Rod.TwoLayerBoundaryCount Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (cycle siteAt)
open Geometry.Basic.OrthogonalPhase DiskCovering.N28.Lower.B18.PortShape
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {rev : Bool} {s : Shape}
variable (A : Frame d σ C) (S : Reading 9 A.rim.size rev)

def vertex : Fin 9 ↪ Fin 28 := S.map.toEmbedding.trans A.rim.vertex

def face (i : Fin 9) := A.rim.insideFace (S.edge i)

def triple (i : Fin 9) : Finset (Fin 28) :=
  {vertex A S i,vertex A S (i+1),vertex A S (i+2)}

private theorem subset (i : Fin 9) : triple A S i ⊆ originalBlock A.root := by
  have h (j : Fin 9) : vertex A S j∈originalBlock A.root :=
    (Finset.mem_inter.mp (A.rim.vertex_mem (S.map j))).1
  simp [triple,Finset.insert_subset_iff,h]

private theorem absent (i : Fin 9) : A.root.val ∉ triple A S i := by
  have h (j : Fin 9) : A.root.val≠vertex A S j := by
    intro e
    exact A.rootDeep (e.symm ▸ (Finset.mem_inter.mp (A.rim.vertex_mem (S.map j))).2)
  simp [triple,h]

private theorem inj : Function.Injective (triple A S) := by
  intro i j e
  have h : ({i,i+1,i+2} : Finset (Fin 9))={j,j+1,j+2} := by
    apply Finset.map_injective (vertex A S)
    simpa only [triple,Finset.map_insert,Finset.map_singleton] using e
  exact (by decide +kernel : ∀ i j : Fin 9,
    ({i,i+1,i+2} : Finset (Fin 9))={j,j+1,j+2} → i=j) i j h

include S in
private theorem patch_count (h18 : C.count=18) :
    (Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock A.root)).card=9 := by
  have hQ := (A.saturated (by omega)).1
  have hc := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h18,←hQ] at hc
  have sz : A.rim.size=9 := by simpa using (Fintype.card_congr S.map).symm
  have h := A.faces
  let F := Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock A.root)
  let e : ↥F ≃ Geometry.CentralPatch.CentralPatchEuler.PatchFace d (originalBlock A.root) :=
    ⟨fun f => ⟨f.val,(Finset.mem_filter.mp f.property).2⟩,
      fun f => ⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.property⟩⟩,
      fun _ => rfl,fun _ => rfl⟩
  have eq := Fintype.card_congr e
  rw [Fintype.card_coe,Geometry.CentralPatch.CentralPatchEuler.face_card] at eq
  dsimp only [F] at eq
  omega

theorem patch_sum :
    (∑ i,cross (d (A.rim.vertex i)) (d (A.rim.vertex (finRotate A.rim.size i))))/2 =
      ∑ f∈Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock A.root),Geometry.UnitDiskVoronoi.VoronoiStarArea.area f := by
  let F := Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock A.root)
  let w (p : Fin 28 × Fin 28) := cross (d p.1) (d p.2)
  have h := sum_faces_eq_boundary F (fun f => directedEdges (positiveTriangle f)) w
    (fun f _ g _ e hf hg => directed_edge_unique A.diagram.normalized f g e hf hg)
    (fun e _ => by dsimp [w,cross]; ring)
  change _=∑ e∈Geometry.CentralPatch.CentralPatchBoundary.rim d (originalBlock A.root),w e at h
  rw [A.rim.rim_complete,Finset.sum_image (by
    intro i _ j _ e
    exact A.rim.vertex.injective (congrArg Prod.fst e))] at h
  simpa only [w,F,Geometry.UnitDiskVoronoi.VoronoiStarArea.area,←Finset.sum_div] using congrArg (· / 2) h.symm

private theorem endpoints (i : Fin 9) :
    (A.rim.vertex (S.edge i),A.rim.vertex (finRotate _ (S.edge i))) =
      if rev then (vertex A S (i+1),vertex A S i) else (vertex A S i,vertex A S (i+1)) := by
  have h := S.step i
  rw [finRotate_apply] at h
  cases rev <;> simp only [Classification.AnnularReading.Reading.edge,Bool.false_eq_true,ite_false,ite_true,vertex,
    Function.Embedding.trans_apply,Equiv.toEmbedding_apply,finRotate_apply] at h ⊢
  · rw [h]
  · rw [h]

private theorem face_identify (i : Fin 9) (f : VoronoiFace d) (hf : f.val=triple A S i) :
    f=face A S i := by
  let u := A.rim.vertex (S.edge i)
  let v := A.rim.vertex (finRotate _ (S.edge i))
  have hr : (u,v)∈Geometry.CentralPatch.CentralPatchBoundary.rim d (originalBlock A.root) := by
    rw [A.rim.rim_complete]
    exact Finset.mem_image.mpr ⟨S.edge i,Finset.mem_univ _,rfl⟩
  have hc := pair_card_one_of_rim A.diagram.normalized hr
  have members : u∈f.val ∧ v∈f.val := by
    have h : (u,v)=(if rev then (vertex A S (i+1),vertex A S i) else
      (vertex A S i,vertex A S (i+1))) := endpoints A S i
    have left := congrArg Prod.fst h
    have right := congrArg Prod.snd h
    cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true] at left right <;>
      simp only [left,right,hf,triple,Finset.mem_insert,Finset.mem_singleton,true_or,or_true,and_self]
  obtain ⟨_,_,l,r,_,_,_,_⟩ := directed_edge_owners A.diagram.normalized _ (A.rim.inside_edge (S.edge i))
  exact Finset.card_le_one.mp hc.le f (mem_pairFaces.mpr ⟨hf.symm ▸ subset A S i,members⟩)
    _ (mem_pairFaces.mpr ⟨A.rim.inside_subset _,l,r⟩)

variable (L : DiskCovering.N28.Lower.B18.OriginalDeployment.Chart s C rev)

abbrev Labels := ∀ i : Fin 9,L.label (36+i.val)=vertex A S i

private theorem physical_site (h : Labels A S L) (n : Nat) :
    L.point (siteAt (shell n))=reflected rev (d (vertex A S (Fin.ofNat 9 n))) := by
  have lo : 45 ≤ first s := by unfold first; split <;> decide
  have hn := Nat.mod_lt n (by decide : 0<9)
  have small : 36+n%9<86 := by omega
  simp only [OriginalDeployment.Chart.point,siteAt,shell,Fin.ofNat,Nat.mod_eq_of_lt small,
    show ¬36+n%9<18 by omega,show 36+n%9<first s by omega,ite_eq_left]
  exact congrArg (fun x => reflected rev (d x)) (h (Fin.ofNat 9 n))

private theorem original_ear (h : Labels A S L) (n : Nat) (hm : n∈s.marks) :
    (face A S (Fin.ofNat 9 n)).val=triple A S (Fin.ofNat 9 n) := by
  let i := Fin.ofNat 9 n
  have hh : [shell n,shell (n+1),shell (n+2)]∈DiskCovering.N28.Lower.B18.PortShape.faces s := by
    simp [DiskCovering.N28.Lower.B18.PortShape.faces,ears,List.mem_map.mpr ⟨n,hm,rfl⟩]
  obtain ⟨f,hh⟩ := L.original _ hh
  have bound (t : Nat) (ht : shell t ∈ [shell n,shell (n+1),shell (n+2)]) :
      vertex A S (Fin.ofNat 9 t)∈f.val := by
    rw [←h]
    exact (hh _ ht).2.2
  have id (a : Nat) : Fin.ofNat 9 (n+a)=i+Fin.ofNat 9 a := by
    apply Fin.ext
    simp [i,Fin.ofNat,Fin.val_add,Nat.add_mod]
  have one : Fin.ofNat 9 (n+1)=i+1 := id 1
  have two : Fin.ofNat 9 (n+2)=i+2 := id 2
  have neq := (by decide +kernel : ∀ i : Fin 9,i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2) i
  have set : f.val=triple A S i := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · have a := bound n (by simp)
      have b := bound (n+1) (by simp)
      have c := bound (n+2) (by simp)
      rw [one] at b
      rw [two] at c
      exact Finset.insert_subset_iff.mpr ⟨a,Finset.insert_subset_iff.mpr
        ⟨b,Finset.singleton_subset_iff.mpr c⟩⟩
    · simp [triple,f.card,(vertex A S).injective.ne neq.1,
        (vertex A S).injective.ne neq.2.1,(vertex A S).injective.ne neq.2.2]
  exact (face_identify A S i f set) ▸ set

def cutArcs (i : Nat) : List Arc := (List.range 3).map fun j =>
  ⟨Fin.ofNat 86 (shell (i+j)),Fin.ofNat 86 (shell (i+(j+1)%3)),-1⟩

private theorem cut_signed (h : Labels A S L) (n : Nat) (hm : n∈s.marks) :
    area (cutArcs n) L.point = -Geometry.UnitDiskVoronoi.VoronoiStarArea.area (face A S (Fin.ofNat 9 n)) := by
  let i := Fin.ofNat 9 n
  let f := face A S i
  let v := vertex A S
  have e : f.val={v i,v (i+1),v (i+2)} := original_ear A S L h n hm
  have dir := A.rim.inside_edge (S.edge i)
  change _ ∈ directedEdges (positiveTriangle f) at dir
  rw [endpoints A S i] at dir
  have neq := (by decide +kernel : ∀ i : Fin 9,i+2≠i ∧ i+2≠i+1) i
  have id (a : Nat) : Fin.ofNat 9 (n+a)=i+Fin.ofNat 9 a := by
    apply Fin.ext
    simp [i,Fin.ofNat,Fin.val_add,Nat.add_mod]
  have one : Fin.ofNat 9 (n+1)=i+1 := id 1
  have two : Fin.ofNat 9 (n+2)=i+2 := id 2
  have H (j : Nat) : L.point (Fin.ofNat 86 (shell j))=
      reflected rev (d (v (Fin.ofNat 9 j))) := physical_site A S L h j
  change (List.map _ (cutArcs n)).sum/2 = -Geometry.UnitDiskVoronoi.VoronoiStarArea.area f
  simp only [cutArcs,show List.range 3=[0,1,2] by decide,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Int.cast_neg,Int.cast_one,neg_one_mul,Nat.add_zero,
    show (0+1)%3=1 by decide,show (1+1)%3=2 by decide,show (2+1)%3=0 by decide,H,one,two]
  cases rev
  · simp only [Bool.false_eq_true,ite_false,reflected] at dir ⊢
    have t := B16.LowDegree.ElevenShell.face_value_of_edge A.diagram.normalized f e
      (v.injective.ne neq.1) (v.injective.ne neq.2) dir
    dsimp only [Geometry.UnitDiskVoronoi.VoronoiStarArea.area,i] at *
    linarith only [t]
  · simp only [ite_true,reflected,reflect_cross] at dir ⊢
    have e' : f.val={v (i+1),v i,v (i+2)} := by rw [e,Finset.insert_comm]
    have t := B16.LowDegree.ElevenShell.face_value_of_edge A.diagram.normalized f e'
      (v.injective.ne neq.2) (v.injective.ne neq.1) dir
    dsimp only [Geometry.UnitDiskVoronoi.VoronoiStarArea.area,i,cross] at *
    linarith only [t]

private theorem area_append (as bs : List Arc) (z : Site → Point) :
    area (as++bs) z=area as z+area bs z := by
  simp only [area,List.map_append,List.sum_append,add_div]

private theorem area_ears (ms : List Nat) (z : Site → Point) :
    area (ms.flatMap cutArcs) z=(ms.map (fun i => area (cutArcs i) z)).sum := by
  induction ms with
  | nil => simp [area]
  | cons i ms ih => simp only [List.flatMap_cons,area_append,List.map_cons,List.sum_cons,ih]

/-- Only the true shell labels are required after chart incidence is known.
The two physical polygon budgets follow for every registered row. -/
theorem excluded (labels : Labels A S L) {clipped : Bool} {key : Nat}
    (hk : key∈(if clipped then DiskCovering.N28.Lower.B18.OneEar.keyGroups else K9.NineShell.keyGroups).flatten)
    (hs : DiskCovering.N28.Lower.B18.PortShape.read clipped key=some s) (hn : NormalizedCover d upperRadius)
    (credit : DiskCovering.N28.Lower.B18.PortArea.Credit s (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d A.root.val).card) : False := by
  have marks : marksOK s := by
    cases clipped
    · exact K9.Shell.NineShell.PortRows.marks_at key hk hs
    · exact OneEar.PortRows.marks_at key hk hs
  let F := Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock A.root)
  let ear := fun n => face A S (Fin.ofNat 9 n)
  let cut := s.marks.toFinset.image ear
  have sub : cut⊆F := by
    rintro f hf
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,A.rim.inside_subset _⟩
  have unique : Set.InjOn ear ↑s.marks.toFinset := by
    intro i hi j hj eq
    have mi := List.mem_toFinset.mp hi
    have mj := List.mem_toFinset.mp hj
    have tri := (original_ear A S L labels i mi).symm.trans
      ((congrArg Subtype.val eq).trans (original_ear A S L labels j mj))
    have v := congrArg Fin.val (inj A S tri)
    simpa only [Fin.ofNat,Nat.mod_eq_of_lt (marks.2 i mi),Nat.mod_eq_of_lt (marks.2 j mj)] using v
  have hcnt : cut.card=s.marks.length :=
    (Finset.card_image_of_injOn unique).trans (List.toFinset_card_of_nodup marks.1)
  have total := L.cycle_value (t:=36) (fun i : Fin 9 => reflected rev (d (vertex A S i)))
    (fun i => by simpa [shell,Fin.ofNat,Nat.mod_eq_of_lt i.isLt] using physical_site A S L labels i.val)
  change area (cycle 36 9) L.point =
    (∑ i, cross (reflected rev (d (A.rim.vertex (S.map i))))
      (reflected rev (d (A.rim.vertex (S.map (finRotate 9 i))))))/2 at total
  rw [area_read S (fun j => d (A.rim.vertex j)),patch_sum A] at total
  have priced : area (s.marks.flatMap cutArcs) L.point= -(∑ f∈cut,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f) := by
    rw [area_ears,←List.sum_toFinset _ marks.1,Finset.sum_image unique,←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i hi => cut_signed A S L labels i (List.mem_toFinset.mp hi))
  have h18 : C.count=18 := by simpa using (Fintype.card_congr L.owners.map).symm
  apply L.excluded_of_inner_filling hk hs hn (mem_interiorSites.mp A.root.property) credit (F\cut)
  · rw [Finset.card_sdiff_of_subset sub,show F.card=9 from patch_count A S h18]
    have hi := Finset.card_le_card sub
    change cut.card ≤ F.card at hi
    rw [show F.card=9 from patch_count A S h18] at hi
    omega
  · intro f hf
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Geometry.CentralPatch.CentralPatchLink.deep_face_subset
      A.diagram.normalized A.root (origin_mem A.root) A.rootDeep f hf⟩,?_⟩
    intro hc
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
    exact absent A S _ ((original_ear A S L labels i (List.mem_toFinset.mp hi)) ▸ hf)
  · change area (cycle 36 9 ++ s.marks.flatMap cutArcs) L.point = _
    rw [area_append,total,priced]
    have H := Finset.sum_sdiff sub (f:=Geometry.UnitDiskVoronoi.VoronoiStarArea.area)
    linarith only [H]

end
end DiskCovering.N28.Lower.B18.ShellFilling
