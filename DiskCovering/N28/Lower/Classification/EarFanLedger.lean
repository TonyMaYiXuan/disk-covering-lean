module

public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialChain
public import DiskCovering.N28.Lower.Classification.SingleEarReading

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.EarFanLedger
open Root (upperRadius)
open Geometry.Basic (cross length)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open DiskCovering.N28.Lower.Classification.ActualCentral B16.Classification.ActualCentral Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open B16.OwnerCaps.RadialChain Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : DiskCovering.N28.Lower.Classification.OuterEar.Reading A hQ E)

def base (i : Fin A.rim.size) := A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)
def node (a : Fin C.count) (j : Nat) := point (d (C.owner (visit a j)))
def triangles (a : Fin C.count) (s : Point) (j : Nat) := faceArea (node a j) (node a (j+1)) s
def middle (i : Fin A.rim.size) (j : Nat) := if h:j<A.advance i then value (A.middleFace i ⟨j,h⟩) else 0
def inside (i : Fin A.rim.size) := (Finset.univ : Finset (Fin (A.advance i))).image (A.middleFace i)
def selected (i : Fin A.rim.size) := if i=T.cut.1 then insert E.val (inside A i) else inside A i

include A in
theorem corner_known (f : VoronoiFace d) {a b c : Fin 28} (edge : (a,b)∈sides f)
    (hc : c∈f.val) (ha : c≠a) (hb : c≠b) : Corner f a b c := by
  obtain ⟨u,K⟩:=corner_of_edge A.diagram.normalized f edge
  rw [K.vertices] at hc
  simpa only [show c=u from Finset.mem_singleton.mp ((Finset.mem_insert.mp ((Finset.mem_insert.mp hc).resolve_left ha)).resolve_left hb)] using K

theorem middle_area (i : Fin A.rim.size) (j : Fin (A.advance i)) :
    value (A.middleFace i j)=faceArea (node (base A i) (T.ownerPrefix i j.val))
      (node (base A i) (T.ownerPrefix i (j.val+1))) (point (d (A.rim.vertex i))) := by
  have inc : A.rim.vertex i∈(A.middleFace i j).val := by
    have k:=A.middle_one_shell hQ i j
    exact (Finset.mem_inter.mp (k.symm ▸ Finset.mem_singleton_self _)).1
  have off (a) : A.rim.vertex i≠C.owner a := by
    intro eq
    exact (mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)) (eq.symm ▸ C.owner_boundary a)
  have K:=corner_known A _ (DiskCovering.N28.Lower.Classification.OuterEar.middle_directed A hQ ⟨i,j⟩) inc (off _) (off _)
  have v:=Minimality.TwoSideCapacity.scaled_area K
  simpa only [T.owner_at,node,visit,base,Fin.val_castSucc,Fin.val_succ] using v

theorem ear_area_original : value E.val=faceArea (node T.start 0) (node T.start 1) (node T.start 2) := by
  let a:=T.start
  let b:=C.next a
  let c:=C.next b
  have distinct : C.owner c≠C.owner a ∧ C.owner c≠C.owner b := by
    have sz:=E.val.card
    rw [T.ear] at sz
    change ({C.owner a,C.owner b,C.owner c}:Finset _).card=3 at sz
    have pair : ({C.owner a,C.owner b}:Finset _).card≤2 :=
      (Finset.card_insert_le ..).trans (by simp)
    constructor <;> intro eq
    all_goals
      have sub : ({C.owner a,C.owner b,C.owner c}:Finset _)⊆{C.owner a,C.owner b}:=by
        simp [Finset.insert_subset_iff,eq]
      have bad:=Finset.card_le_card sub
      omega
  have dir:=boundary_face_directed C A.diagram.normalized A.diagram.radius_lt_half a E.val
    (by rw [T.ear]; simp [a]) (by rw [T.ear]; simp [a])
  have K:=corner_known A _ dir (by rw [T.ear]; simp [c,b,a] : C.owner c∈E.val.val) distinct.1 distinct.2
  exact Minimality.TwoSideCapacity.scaled_area K

theorem ear_area (_h17 : C.count=17) : value E.val=faceArea (node T.start 0) (node T.start 1) (node T.start 2) := ear_area_original A T

include hQ in
private theorem separate {i : Fin A.rim.size} {j : Fin (A.advance i)} :
    A.middleFace i j≠E.val := fun h=>DiskCovering.N28.Lower.Classification.OuterEar.not_all A hQ ⟨i,j⟩ (h.symm ▸ E.property)

theorem selection (i : Fin A.rim.size) :
    (selected A T i).card=T.advances i ∧
    (∑ f∈selected A T i,value f)=(∑ j∈Finset.range (A.advance i),middle A i j)+if i=T.cut.1 then value E.val else 0 := by
  have inj : Function.Injective (A.middleFace i) := by
    intro j k hk
    have hh: (⟨i,j⟩:DiskCovering.N28.Lower.Classification.OuterEar.Steps A)=⟨i,k⟩:=A.middle_injective hQ hk
    exact Fin.ext ((OuterEar.Reading.step_eq _ _).1 hh).2
  have notmem : E.val∉inside A i := by
    intro h
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp h
    exact separate A (hQ:=hQ) eq
  have count:(inside A i).card=A.advance i := by simp [inside,Finset.card_image_of_injective _ inj]
  have sm : (∑ f∈inside A i,value f)=∑ j∈Finset.range (A.advance i),middle A i j := by
    rw [inside,Finset.sum_image (fun _ _ _ _ he=>inj he),←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _; simp [middle,j.isLt]
  by_cases h:i=T.cut.1
  · subst i
    simp [selected,OuterEar.Reading.advances,notmem,count,sm,add_comm]
  · simp [selected,OuterEar.Reading.advances,h,count,sm]

/-- Prefix sums include the one removed owner face precisely when the prefix
has crossed its seam. This statement retains the original face witnesses. -/
theorem prefix_polygon (i : Fin A.rim.size) (n : Nat) (hn : n≤A.advance i) :
    (∑ j∈Finset.range (T.ownerPrefix i n),triangles (base A i) (point (d (A.rim.vertex i))) j)=
      (∑ j∈Finset.range n,middle A i j)+(if i=T.cut.1 ∧ T.cut.2.val<n then value E.val else 0) := by
  let a:=base A i
  let s:=point (d (A.rim.vertex i))
  let f:=triangles a s
  induction n with
  | zero => simp [OuterEar.Reading.ownerPrefix]
  | succ n ih =>
    have prev:=ih (by omega)
    let j:Fin (A.advance i):=⟨n,by omega⟩
    have mid:=middle_area A T i j
    change value (A.middleFace i j)=faceArea (node a (T.ownerPrefix i n)) (node a (T.ownerPrefix i (n+1))) s at mid
    have mj : middle A i n=value (A.middleFace i j) := by simp [middle,j,show n<A.advance i by omega]
    by_cases inside:i=T.cut.1 ∧ T.cut.2.val=n
    · have w0:T.ownerPrefix i n=n := by
        rw [OuterEar.Reading.ownerPrefix,ite_eq_right (by omega),Nat.add_zero]
      have w1:T.ownerPrefix i (n+1)=n+2 := by simp [OuterEar.Reading.ownerPrefix,inside.1,inside.2]
      have mem : (⟨i,j⟩:DiskCovering.N28.Lower.Classification.OuterEar.Steps A)=T.cut := (OuterEar.Reading.step_eq _ _).2 ⟨inside.1,inside.2.symm⟩
      have first : visit a n=T.start := by
        have e : A.ownerAt hQ i j.castSucc=T.start := (congrArg (fun u : DiskCovering.N28.Lower.Classification.OuterEar.Steps A=>A.ownerAt hQ u.1 u.2.castSucc) mem).trans T.first
        rw [T.owner_at] at e
        change visit a (T.ownerPrefix i n)=T.start at e
        simpa only [w0] using e
      have h0 : node a n = node T.start 0 := by
        unfold node
        rw [first]
        rfl
      have h1 : node a (n+1) = node T.start 1 := by
        unfold node
        rw [visit_succ, first]
        rfl
      have h2 : node a (n+2) = node T.start 2 := by
        unfold node
        rw [show n+2=(n+1)+1 from rfl, visit_succ, visit_succ, first]
        rfl
      have ear:=ear_area_original A T
      rw [←h0,←h1,←h2] at ear
      rw [w0,w1] at mid
      rw [w1,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ _ n,mj]
      rw [w0] at prev
      have before : ¬ (i=T.cut.1 ∧ T.cut.2.val<n) := by omega
      have after : i=T.cut.1 ∧ T.cut.2.val<n+1 := ⟨inside.1, by omega⟩
      simp only [ite_eq_right before, add_zero] at prev
      rw [ite_eq_left after, prev]
      have addFaces : f n + f (n+1) = value (A.middleFace i j) + value E.val := by
        rw [mid, ear]
        unfold f triangles faceArea cross
        ring
      change ((∑ j∈Finset.range n,middle A i j) + f n) + f (n+1) = _
      rw [add_assoc, addFaces, ←add_assoc]
    · have eq : T.ownerPrefix i (n+1)=T.ownerPrefix i n+1 := by
        unfold OuterEar.Reading.ownerPrefix; split_ifs <;> omega
      have changed : (i=T.cut.1 ∧ T.cut.2.val<n+1) ↔ (i=T.cut.1 ∧ T.cut.2.val<n) := by omega
      rw [eq] at mid
      have localValue : triangles (base A i) (point (d (A.rim.vertex i))) (T.ownerPrefix i n) =
          value (A.middleFace i j) := mid.symm
      rw [eq,Finset.sum_range_succ,Finset.sum_range_succ _ n,prev,mj,localValue,if_congr changed rfl rfl]
      ring

theorem polygon_sum_original (i : Fin A.rim.size) :
    (∑ f∈selected A T i,value f)=
      ∑ j∈Finset.range (T.advances i),triangles (base A i) (point (d (A.rim.vertex i))) j := by
  let a:=base A i
  let s:=point (d (A.rim.vertex i))
  let f:=triangles a s
  have hn : T.ownerPrefix i (A.advance i)=T.advances i := by
    unfold OuterEar.Reading.ownerPrefix OuterEar.Reading.advances
    by_cases h:i=T.cut.1 <;> simp [h,T.cut.2.isLt]
  rw [(selection A T i).2]
  have H:=prefix_polygon A T i (A.advance i) le_rfl
  rw [hn] at H
  by_cases hi:i=T.cut.1 <;> simpa [f,a,s,hi,T.cut.2.isLt] using H.symm

theorem close (hn : NormalizedCover d upperRadius) (hQ : originalBlock A.root=interiorSites d)
    (i : Fin A.rim.size) (j : Fin (A.advance i+1)) :
    sqDist (point (d (C.owner (A.ownerAt hQ i j)))) (point (d (A.rim.vertex i)))≤4 := by
  let P:=A.star i
  let k : Fin (P.length-1):=⟨j.val+1,by
    have hi:=j.isLt; have h:=A.star_three i; dsimp [P]; unfold ActualCentral.Frame.advance at hi; omega⟩
  have h:=P.face_vertices k
  rw [A.ownerAt_eq]
  apply Minimality.TwoSideCapacity.scaled_side (f:=P.face k) hn
  · rw [h]; simp [ActualCentral.Frame.slot,k,P]
  · rw [h]; simp

end
end DiskCovering.N28.Lower.Classification.EarFanLedger
