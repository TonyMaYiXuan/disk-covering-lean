module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.Classification.ClippedAnnulus
public import DiskCovering.N28.Lower.B17.FourCutEdges

@[expose] public section

namespace DiskCovering.N28.Lower.B17.FourCut
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Minimality.TwoSideCapacity Minimality.FiveStar
open Minimality.OwnerEdgeTax Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open DiskCovering.N28.Lower.B17.FanSpan
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A hQ E)

def row (hn : NormalizedCover d upperRadius) (k : Fin C.count) : VoronoiFace d :=
  (outer_edge_face C hn (by norm_num [upperRadius,upperRadiusQ]) k).choose

theorem row_edge (hn : NormalizedCover d upperRadius) (k : Fin C.count) :
    (C.owner k,C.owner (C.next k))∈sides (row hn k) :=
  (outer_edge_face C hn (by norm_num [upperRadius,upperRadiusQ]) k).choose_spec

private theorem distinct17 {n : Nat} (size : n=17) :
    (∀ i : Fin n,i≠finRotate n i) ∧
    (∀ i j : Fin n,({i,finRotate n i}:Finset _)= {j,finRotate n j} → i=j) ∧
    (∀ a k : Fin n, k∈({a,finRotate n a,finRotate n (finRotate n a)}:Finset _) →
       finRotate n k∈({a,finRotate n a,finRotate n (finRotate n a)}:Finset _) → k=a ∨ k=finRotate n a) := by
  subst n; decide

theorem row_members (hn : NormalizedCover d upperRadius) (k : Fin C.count) :
    C.owner k∈(row hn k).val ∧ C.owner (C.next k)∈(row hn k).val := by
  obtain ⟨_,_,l,r,_⟩:=directed_edge_owners hn (row hn k) (row_edge hn k)
  exact ⟨l,r⟩

theorem row_inj (h17 : C.count=17) (hn : NormalizedCover d upperRadius)
    (hE : Fintype.card (OwnerFace d)=1) {k l : Fin C.count}
    (nk:k≠C.next T.start) (nl:l≠C.next T.start) (eq:row hn k=row hn l) : k=l := by
  obtain ⟨ne,edges,ear⟩:=distinct17 h17
  let f:=row hn k
  obtain ⟨ak,bk⟩:=row_members hn k
  obtain ⟨al,bl⟩:=row_members hn l
  rw [←eq] at al bl
  by_cases whole:f.val⊆unitBoundaryCells d
  · have u : ∀ a b : OwnerFace d,a=b:=Fintype.card_le_one_iff.mp hE.le
    have ef : f=E.val:=congrArg Subtype.val (u (⟨f,whole⟩:OwnerFace d) E)
    have picked (i) (a:C.owner i∈f.val) (b:C.owner (C.next i)∈f.val) : i=T.start ∨ i=C.next T.start := by
      rw [ef,T.ear] at a b
      simp only [Finset.mem_insert,Finset.mem_singleton,C.owner_injective.eq_iff,(boundary_next_eq_finRotate C)] at a b ⊢
      apply ear
      · simpa only [Finset.mem_insert,Finset.mem_singleton] using a
      · simpa only [Finset.mem_insert,Finset.mem_singleton] using b
    exact ((picked k ak bk).resolve_right nk).trans ((picked l al bl).resolve_right nl).symm
  · have x:=Classification.OuterEar.two whole ak bk (by simpa only [(boundary_next_eq_finRotate C)] using ne k)
    have y:=Classification.OuterEar.two whole al bl (by simpa only [(boundary_next_eq_finRotate C)] using ne l)
    have xy:=x.symm.trans y
    apply edges k l
    ext j
    have H:=Finset.ext_iff.mp xy (C.owner j)
    simpa only [Finset.mem_insert,Finset.mem_singleton,C.owner_injective.eq_iff,(boundary_next_eq_finRotate C)] using H

def slotOut (j : Fin 13) : Fin 17:=⟨4+j.val,by omega⟩
def idx (h17 : C.count=17) (i : Fin A.rim.size) (j : Fin 13) := rotate h17 (DiskCovering.N28.Lower.B17.FanSpan.base A i) (slotOut j)
def waived (h17 : C.count=17) (i : Fin A.rim.size) (j : Fin 13) := decide (idx A h17 i j=C.next T.start)
def paidSet (h17 : C.count=17) (i : Fin A.rim.size) := Finset.univ.filter (fun j : Fin 13=>waived A T h17 i j=false)

theorem idx_inj (h17 : C.count=17) (i : Fin A.rim.size) : Function.Injective (idx A h17 i) := by
  intro j k h
  apply Fin.ext
  have eq:=congrArg Fin.val ((rotate h17 (DiskCovering.N28.Lower.B17.FanSpan.base A i)).injective h)
  change 4+j.val=4+k.val at eq; omega

theorem unique_waived (h17 : C.count=17) (i : Fin A.rim.size) {j k : Fin 13}
    (hj:waived A T h17 i j=true) (hk:waived A T h17 i k=true) : j=k :=
  idx_inj A h17 i ((of_decide_eq_true hj).trans (of_decide_eq_true hk).symm)

private theorem middle_owners (i : Fin A.rim.size) (t : Fin (A.advance i)) {k : Fin C.count}
    (h:C.owner k∈(A.middleFace i t).val) : k=A.ownerAt hQ i t.castSucc ∨ k=A.ownerAt hQ i t.succ := by
  have inc:=A.middle_one_shell hQ i t
  have v : A.rim.vertex i∈(A.middleFace i t).val:= (Finset.mem_inter.mp (inc.symm ▸ Finset.mem_singleton_self _)).1
  have neq (t:Fin C.count) : A.rim.vertex i≠C.owner t := by
    intro e
    exact (mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)) (e.symm ▸ C.owner_boundary t)
  have K:=corner_known A _ (Classification.OuterEar.middle_directed A hQ ⟨i,t⟩) v (neq _) (neq _)
  rw [K.vertices] at h
  simpa only [Finset.mem_insert,Finset.mem_singleton,C.owner_injective.eq_iff,(neq k).symm,or_false] using h

theorem inside_indices (i : Fin A.rim.size) (span : T.advances i=4) {f : VoronoiFace d}
    (hf:f∈selected A T i) (k : Fin C.count) (hk:C.owner k∈f.val) :
    ∃ j≤4,visit (DiskCovering.N28.Lower.B17.FanSpan.base A i) j=k := by
  let a:=DiskCovering.N28.Lower.B17.FanSpan.base A i
  have word (u : Fin (A.advance i+1)) : T.ownerPrefix i u.val≤4 := by
    simpa only [span] using Classification.OuterEar.ClippedAnnulus.prefix_le T i u
  have middle (hm:f∈inside A i) : ∃ j≤4,visit a j=k := by
    obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp hm
    rcases middle_owners A i t hk with eq|eq
    · exact ⟨_,word t.castSucc,(T.owner_at i t.castSucc).symm.trans eq.symm⟩
    · exact ⟨_,word t.succ,(T.owner_at i t.succ).symm.trans eq.symm⟩
  by_cases cut:i=T.cut.1
  · rw [selected,ite_eq_left cut] at hf
    rcases Finset.mem_insert.mp hf with rfl|h
    · subst i
      let j:=T.cut.2
      have base' : visit a j.val=T.start := by
        have e:=(T.owner_at T.cut.1 j.castSucc).symm.trans T.first
        change visit (DiskCovering.N28.Lower.B17.FanSpan.base A T.cut.1) (T.ownerPrefix T.cut.1 j.val) = T.start at e
        have id : T.ownerPrefix T.cut.1 j.val = j.val := by simp [Classification.OuterEar.Reading.ownerPrefix, j]
        rw [id] at e
        exact e
      have bound:j.val+2≤4 := by
        have h:=j.isLt
        simp [Classification.OuterEar.Reading.advances] at span; omega
      rw [T.ear] at hk
      simp only [Finset.mem_insert,Finset.mem_singleton,C.owner_injective.eq_iff] at hk
      rcases hk with h|h|h
      · exact ⟨_,by omega,base'.trans h.symm⟩
      · exact ⟨j.val+1,by omega,by rw [visit_succ,base',h]⟩
      · exact ⟨j.val+2,bound,by rw [visit_succ,visit_succ,base',h]⟩
    · exact middle h
  · exact middle (by simpa [selected,cut] using hf)

theorem outside_not_inside (h17 : C.count=17) (hn : NormalizedCover d upperRadius)
    (i : Fin A.rim.size) (span:T.advances i=4) (j : Fin 13) :
    row hn (idx A h17 i j)∉selected A T i := by
  let a:=DiskCovering.N28.Lower.B17.FanSpan.base A i
  let e:=rotate h17 a
  let u:=slotOut j
  obtain ⟨p,q⟩:=row_members hn (idx A h17 i j)
  intro input
  obtain ⟨l,hl,pl⟩:=inside_indices A T i span input _ p
  obtain ⟨r,hr,pr⟩:=inside_indices A T i span input _ q
  let l':Fin 17:=⟨l,by omega⟩
  let r':Fin 17:=⟨r,by omega⟩
  have li:l'=u:=e.injective ((visit_rotate h17 a l').symm.trans pl)
  have ri:r'=u+1:=e.injective ((visit_rotate h17 a r').symm.trans (pr.trans (rotate_next h17 a u)))
  have H : ∀ u : Fin 17,4≤u.val → ¬(u.val≤4 ∧ (u+1).val≤4):=by decide
  exact H u (by dsimp [u,slotOut]; omega) ⟨li ▸ hl,ri ▸ hr⟩

end
end DiskCovering.N28.Lower.B17.FourCut
