module

public import DiskCovering.N28.Lower.B18.K8.Reduction

@[expose] public section

namespace DiskCovering.N28.Lower.B18.K8.EightShell.Core
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiStarBudget
open B16.LowDegree.DeepPayment (patch)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

def site (h8 : A.rim.size=8) (i : Fin 8):=A.rim.vertex (Fin.cast h8.symm i)
def face (h8 : A.rim.size=8) (i : Fin 8):=A.rim.insideFace (Fin.cast h8.symm i)
theorem injective (h8 : A.rim.size=8) : Function.Injective (site A h8) :=
  A.rim.vertex.injective.comp (finCongr h8.symm).injective

private theorem shell (h8 : A.rim.size=8) (i : Fin 8) : site A h8 i∈shellSites d :=
  (Finset.mem_inter.mp (A.rim.vertex_mem _)).2
private theorem skip (h8 : A.rim.size=8) (i : Fin 8) {x : Fin 28} (hx : x∈deepSites d) : site A h8 i≠x :=
  fun e=>(Finset.mem_sdiff.mp hx).2 (e ▸ shell A h8 i)

private theorem ends (h8 : A.rim.size=8) (i : Fin 8) :
    site A h8 i∈(face A h8 i).val ∧ site A h8 (i+1)∈(face A h8 i).val :=by
  obtain ⟨_,_,a,b,_⟩:=directed_edge_owners A.diagram.normalized (face A h8 i) (A.rim.inside_edge (Fin.cast h8.symm i))
  have next : finRotate A.rim.size (Fin.cast h8.symm i)=Fin.cast h8.symm (i+1) :=by
    apply Fin.ext; simp [Fin.val_add,h8]
  exact ⟨a,by simpa only [site,next] using b⟩

structure Split (h8 : A.rim.size=8) (x y : Fin 28) where
  start : Fin 8
  side : ∀ i : Fin 8,(face A h8 (start+i)).val=
    {site A h8 (start+i),site A h8 (start+i+1),if i.val<4 then x else y}
  port0 : ∃ f : VoronoiFace d,f.val={site A h8 start,x,y}
  port4 : ∃ f : VoronoiFace d,f.val={site A h8 (start+4),x,y}

/-- The ten actual central faces consist of eight rim-edge faces and
the two DDS faces. Exactly four consecutive rim edges meet each deep
site. Their transitions recover both DDS shell labels. -/
theorem split (h18 : C.count=18) (h8 : A.rim.size=8) (ho : IsEmpty (OwnerFace d))
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    {x y : Fin 28} (hx : x∈deepSites d) (hy : y∈deepSites d) (ne : x≠y) : Nonempty (Split A h8 x y) :=by
  have deg:=(DiskCovering.N28.Lower.B18.K8.EightShell.Price.original A h18 h8 ho hu hn hp).2.2.2
  obtain ⟨adj,dx,dy,both,covers⟩:=double_star A h18 h8 hx hy ne (deg x hx) (deg y hy)
  let s:=site A h8
  let F:=face A h8
  let w (i : Fin 8):=decide (x∈(F i).val)
  let z (i : Fin 8):=if w i then x else y
  have ia:=injective A h8
  have neS (i : Fin 8) : s i≠s (i+1):=ia.ne (by revert i; decide)
  have deepOff (i : Fin 8) : s i≠x ∧ s i≠y:=⟨skip A h8 i hx,skip A h8 i hy⟩
  have off (i j : Fin 8) : s i≠z j :=by
    unfold z
    split
    · exact (deepOff i).1
    · exact (deepOff i).2
  have fp (i : Fin 8) : F i∈patch A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,A.rim.inside_subset _⟩
  have val (i : Fin 8) : (F i).val={s i,s (i+1),z i} :=by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      obtain ⟨l,r⟩:=ends A h8 i
      refine ⟨l,r,?_⟩
      rcases covers _ (fp i) with ex|ey
      · simp [w,z,ex]
      · by_cases ex : x∈(F i).val <;> simp [z,w,ex,ey]
    · rw [(F i).card]
      simp [neS,off]
  obtain ⟨x',y',n',eq',_⟩:=DiskCovering.N28.Lower.B18.K8.EightDeepPair.deep_edge A h18 hu.le h8
  have count : (deepSites d).card=2 := by rw [eq']; simp [n']
  have all : deepSites d={x,y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
    · rw [count,Finset.card_pair ne]
  obtain ⟨a,hcol⟩ := DiskCovering.N28.Lower.B18.K8.EightDeepPair.six_rim_arc A h18 hu.le h8 ne all dx
  have col (j : Fin 8) : w (a+j)=decide (j.val<4) := by
    exact decide_eq_decide.mpr (hcol j)
  let changeAt:=Finset.univ.filter (fun i : Fin 8=>w (i-1)≠w i)
  have corner (i : Fin 8) (hi : i∈changeAt) : ∃ f:VoronoiFace d,f.val={s i,x,y} :=by
    have inc (j t : Fin 8) (v : t=j ∨ t=j+1) : VoronoiAdjacent d (s t) (z j) :=by
      apply in_face A (F j) _ _ (off t j)
      · rw [val]; rcases v with rfl|rfl <;> simp
      · rw [val]; simp
    have a:=inc (i-1) i (Or.inr (sub_add_cancel i 1).symm)
    have b:=inc i i (Or.inl rfl)
    have change:=(Finset.mem_filter.mp hi).2
    cases l : w (i-1) <;> cases r : w i <;> simp [l,r] at change <;>
      simp only [z,l,r,Bool.false_eq_true,ite_false,ite_true] at a b
    · exact Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face A.diagram.normalized hp b adj a.symm
    · exact Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face A.diagram.normalized hp a adj b.symm
  have mem (j : Fin 8) (h : decide ((j-1).val<4)≠decide (j.val<4)) : a+j∈changeAt:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [sub_eq_add_neg,add_assoc,←sub_eq_add_neg,col,col]
    exact h
  exact ⟨⟨a,fun i=>by
    rw [val]
    change {s (a+i),s (a+i+1),if w (a+i) then x else y} = _
    rw [col]
    by_cases hi : i.val < 4 <;> simp [hi,s],
    by simpa only [add_zero] using corner (a+0) (mem 0 (by decide)),
    corner (a+4) (mem 4 (by decide))⟩⟩

end
end DiskCovering.N28.Lower.B18.K8.EightShell.Core
