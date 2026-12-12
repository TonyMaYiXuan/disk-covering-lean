module

public import DiskCovering.N26.Lower.B16.Caps.Count
public import DiskCovering.N26.Lower.B16.Ring.Fans
public import DiskCovering.N26.Lower.Minimality.FanRefinements

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps.Fans
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (edge)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.N26.Lower.Minimality
open Minimality.LocalStars Minimality.FullRim Minimality.OwnerCuts Minimality.BoundaryCaps26 DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Ring.Residual.B16Ring B15.Macro.Residual.B15Macro K9.Residual.B16Nine.TwoEars
open scoped Classical BigOperators
noncomputable section

private theorem offset16 {n : Nat} (hb : n=16) (i j : Fin n) (ne : i≠j) (e : inTwo i j) :
    j=finRotate n i ∨ j=finRotate n (finRotate n i) ∨ i=finRotate n j ∨ i=finRotate n (finRotate n j) := by
  subst n; revert i j; decide +kernel

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hb : D.B=16) (hR : R≤workingUpper) (hm : D.m=26)
include hb hR hm in
theorem micro_forward {z : Fin D.m} (zI : z∈interiorSites D.center) {a b : Fin D.B}
    (face : TrueFace D (D.boundary.owner a) (D.boundary.owner b) z) :
    b=D.boundary.next a ∨ b=D.boundary.next (D.boundary.next a) := by
  let B := D.boundary
  have edge := face.adjacent D
  have near := DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps.span D hR hm hb edge
  have h := offset16 hb a b (fun eq => edge.1 (congrArg B.owner eq)) near
  have rotate (i : Fin D.B) : D.boundary.next i=finRotate D.B i := (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary) i
  simp only [←rotate] at h
  rcases h with e|e|e|e
  · exact Or.inl e
  · exact Or.inr e
  · obtain ⟨f,hf,dir⟩ := face
    have ha : B.owner a∈f.val := by
      rw [hf]
      exact Finset.mem_insert_self _ _
    have hh : B.owner b∈f.val := by
      rw [hf]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have back := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed B D.normalizedCover D.rho_half b f hh (e ▸ ha)
    exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f dir (e.symm ▸ back)).elim
  · subst a
    obtain ⟨g,_,_,gg,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar.exists_faces B D.normalizedCover D.rho_half
      D.normalizedCover D.prepared.private_points (by change 4≤D.B; omega) b edge
    let s := B.next b
    let t := B.next s
    have ba := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed B D.normalizedCover D.rho_half b g
      (by rw [gg]; simp) (by rw [gg]; simp)
    have tr : B.owner t∈(positiveTriangle g).vertices := by rw [positiveTriangle_vertices,gg]; simp [t,s]
    have ne : B.owner s≠B.owner t := B.neighbor_labels_ne (by change 2≤D.B; omega) s
    have back := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover g) ba tr
      edge.1 ne.symm).2
    obtain ⟨f,hf,dir⟩ := face
    have eq := directed_edge_unique D.normalizedCover f g _ dir back
    have zz : z∈g.val := eq ▸ (show z∈f.val by rw [hf]; simp)
    rw [gg] at zz
    simp only [Finset.mem_insert,Finset.mem_singleton] at zz
    rcases zz with he|he|he <;> exact (mem_interiorSites.mp zI (he.symm ▸ B.owner_boundary _)).elim


variable (A : Frame D.center D.rho D.boundary) (full : originalBlock A.root=interiorSites D.center)
def start (s : Steps A) := A.ownerAt full s.1 s.2.castSucc
def finish (s : Steps A) := A.ownerAt full s.1 s.2.succ
def amount (s : Steps A) := Ring.Residual.B16Ring.Cuts.distance (finCongr hb (start D A full s)) (finCongr hb (finish D A full s))
def hops (i : Fin A.rim.size) := List.ofFn (fun j : Fin (A.advance i) => amount D hb A full ⟨i,j⟩)
def fan (b : Fin A.rim.size) := List.ofFn (fun i : Fin A.rim.size => hops D hb A full (rotateAt b i))

private theorem middle_spec (s : Steps A) :
    (A.middleFace s.1 s.2).val={D.boundary.owner (start D A full s),
      D.boundary.owner (finish D A full s),A.rim.vertex s.1} ∧
    (D.boundary.owner (start D A full s),D.boundary.owner (finish D A full s))∈
      directedEdges (positiveTriangle (A.middleFace s.1 s.2)) := by
  obtain ⟨i,j⟩ := s
  let P := A.star i
  let k : Fin (P.length-1) := ⟨j.val+1,by
    change j.val+1<(A.star i).length-1
    have h := j.isLt
    unfold Classification.ActualCentral.Frame.advance at h
    omega⟩
  let l := A.slot i j.castSucc
  let r := A.slot i j.succ
  have shape : (A.middleFace i j).val={A.rim.vertex i,P.vertex l,P.vertex r} := P.face_vertices k
  have head : (A.rim.vertex i,P.vertex l)∈directedEdges (positiveTriangle (A.middleFace i j)) := P.face_direction k
  have third : P.vertex r∈(positiveTriangle (A.middleFace i j)).vertices := by
    rw [positiveTriangle_vertices,shape]
    simp
  have rl : r≠l := by
    intro eq
    have h := congrArg (fun x : Fin (A.star i).length => x.val) eq
    change j.val+1+1=j.val+1 at h
    omega
  have dart := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover _)
    head third (P.vertex_ne r) (P.vertex.injective.ne rl)).1
  dsimp only [start,finish]
  rw [A.ownerAt_eq,A.ownerAt_eq]
  refine ⟨?_,dart⟩
  rw [shape]
  dsimp only [P,l,r]
  ext x
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem trueFace (s : Steps A) : TrueFace D (D.boundary.owner (start D A full s)) (D.boundary.owner (finish D A full s))
    (A.rim.vertex s.1) :=
  ⟨A.middleFace s.1 s.2,(middle_spec D A full s).1,(middle_spec D A full s).2⟩

include hb hR hm in
theorem positiveStep (s : Steps A) :
    finish D A full s=D.boundary.next (start D A full s) ∨
    finish D A full s=D.boundary.next (D.boundary.next (start D A full s)) :=
  micro_forward D hb hR hm (Ring.Residual.B16Ring.Order.site_interior D A _) (trueFace D A full s)

private theorem rotated {n : Nat} (h : n=16) (a b : Fin n) :
    (b=finRotate n a ∨ b=finRotate n (finRotate n a)) →
    Ring.Residual.B16Ring.Cuts.distance (finCongr h a) (finCongr h b)=1 ∨ Ring.Residual.B16Ring.Cuts.distance (finCongr h a) (finCongr h b)=2 := by
  subst n; revert a b; decide +kernel

private theorem at_two {n : Nat} (h : n=16) (a b : Fin n)
    (size : Ring.Residual.B16Ring.Cuts.distance (finCongr h a) (finCongr h b)=2) :
    b=finRotate n (finRotate n a) := by subst n; revert a b; decide +kernel

include hR hm in
theorem one_two (s : Steps A) : amount D hb A full s=1 ∨ amount D hb A full s=2 := by
  apply rotated
  simpa only [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] using positiveStep D hb hR hm A full s

def jumps := Finset.univ.filter (fun s : Steps A => amount D hb A full s=2)

theorem earStart (s : Steps A) (h : s∈jumps D hb A full) :
    start D A full s∈earStarts D.boundary := by
  have e := (trueFace D A full s).adjacent D
  have two := at_two hb (start D A full s) (finish D A full s) (Finset.mem_filter.mp h).2
  simp only [←(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] at two
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,two ▸ e.symm⟩

private theorem start_inj (s t : Steps A) (hs : s∈jumps D hb A full) (ht : t∈jumps D hb A full)
    (same : start D A full s=start D A full t) : s=t := by
  have b := at_two hb (start D A full s) (finish D A full s) (Finset.mem_filter.mp hs).2
  have c := at_two hb (start D A full t) (finish D A full t) (Finset.mem_filter.mp ht).2
  have eq : finish D A full s=finish D A full t := by rw [b,c,same]
  have dart (z : Steps A) := (middle_spec D A full z).2
  apply A.middle_injective full
  exact directed_edge_unique D.normalizedCover _ _ _ (dart s) (by simpa only [same,eq] using dart t)

include hR hm in
theorem jump_count : (jumps D hb A full).card≤2 ∧ (jumps D hb A full).card≤Fintype.card (OwnerFace D.center) := by
  let J := jumps D hb A full
  let tag := fun s : ↥J => start D A full s.val
  have hash : Function.Injective tag := fun s t eq => Subtype.ext (start_inj D hb A full _ _ s.prop t.prop eq)
  have incl := Finset.card_le_card (show J.image (start D A full) ⊆ earStarts D.boundary by
    intro a h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
    exact earStart D hb A full s hs)
  rw [Finset.card_image_of_injOn (fun s hs t ht e => start_inj D hb A full s t hs ht e)] at incl
  let ear (s : ↥J) := (actualEar D hb (earStart D hb A full s.val s.prop)).some
  let code (s : ↥J) : OwnerFace D.center := ⟨(ear s).front,front_pure D (ear s)⟩
  have inj : Function.Injective code := by
    intro s t eq
    apply hash
    have fronts := congrArg (fun v : OwnerFace D.center => marks D v.val) eq
    change marks D (ear s).front=marks D (ear t).front at fronts
    rw [front_marks,front_marks] at fronts
    exact (local_order hb _ _).2.2.2.2.2 fronts
  exact ⟨incl.trans (DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps.bounds D hR hm hb).1,
    by simpa only [J,Fintype.card_coe] using Fintype.card_le_of_injective code inj⟩

private theorem iterate_distance (a b : Fin 16) : (finRotate 16)^[Ring.Residual.B16Ring.Cuts.distance a b] a=b := by
  revert a b; decide +kernel

theorem advance_address (i : Fin A.rim.size) (j : Nat) (h : j≤A.advance i) :
    finCongr hb (A.ownerAt full i ⟨j,by omega⟩)=
      (finRotate 16)^[advanceBefore (hops D hb A full i) j] (Ring.Residual.B16Ring.Order.mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) := by
  induction j with
  | zero =>
    have zero : (⟨0,by omega⟩ : Fin (A.advance i+1))=0 := Fin.ext (by simp)
    rw [zero,advanceBefore,Function.iterate_zero,Function.id_def,Ring.Residual.B16Ring.Order.mark]
    exact congrArg (finCongr hb) (A.ownerAt_first full i)
  | succ j ih =>
    let a : Fin (A.advance i) := ⟨j,by omega⟩
    have prev := ih (by omega)
    have eq := iterate_distance (finCongr hb (A.ownerAt full i a.castSucc)) (finCongr hb (A.ownerAt full i a.succ))
    change (finRotate 16)^[amount D hb A full ⟨i,a⟩] (finCongr hb (A.ownerAt full i a.castSucc))=_ at eq
    have entry : ((hops D hb A full i)[j]?).getD 0=amount D hb A full ⟨i,a⟩ := by
      simp only [hops,List.getElem?_ofFn,dite_eq_left a.isLt,Option.getD_some,a]
    rw [advanceBefore,entry,Nat.add_comm (advanceBefore (hops D hb A full i) j),
      Function.iterate_add_apply]
    have past : finCongr hb (A.ownerAt full i a.castSucc)=_ := prev
    rw [←past]
    exact eq.symm

theorem pref_sum (xs : List Nat) : advanceBefore xs xs.length=xs.sum := by
  have eq (n : Nat) : advanceBefore xs n=∑ j∈Finset.range n,(xs[j]?).getD 0 := by
    induction n with
    | zero => simp [advanceBefore]
    | succ n ih => simp [advanceBefore,ih,Finset.sum_range_succ]
  rw [eq]
  have sum := Fin.sum_univ_eq_sum_range (fun j => (xs[j]?).getD 0) xs.length
  rw [←sum]
  calc
    _ = ∑ j : Fin xs.length, xs[j.val] := by apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
    _ = (List.ofFn (fun j : Fin xs.length => xs[j.val])).sum := by rw [List.sum_ofFn]
    _ = xs.sum := congrArg List.sum List.ofFn_getElem

theorem below (i : Fin A.rim.size) : Ring.Residual.B16Ring.Winding.step D A hb i≤(hops D hb A full i).sum := by
  let a := Ring.Residual.B16Ring.Order.mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)
  let t := (hops D hb A full i).sum
  have p := advance_address D hb A full i (A.advance i) le_rfl
  have len : (hops D hb A full i).length=A.advance i := by simp [hops]
  have nsum : advanceBefore (hops D hb A full i) (A.advance i)=(hops D hb A full i).sum := by rw [←len,pref_sum]
  rw [nsum] at p
  have endPt : Ring.Residual.B16Ring.Order.mark D hb A i=(finRotate 16)^[t] a := by
    change finCongr hb (A.ownerAt full i (Fin.last (A.advance i)))=_ at p
    rw [A.ownerAt_last] at p
    exact p
  change Ring.Residual.B16Ring.Cuts.distance a (Ring.Residual.B16Ring.Order.mark D hb A i)≤t
  rw [endPt]
  simp only [Ring.Residual.B16Ring.Cuts.distance,finRotate_iterate_val]
  have val := a.isLt
  omega

include hR hm in
theorem sum_eq (i : Fin A.rim.size) : (hops D hb A full i).sum=Ring.Residual.B16Ring.Winding.step D A hb i := by
  let wt := fun s : Steps A => amount D hb A full s
  let J := jumps D hb A full
  have each (s : Steps A) : wt s = 1+(if wt s=2 then 1 else 0) := by
    rcases one_two D hb hR hm A full s with h|h <;> simp [wt,h]
  have all : (∑ k,(hops D hb A full k).sum)=Fintype.card (Steps A)+J.card := by
    simp only [hops,List.sum_ofFn]
    rw [←Fintype.sum_sigma (fun s : Steps A => wt s)]
    calc
      (∑ s : Steps A,wt s) = ∑ s : Steps A,(1+(if wt s=2 then 1 else 0)) :=
        Finset.sum_congr rfl (fun s _ => each s)
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        mul_one,←Finset.card_filter,J,jumps,wt,Nat.cast_id]
  have card := A.advance_sum full
  change (∑ k,A.advance k)+Fintype.card (OwnerFace D.center)=D.B at card
  have slot : Fintype.card (Steps A)=∑ k,A.advance k := by simp [Steps,Fintype.card_sigma]
  have upper : (∑ k,(hops D hb A full k).sum)≤16 := by
    rw [all,slot]
    have bound : J.card≤Fintype.card (OwnerFace D.center) :=
      (jump_count D hb hR hm A full).2
    omega
  have wind := Ring.Residual.B16Ring.Winding.wind_all D A hb hR hm
  apply le_antisymm _ (below D hb A full i)
  by_contra! large
  have strict := Finset.sum_lt_sum (s:=Finset.univ) (fun k _ => below D hb A full k)
    ⟨i,Finset.mem_univ _,large⟩
  omega

include hR hm in
theorem fan_sums (cut : Fin A.rim.size) : (fan D hb A full cut).map List.sum=word D A hb cut := by
  simp only [fan,Ring.Residual.B16Ring.word,B15.Macro.Residual.B15Macro.supportWord,List.map_ofFn]
  congr 1
  funext j
  exact sum_eq D hb hR hm A full (rotateAt cut j)

def refinements (w : List Nat) : List (List (List Nat)) :=
  (Minimality.FanRefinements.products w).filter fun v => decide (Minimality.FanRefinements.capCount v≤2)

theorem fan_cap_count (cut : Fin A.rim.size) :
    Minimality.FanRefinements.capCount (fan D hb A full cut)=(jumps D hb A full).card := by
  let score := fun i : Fin A.rim.size =>
    ∑ j : Fin (A.advance i), if amount D hb A full ⟨i,j⟩=2 then 1 else 0
  have e : Minimality.FanRefinements.capCount (fan D hb A full cut)=∑ i : Fin A.rim.size, score (rotateAt cut i) := by
    simp only [Minimality.FanRefinements.capCount,fan,hops,List.map_ofFn,List.sum_ofFn,Minimality.FanRefinements.flags,
      score,Function.comp_apply]
  have reindex : (∑ i,score (rotateAt cut i))=∑ i,score i :=
    (Equiv.ofBijective (rotateAt cut) (rotateAt_bijective cut)).sum_comp score
  rw [e,reindex,jumps,Finset.card_filter]
  exact (Fintype.sum_sigma (fun s : Steps A => if amount D hb A full s=2 then 1 else 0)).symm

theorem cap_count_le_ears (cut : Fin A.rim.size) :
    Minimality.FanRefinements.capCount (fan D hb A full cut)≤(earStarts D.boundary).card := by
  rw [fan_cap_count D hb A full cut]
  have incl := Finset.card_le_card (show (jumps D hb A full).image (start D A full) ⊆ earStarts D.boundary by
    intro a h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
    exact earStart D hb A full s hs)
  rw [Finset.card_image_of_injOn (fun s hs t ht e => start_inj D hb A full s t hs ht e)] at incl
  exact incl

include hR hm in
theorem in_domain (cut : Fin A.rim.size) : fan D hb A full cut ∈ refinements (word D A hb cut) := by
  let f := fan D hb A full cut
  have ok (t : List Nat) (ht : t∈f) (z : Nat) (hz : z∈t) : z=1 ∨ z=2 := by
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp ht
    subst t
    obtain ⟨j,eq⟩ := List.mem_ofFn.mp hz
    exact eq ▸ one_two D hb hR hm A full ⟨rotateAt cut i,j⟩
  have budget := fan_cap_count D hb A full cut
  have mac : f.map List.sum=word D A hb cut := fan_sums D hb hR hm A full cut
  exact List.mem_filter.mpr ⟨mac ▸ Minimality.FanRefinements.complete_product f ok,
    decide_eq_true (by rw [budget]; exact (jump_count D hb hR hm A full).1)⟩

end
end DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps.Fans
