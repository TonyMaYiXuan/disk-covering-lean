module

public import DiskCovering.N30.Lower.B15.HighCore.Arrangement
public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Exit

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighCore
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open HighDeep.NeighborWord
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (whole : originalBlock M.root=interiorSites M.diagram.center)
variable (X : Frame M.diagram) {m : Mode} {tip : Fin 11} (H : Arrangement X m tip)

include whole H in
theorem shared_shell (i j : Fin 11) (adj : Layout.ss m tip i j=true) :
    Layout.count m tip i j+shared (mask X i) (mask X j)=Layout.endCount i j := by
  have h:=split_thirds M whole X (Finset.mem_filter.mp (X.shallow i)).1 (Finset.mem_filter.mp (X.shallow j)).1
    ((Arrangement.shell X H i j).mpr adj)
  simpa only [third,Arrangement.shell X H,shell_deep X,mapped_rim X,Layout.count,shared,Layout.endCount,Bool.and_eq_true] using h

include whole H in
theorem shared_spoke (i : Fin 11) (d : Fin 4) (adj : bit (mask X i) d=true) :
    (Finset.univ.filter (fun j=>Layout.ss m tip i j=true ∧ bit (mask X j) d=true)).card+
      neighborsIn m (mask X i) d = 2 := by
  have h:=split_thirds M whole X (Finset.mem_sdiff.mp (X.low d)).1 (Finset.mem_filter.mp (X.shallow i)).1
    ((deep_shell X d i).mpr adj)
  simpa only [third,Arrangement.shell X H,H.deep_graph,shell_deep X,deep_shell X,deep_not_rim X,ite_false,
    neighborsIn,Bool.and_eq_true,and_comm] using h

include whole H in
theorem shared_deep (d e : Fin 4) (adj : dd m d e=true) :
    (Finset.univ.filter (fun i=>bit (mask X i) d && bit (mask X i) e)).card+commonDD m d e=2 := by
  have h:=split_thirds M whole X (Finset.mem_sdiff.mp (X.low d)).1 (Finset.mem_sdiff.mp (X.low e)).1
    ((H.deep_graph d e).mpr adj)
  simpa only [third,deep_shell X,H.deep_graph,deep_not_rim X,ite_false,commonDD,Bool.and_eq_true] using h

include H in
theorem shared_degree (d : Fin 4) : (neighbors M.diagram.center (X.deep d)).card=
    (Finset.univ.filter (fun i=>bit (mask X i) d=true)).card+degree m d := by
  simpa only [degree,deep_shell X,H.deep_graph] using full_degree X d

private theorem zero_on {a b : Mask} (paid : shared a b=0) (d : Fin 4) (onA : bit a d=true) : bit b d=false := by
  by_contra! yes
  have hd : d∈Finset.univ.filter (fun k=>bit a k && bit b k):=Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by simp [onA,show bit b d=true by simpa using yes]⟩
  have nz:=Finset.card_pos.mpr ⟨d,hd⟩
  change 0<shared a b at nz
  omega

include whole H in
/-- The common diagonal 02 of the diamond already has its two original
DDD faces. An ear tip therefore cannot carry a closed three-deep link. -/
theorem tip_empty (ear : m=.ear) (d : Fin 4) : bit (mask X tip) d=false := by
  subst m
  have diag : dd .ear 0 2=true:=by decide +kernel
  have both : commonDD .ear 0 2=2:=by decide +kernel
  have count:=shared_deep M whole X H 0 2 diag
  rw [both] at count
  have avoid : ¬(bit (mask X tip) 0=true ∧ bit (mask X tip) 2=true):=by
    rintro ⟨a,b⟩
    have mem : tip∈Finset.univ.filter (fun i=>bit (mask X i) 0 && bit (mask X i) 2):=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [a,b]⟩
    have h:=Finset.card_pos.mpr ⟨_,mem⟩
    omega
  refine Layout.no_tip_mask _ avoid ?_ d
  intro i hi
  have dead : Finset.univ.filter (fun j=>Layout.ss .ear tip tip j=true ∧ bit (mask X j) i=true)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨touch,onB⟩:=(Finset.mem_filter.mp hj).2
    have h:=shared_shell M whole X H tip j touch
    rw [Layout.tip_ports tip j touch] at h
    have off:=zero_on (show shared (mask X tip) (mask X j)=0 by omega) i hi
    simp [off] at onB
  have h:=shared_spoke M whole X H tip i hi
  simpa only [dead,Finset.card_empty,zero_add] using h

variable {M} in
def word (m : Mode) (tip : Fin 11) : Word m := fun i=>mask X (Layout.keep m tip i)

include whole H in
theorem actual_word : Valid m (word X m tip) where
  common i := by
    have r:=Layout.neighbors m tip i
    have c:=shared_shell M whole X H _ _ r.2.1
    change shared (mask X (Layout.keep m tip i)) (mask X (Layout.keep m tip (Layout.next m i)))=1
    have eqn:=r.2.2.1
    omega
  star i := by
    intro d h
    have c:=shared_spoke M whole X H (Layout.keep m tip i) d h
    let p (j : Fin 11):=bit (mask X j) d=true
    have remove (e : m=.ear) : ¬p tip:=by dsimp only [p]; rw [tip_empty M whole X H e];decide
    have split:=Layout.sum_ports m tip p remove i
    rw [split] at c
    change neighborsIn m _ d+(_ : Bool).toNat+(_ : Bool).toNat=2
    have idem (b : Bool) : (if b=true then 1 else 0 : ℕ)=b.toNat:=by cases b <;> decide
    simp only [p,idem] at c
    change neighborsIn m (mask X (Layout.keep m tip i)) d+(bit (mask X (Layout.keep m tip (Layout.prev m i))) d).toNat+
      (bit (mask X (Layout.keep m tip (Layout.next m i))) d).toNat=2
    omega
  edge d e h := by
    let p (j : Fin 11):=(bit (mask X j) d && bit (mask X j) e)=true
    have remove (ear : m=.ear) : ¬p tip:=by simp [p,tip_empty M whole X H ear d]
    have c:=shared_deep M whole X H d e h
    change (Finset.univ.filter p).card+_=2 at c
    rw [Layout.reduce_count m tip p remove] at c
    exact c
  degrees d := by
    let p (j : Fin 11):=bit (mask X j) d=true
    have remove (ear : m=.ear) : ¬p tip:=by simp [p,tip_empty M whole X H ear d]
    have c:=shared_degree M X H d
    change _=(Finset.univ.filter p).card+_ at c
    rw [Layout.reduce_count m tip p remove,add_comm] at c
    have h:=H.full_degree d
    rw [c] at h
    have h:=H.full_degree d
    rw [c] at h
    constructor
    · refine le_trans h.1 (Nat.add_le_add_left (Finset.card_le_card ?_) _)
      intro i hi;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [p,word] using (Finset.mem_filter.mp hi).2⟩
    · refine le_trans (Nat.add_le_add_left (Finset.card_le_card ?_) _) h.2
      intro i hi;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [p,word] using (Finset.mem_filter.mp hi).2⟩

end
end DiskCovering.N30.Lower.B15.HighCore
