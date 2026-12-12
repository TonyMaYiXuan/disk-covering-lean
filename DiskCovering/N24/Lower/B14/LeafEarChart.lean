module

public import DiskCovering.N24.Lower.B14.LeafEarMesh

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafLive
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.LeafArc DiskCovering.N24.Lower.B14.LeafEarFrame DiskCovering.N24.Lower.B14.LeafLayouts DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N24.Lower.B14.OwnerFan DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D} (P : Placement D C)

structure ChartSpans (T : DiskCovering.N24.Lower.B14.AnnularPacket.Ticket) (hk : C.rim.size=8) (mid : ℕ) : Prop where
  lo : 0<mid
  hi : mid<14
  length : T.word.length=8
  bounded : ∀ x∈T.word,1≤x ∧ x≤3
  total : T.word.sum=14
  guards : ∀ j : Fin 8,before T.word j.val≠mid
  begins : ∀ j : Fin 8,beginAt P (P.S (j.cast hk.symm))=live P mid (shrink mid (before T.word j.val))
  counts : ∀ (j : Fin 8) (n : ℕ),n≤3 →
    endAt P (P.S (j.cast hk.symm))=live P mid (shrink mid (before T.word j.val)+n) → count T.word mid j.val=n

theorem chart_spans {T : DiskCovering.N24.Lower.B14.AnnularPacket.Ticket} (ch : Chart T P) (hk : C.rim.size=8)
    (hb : D.B=14) {e : Fin D.B} (ear : Ear D e) (total : (∑ s,span D C s)=14)
    (size : ∀ s, 0<span D C s ∧ span D C s≤3) :
    ChartSpans P T hk (P.O.symm (D.boundary.next e)).val := by
  let mid:=(P.O.symm (D.boundary.next e)).val
  let sh : Fin 8 ≃ Fin C.rim.size := (finCongr hk.symm).trans P.S
  have hi : mid<14 := (P.O.symm _).isLt
  have mark : P.O (ringLabel mid)=D.boundary.next e := by
    have e' : ringLabel mid=P.O.symm (D.boundary.next e) := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [e',Equiv.apply_symm_apply]
  let W:=T.word
  have len : W.length=8 := by simp [W,AnnularPacket.Ticket.word,ch.size_eq,hk]
  have val (j : Fin 8) : W.getD j.val 0=span D C (sh j) := ch.width_eq (j.cast hk.symm)
  have asList : W=List.ofFn (fun j : Fin 8=>span D C (sh j)) := by
    apply List.ext_getElem
    · simpa using len
    · intro i x y
      let j : Fin 8:=⟨i,by omega⟩
      have V:=val j
      rw [List.getElem_ofFn]
      change W[i] = span D C (sh j)
      change W.getD i 0 = _ at V
      rwa [List.getD_eq_getElem?_getD,getElem?_pos W i x,Option.getD_some] at V
  have sum : W.sum=14 := by rw [asList,Fin.sum_ofFn,Equiv.sum_comp];exact total
  have bounded : ∀ x∈W,1≤x ∧ x≤3 := by
    rw [asList];intro x mem
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem
    exact size _
  have maxB (j : ℕ) : before W j≤14 := by
    have sumAll:=congrArg List.sum (List.take_append_drop j W)
    rw [List.sum_append,sum] at sumAll
    change (W.take j).sum≤14
    omega
  have support (v : Fin C.rim.size) :
      beginAt P v≠D.boundary.next e ∧ endAt P v≠D.boundary.next e := by
    cases h : P.rev <;> simp only [beginAt,endAt,h,Bool.false_eq_true,ite_false,ite_true]
    all_goals exact ⟨active_guard hb ear _,active_guard hb ear _⟩
  have vacant (j : Fin 8) : before W j.val≠mid ∧ before W (j.val+1)≠mid := by
    obtain ⟨A,B⟩:=chart_ends P ch hk j
    have x:=support (sh j)
    exact ⟨fun eq=>x.1 (A.trans (by rw [show before T.word j.val=mid from eq,mark])),
      fun eq=>x.2 (B.trans (by rw [show before T.word (j.val+1)=mid from eq,mark]))⟩
  have lo : 0<mid := by have z:=(vacant 0).1;change 0≠mid at z;omega
  refine ⟨lo,hi,len,bounded,sum,(fun j=>(vacant j).1),?_,?_⟩
  · intro j
    exact (chart_ends P ch hk j).1.trans (contract P mid _ lo hi (maxB _) (vacant j).1).symm
  · intro j n small pin
    let x:=before W j.val
    let y:=before W (j.val+1)
    have E : endAt P (sh j)=live P mid (shrink mid y) :=
      (chart_ends P ch hk j).2.trans (contract P mid _ lo hi (maxB _) (vacant j).2).symm
    have inj:=live_inj_mod P lo hi (E.symm.trans pin)
    have succ : y=x+W.getD j.val 0 := prefix_cons W j.val (by rw [len];exact j.isLt)
    have lim := size (sh j)
    have V:=val j
    have ux:=maxB j.val
    have uy:=maxB (j.val+1)
    have ax:= (vacant j).1
    have ay:= (vacant j).2
    change shrink mid y%13=(shrink mid x+n)%13 at inj
    change shrink mid y-shrink mid x=n
    change x≤14 at ux;change y≤14 at uy;change x≠mid at ax;change y≠mid at ay
    dsimp [shrink] at inj ⊢
    split_ifs at * <;> omega

end
end DiskCovering.N24.Lower.B14.LeafLive
