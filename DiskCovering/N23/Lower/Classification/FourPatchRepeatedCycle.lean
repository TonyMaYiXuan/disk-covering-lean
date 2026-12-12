module

public import DiskCovering.N23.Lower.Classification.R1ZeroRootNeighbor
public import DiskCovering.N23.Lower.Classification.R1FourPatchPortExclusion
public import DiskCovering.N23.Lower.Classification.FiveRootTwoNormalCycle

@[expose] public section

/-! The original four-patch root cycle, based at a specified true zero
fan. Rotation and reflection put its two original mate ports between
faces 3 and 0. The two rim edges remain `previous i` and `i`; equality
of their physical owner arcs is proved from the zero fan, not imposed
as an equality between free scalar variables. All eight original ports
and both ports of each original short patch are retained.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.FiniteComplex.FiniteCyclicList DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

structure FourPatchRepeatedCycle (hz : ShellNeighbors D S)
    (i : Fin D.centralBoundary.size) where
  face : Fin 4 ≃ Face D S
  adjacent : ∀ j,(spokeSystem D S).graph.Adj (face j) (face (finRotate 4 j))
  patch_all : ∀ j,¬normal D S (face j)
  zero_fan : D.fanLength i=0
  zeroPort : Port D S
  zero_left_face : zeroPort.1=face 3
  zero_right_face : (mate D S zeroPort).1=face 0
  zero_left_edge : portEdge D S hz zeroPort.1 zeroPort.2=previous D.centralBoundary i
  zero_right_edge :
    portEdge D S hz (mate D S zeroPort).1 (mate D S zeroPort).2=i

namespace FourPatchRepeatedCycle

private def shift (s : Fin 4) : Fin 4≃Fin 4 where
  toFun j:=⟨(s.val+j.val)%4,Nat.mod_lt _ (by decide)⟩
  invFun j:=⟨(j.val+4-s.val)%4,Nat.mod_lt _ (by decide)⟩
  left_inv:=by
    intro j
    apply Fin.ext
    change ((s.val+j.val)%4+4-s.val)%4=j.val
    have hs:=s.isLt
    have hj:=j.isLt
    omega
  right_inv:=by
    intro j
    apply Fin.ext
    change (s.val+(j.val+4-s.val)%4)%4=j.val
    have hs:=s.isLt
    have hj:=j.isLt
    omega

private theorem shift_zero (s : Fin 4) : shift s 0=s := by
  apply Fin.ext
  change (s.val+0)%4=s.val
  simpa only [Nat.add_zero] using Nat.mod_eq_of_lt s.isLt

private theorem shift_next (s j : Fin 4) :
    shift s (finRotate 4 j)=finRotate 4 (shift s j) := by
  fin_cases s <;> fin_cases j <;> decide

private theorem shift_one (s : Fin 4) : shift s 1=finRotate 4 s := by
  have h:=shift_next s 0
  simpa only [show finRotate 4 0=(1 : Fin 4) from by decide,shift_zero] using h

private theorem shift_three (s : Fin 4) : shift s 3=(finRotate 4).symm s := by
  apply (finRotate 4).injective
  rw [Equiv.apply_symm_apply]
  have h:=shift_next s 3
  simpa only [show finRotate 4 3=(0 : Fin 4) from by decide,shift_zero] using h.symm

private def reverse : Fin 4≃Fin 4:=Equiv.ofBijective ![0,3,2,1] (by
  have hinj : Function.Injective (![0,3,2,1] : Fin 4→Fin 4) := by
    intro j k he
    fin_cases j <;> fin_cases k <;> norm_num at he <;> rfl
  exact ⟨hinj,Finite.surjective_of_injective hinj⟩)

private theorem reverse_zero : reverse 0=0:=by decide
private theorem reverse_three : reverse 3=1:=by decide
private theorem reverse_next (j : Fin 4) :
    finRotate 4 (reverse (finRotate 4 j))=reverse j := by
  fin_cases j <;> decide

end FourPatchRepeatedCycle

open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.FourPatchRepeatedCycle

/-- Produced from the actual star and the specified physical zero.
The all-patch assertion follows from the original eight-charge count.
Only the order of the four original faces is changed.
-/
theorem fourPatchRepeatedCycle_exists (hz : ShellNeighbors D S)
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hp : Fintype.card (PatchFace D S)=4)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) :
    Nonempty (FourPatchRepeatedCycle D S hz i) := by
  have hc:=r1_charge_count_eq_eight D S hB hs hd hq
  have hn : Fintype.card (NormalFace D S)=0 := by
    have h:=charge_card D S
    omega
  have hpatch (f : Face D S) : ¬normal D S f := by
    intro hf
    have hpos:=Finset.card_pos.mpr
      (show (Finset.univ : Finset (NormalFace D S)).Nonempty from
        ⟨⟨f,hf⟩,Finset.mem_univ _⟩)
    have hbad : (0 : ℕ)<0 := by
      simpa only [Finset.card_univ,hn] using hpos
    omega
  have hF : Fintype.card (Face D S)=4 := by
    have h:=Fintype.card_congr (faceSplit D S)
    simp only [Fintype.card_sum,hn,hp] at h
    omega
  obtain ⟨p,q,_,_,_,hm,hleft,hright⟩:=
    r1_zero_fan_root_ports D S hz hB hs hd hq i hi
  have hadj : (spokeSystem D S).graph.Adj p.1 q.1 := by
    apply (spokeSystem_adj D S _ _).mpr
    refine ⟨p.2,?_⟩
    change (mate D S p).1=q.1
    rw [hm]
  obtain ⟨xs,hnd,hlen,hfull,hedges⟩:=
    (spokeSystem D S).ordered_faces (spokeSystem_connected D S)
  obtain ⟨C⟩:=enumeration_of_list (spokeSystem D S).graph xs hnd hlen hfull hedges
  rcases C with ⟨n,_,v,hv,he⟩
  have hcard:=Fintype.card_congr (Equiv.ofBijective v hv)
  simp only [Fintype.card_fin,hF] at hcard
  subst n
  let e₀ : Fin 4≃Face D S:=Equiv.ofBijective v hv
  let e (s : Fin 4) : Fin 4≃Face D S:=(shift s).trans e₀
  have he_adj (s j : Fin 4) :
      (spokeSystem D S).graph.Adj (e s j) (e s (finRotate 4 j)) := by
    change (spokeSystem D S).graph.Adj (v (shift s j)) (v (shift s (finRotate 4 j)))
    rw [shift_next]
    exact (he _ _).mpr ⟨shift s j,rfl⟩
  have make (r : Fin 4≃Face D S) (hr0 : r 0=q.1) (hr3 : r 3=p.1)
      (hradj : ∀ j,(spokeSystem D S).graph.Adj (r j) (r (finRotate 4 j))) :
      Nonempty (FourPatchRepeatedCycle D S hz i) := by
    refine ⟨⟨r,hradj,(fun j=>hpatch (r j)),hi,p,hr3.symm,?_,hleft,?_⟩⟩
    · rw [hm]
      exact hr0.symm
    · simpa only [hm] using hright
  obtain ⟨k,hk⟩:=(he p.1 q.1).mp hadj
  rcases Sym2.eq_iff.mp hk with ⟨hk0,hk1⟩|⟨hk0,hk1⟩
  · apply make (e (finRotate 4 k))
    · simp only [e,Equiv.trans_apply,shift_zero]
      exact hk1
    · simp only [e,Equiv.trans_apply,shift_three,Equiv.symm_apply_apply]
      exact hk0
    · exact he_adj (finRotate 4 k)
  · apply make (reverse.trans (e k))
    · simp only [Equiv.trans_apply,reverse_zero,e,shift_zero]
      exact hk0
    · simp only [Equiv.trans_apply,reverse_three,e,shift_one]
      exact hk1
    · intro j
      have h:=(he_adj k (reverse (finRotate 4 j))).symm
      rw [reverse_next] at h
      exact h

namespace FourPatchRepeatedCycle
variable {D S} {hz : ShellNeighbors D S} {i : Fin D.centralBoundary.size}
  (C : FourPatchRepeatedCycle D S hz i)

include C in
theorem normal_card : Fintype.card (NormalFace D S)=0 := by
  have he : (Finset.univ : Finset (NormalFace D S))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f _
    have h:=C.patch_all (C.face.symm f.val)
    rw [Equiv.apply_symm_apply] at h
    exact h f.property
  simpa only [Finset.card_univ,Finset.card_empty] using congrArg Finset.card he

theorem incoming_adjacent (j : Fin 4) :
    (spokeSystem D S).graph.Adj (C.face j) (C.face ((finRotate 4).symm j)) := by
  simpa only [Equiv.apply_symm_apply] using (C.adjacent ((finRotate 4).symm j)).symm

def incoming (j : Fin 4) : Fin 2:=
  Classical.choose ((spokeSystem_adj D S _ _).mp (C.incoming_adjacent j))
def outgoing (j : Fin 4) : Fin 2:=
  Classical.choose ((spokeSystem_adj D S _ _).mp (C.adjacent j))

theorem outgoing_face (j : Fin 4) :
    (mate D S (C.face j,C.outgoing j)).1=C.face (finRotate 4 j) :=
  Classical.choose_spec ((spokeSystem_adj D S _ _).mp (C.adjacent j))
theorem incoming_face (j : Fin 4) :
    (mate D S (C.face j,C.incoming j)).1=C.face ((finRotate 4).symm j) :=
  Classical.choose_spec ((spokeSystem_adj D S _ _).mp (C.incoming_adjacent j))

theorem ports_ne (j : Fin 4) : C.incoming j≠C.outgoing j := by
  intro h
  have he : C.face ((finRotate 4).symm j)=C.face (finRotate 4 j) := by
    rw [←C.incoming_face,←C.outgoing_face,h]
  have hj:=C.face.injective he
  have hn : (finRotate 4).symm j≠finRotate 4 j:=by fin_cases j <;> decide
  exact hn hj

theorem mate_outgoing (j : Fin 4) :
    mate D S (C.face j,C.outgoing j)=(C.face (finRotate 4 j),C.incoming (finRotate 4 j)) := by
  apply Prod.ext (C.outgoing_face j)
  apply mate_face_injective D S (C.face (finRotate 4 j))
  have hm:=congrArg Prod.fst (mate_involutive D S (C.face j,C.outgoing j))
  have he : (C.face (finRotate 4 j),(mate D S (C.face j,C.outgoing j)).2)=
      mate D S (C.face j,C.outgoing j):=Prod.ext (C.outgoing_face j).symm rfl
  change (mate D S (C.face (finRotate 4 j), (mate D S (C.face j,C.outgoing j)).2)).1 =
    (mate D S (C.face (finRotate 4 j), C.incoming (finRotate 4 j))).1
  rw [he,hm,C.incoming_face,Equiv.symm_apply_apply]

theorem mate_incoming (j : Fin 4) :
    mate D S (C.face j,C.incoming j)=
      (C.face ((finRotate 4).symm j),C.outgoing ((finRotate 4).symm j)) := by
  have h:=C.mate_outgoing ((finRotate 4).symm j)
  simp only [Equiv.apply_symm_apply] at h
  have hh:=congrArg (mate D S) h
  rw [mate_involutive D S _] at hh
  exact hh.symm

theorem port_sum (j : Fin 4) (w : Fin 2→ℝ) :
    w 0+w 1=w (C.incoming j)+w (C.outgoing j) := by
  have hset : ({C.incoming j,C.outgoing j} : Finset (Fin 2))=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [C.ports_ne j])
  calc
    _=∑ k : Fin 2,w k := by rw [Fin.sum_univ_two]
    _=_ := by rw [←hset];simp [C.ports_ne j]

theorem zero_outgoing_port : (C.face 3,C.outgoing 3)=C.zeroPort := by
  apply Prod.ext C.zero_left_face.symm
  apply mate_face_injective D S (C.face 3)
  have he : (C.face 3,C.zeroPort.2)=C.zeroPort:=Prod.ext C.zero_left_face.symm rfl
  change (mate D S (C.face 3,C.outgoing 3)).1 = (mate D S (C.face 3,C.zeroPort.2)).1
  rw [C.outgoing_face,show finRotate 4 3=(0 : Fin 4) from by decide,he,C.zero_right_face]

theorem zero_incoming_port : (C.face 0,C.incoming 0)=mate D S C.zeroPort := by
  have h:=C.mate_outgoing 3
  rw [C.zero_outgoing_port,show finRotate 4 3=(0 : Fin 4) from by decide] at h
  exact h.symm

theorem zero_outgoing_edge :
    portEdge D S hz (C.face 3) (C.outgoing 3)=previous D.centralBoundary i := by
  exact (congrArg (fun p : Port D S=>portEdge D S hz p.1 p.2)
    C.zero_outgoing_port).trans C.zero_left_edge

theorem zero_incoming_edge : portEdge D S hz (C.face 0) (C.incoming 0)=i := by
  exact (congrArg (fun p : Port D S=>portEdge D S hz p.1 p.2)
    C.zero_incoming_port).trans C.zero_right_edge

def incomingArc (j : Fin 4) : ℝ:=portArc D S hz (C.face j,C.incoming j)
def outgoingArc (j : Fin 4) : ℝ:=portArc D S hz (C.face j,C.outgoing j)
def rawArc : Fin 8→ℝ:=![C.incomingArc 0,C.outgoingArc 0,C.incomingArc 1,C.outgoingArc 1,
  C.incomingArc 2,C.outgoingArc 2,C.incomingArc 3,C.outgoingArc 3]

theorem incomingArc_mem (j : Fin 4) : C.incomingArc j∈physicalDomain U:=
  portArc_mem D S hz _
theorem outgoingArc_mem (j : Fin 4) : C.outgoingArc j∈physicalDomain U:=
  portArc_mem D S hz _
theorem rawArc_mem (j : Fin 8) : C.rawArc j∈physicalDomain U := by
  fin_cases j
  · exact C.incomingArc_mem 0
  · exact C.outgoingArc_mem 0
  · exact C.incomingArc_mem 1
  · exact C.outgoingArc_mem 1
  · exact C.incomingArc_mem 2
  · exact C.outgoingArc_mem 2
  · exact C.incomingArc_mem 3
  · exact C.outgoingArc_mem 3

theorem raw_zero_eq_last (hq : D.outsideCentral.card=0) : C.rawArc 0=C.rawArc 7 := by
  change (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D S hz (C.face 0) (C.incoming 0)))=
    (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D S hz (C.face 3) (C.outgoing 3)))
  rw [C.zero_incoming_edge,C.zero_outgoing_edge,
    (D.fan_zero_iff_support_repeat hq i).mp C.zero_fan]

theorem paired_incoming (j : Fin 4) :
    pairedArc D S hz (C.face j,C.incoming j)=
      max (C.incomingArc j) (C.outgoingArc ((finRotate 4).symm j)) := by
  unfold pairedArc
  rw [C.mate_incoming]
  rfl

theorem paired_outgoing (j : Fin 4) :
    pairedArc D S hz (C.face j,C.outgoing j)=
      max (C.outgoingArc j) (C.incomingArc (finRotate 4 j)) := by
  unfold pairedArc
  rw [C.mate_outgoing]
  rfl

theorem port_sum_all (w : Port D S→ℝ) :
    (∑ j : Fin 4, (w (C.face j,C.incoming j)+w (C.face j,C.outgoing j)))=
      ∑ p : Port D S,w p := by
  rw [Fintype.sum_prod_type]
  calc
    _=∑ j : Fin 4,∑ k : Fin 2,w (C.face j,k) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.sum_univ_two]
      exact (C.port_sum j (fun k=>w (C.face j,k))).symm
    _=_:=Equiv.sum_comp C.face (fun f=>∑ k : Fin 2,w (f,k))

theorem raw_sum : (∑ j : Fin 8,C.rawArc j)=∑ p : Port D S,portArc D S hz p := by
  have h:=C.port_sum_all (portArc D S hz)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h ⊢
  change (C.incomingArc 0+C.outgoingArc 0)+
      ((C.incomingArc 1+C.outgoingArc 1)+
      ((C.incomingArc 2+C.outgoingArc 2)+
      (C.incomingArc 3+C.outgoingArc 3)))=_ at h
  change C.incomingArc 0+(C.outgoingArc 0+(C.incomingArc 1+(C.outgoingArc 1+
      (C.incomingArc 2+(C.outgoingArc 2+(C.incomingArc 3+C.outgoingArc 3))))))=_
  linarith only [h]

def turn (j : Fin 4) : ℝ:=edgeTurn D S (C.face j)
def rimIn (j : Fin 4) : ℝ:=rimTurn D (portEdge D S hz (C.face j) (C.incoming j))
def rimOut (j : Fin 4) : ℝ:=rimTurn D (portEdge D S hz (C.face j) (C.outgoing j))

theorem turn_sum : C.turn 0+C.turn 1+C.turn 2+C.turn 3=1 := by
  have h:=(Equiv.sum_comp C.face (edgeTurn D S)).trans (edgeTurn_sum D S hz)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  change C.turn 0+(C.turn 1+(C.turn 2+C.turn 3))=1 at h
  linarith only [h]

theorem short_turn (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f) (j : Fin 4) :
    C.turn j=C.rimIn j+C.rimOut j := by
  have h:=short_patch_edgeTurn_sum D S hz ⟨C.face j,C.patch_all j⟩
    (hshort ⟨C.face j,C.patch_all j⟩)
  rw [Fin.sum_univ_two] at h
  exact h.trans (C.port_sum j (fun k=>rimTurn D (portEdge D S hz (C.face j) k)))

/-- Both true mate directions, still attached to the same whole patch.
The incoming bound uses the previous rim; the outgoing bound uses the
next rim. Their far capacities retain the other original mate via max.
-/
theorem incoming_bound (j : Fin 4) :
    C.turn j+C.rimOut ((finRotate 4).symm j)≤
      DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.outgoingArc ((finRotate 4).symm j))
        (max (C.outgoingArc j) (C.incomingArc (finRotate 4 j))) := by
  have h:=patch_mate_rim_turn_bound D S hz ⟨C.face j,C.patch_all j⟩
    (C.incoming j) (C.outgoing j) (C.ports_ne j)
  change edgeTurn D S (C.face j)+
      rimTurn D (portEdge D S hz (mate D S (C.face j,C.incoming j)).1
        (mate D S (C.face j,C.incoming j)).2)≤
      DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity
        (portArc D S hz (mate D S (C.face j,C.incoming j)))
        (pairedArc D S hz (C.face j,C.outgoing j)) at h
  rw [C.mate_incoming,C.paired_outgoing] at h
  exact h

theorem outgoing_bound (j : Fin 4) :
    C.turn j+C.rimIn (finRotate 4 j)≤
      DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (C.incomingArc (finRotate 4 j))
        (max (C.incomingArc j) (C.outgoingArc ((finRotate 4).symm j))) := by
  have h:=patch_mate_rim_turn_bound D S hz ⟨C.face j,C.patch_all j⟩
    (C.outgoing j) (C.incoming j) (C.ports_ne j).symm
  change edgeTurn D S (C.face j)+
      rimTurn D (portEdge D S hz (mate D S (C.face j,C.outgoing j)).1
        (mate D S (C.face j,C.outgoing j)).2)≤
      DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity
        (portArc D S hz (mate D S (C.face j,C.outgoing j)))
        (pairedArc D S hz (C.face j,C.incoming j)) at h
  rw [C.mate_outgoing,C.paired_incoming] at h
  exact h

end FourPatchRepeatedCycle

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
