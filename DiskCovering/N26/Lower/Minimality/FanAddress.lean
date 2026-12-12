module

public import DiskCovering.N26.Lower.Minimality.FanDomain
public import DiskCovering.N26.Lower.Minimality.PhysicalFans

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.FanAddress
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N26.Lower.Minimality.OwnerCuts DiskCovering.N26.Lower.Minimality.FullRim DiskCovering.N26.Lower.Minimality.FanDomain
open B15.Macro.Residual.B15Macro Residual.FanTopology DiskCovering.N26.Lower.Minimality.PhysicalFans DiskCovering.N26.Lower.Minimality.LocalStars
open scoped Classical BigOperators
noncomputable section

/-- Exact integer address of every original outside triangle. Width two
uses the chord for its OOI face and the two original arcs for the ear. -/
def outerAt (k pos i : Nat) (ws : List Nat) : Faces :=
  ⟨pos%15,15+i,15+(i+k-1)%k⟩ :: (List.finRange ws.length).flatMap fun j =>
    let x := pos+advanceBefore ws j.val
    let d := ws[j]
    (⟨x%15,(x+d)%15,15+i⟩ : Face) ::
      (if d=2 then [⟨x%15,(x+1)%15,(x+2)%15⟩] else [])

def outside (fans : List (List Nat)) : Faces := (List.finRange fans.length).flatMap fun i =>
  outerAt fans.length (advanceBefore (fans.map List.sum) i.val) i.val fans[i]

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=15) (full : originalBlock A.root=interiorSites D.center) (b : Fin A.rim.size)

def first := A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim b)
def origin := labels D A hb (first D A b) b A.root.val
def relative (j : Nat) := origin D A hb b (centerOf j)

theorem at_owner (j : Nat) : relative D A hb b (j%15)=D.boundary.owner (D.boundary.next^[j] (first D A b)) := by
  exact (lab_owner D A hb _ b _ j).trans (congrArg D.boundary.owner (arc_prefix D hb _ j))

theorem at_shell (hsize : A.rim.size≤10) (i : Nat) (hi : i<A.rim.size) :
    relative D A hb b (15+i)=A.rim.vertex (sector A b i) := lab_shell D A hb _ b _ hsize i hi

private theorem move (a : Fin 15) (n : Nat) :
    finCongr hb.symm ((finRotate 15)^[n] a)=D.boundary.next^[n] (finCongr hb.symm a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',DiskCovering.N26.Lower.Minimality.OwnerCuts.next D hb,ih]

theorem past (hR : R≤workingUpper) (i j : Nat) (hi : i<A.rim.size) (hj : j≤A.advance (sector A b i)) :
    let pos := advanceBefore ((fans D A hb full b).map List.sum) i
    let s := sector A b i
    let w := steps D A hb full s
    D.boundary.next^[pos+advanceBefore w j] (first D A b)=A.ownerAt full s ⟨j,by exact Nat.lt_succ_of_le hj⟩ := by
  let s := sector A b i
  have head := support_address D A (DiskCovering.N26.Lower.Minimality.EightSteps.step D A hb) (DiskCovering.N26.Lower.Minimality.EightSteps.owner_transport D A hb) b i hi.le
  have address := congrArg (finCongr hb.symm) (DiskCovering.N26.Lower.Minimality.FanDomain.«prefix» D A hb full s j hj)
  rw [move D hb] at address
  have exact : A.ownerAt full s ⟨j,Nat.lt_succ_of_le hj⟩ =
      D.boundary.next^[advanceBefore (steps D A hb full s) j] (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim s)) := by
    have cancel (u : Fin D.B) : finCongr hb.symm (finCongr hb u)=u :=
      (finCongr hb).symm_apply_apply u
    exact (cancel _).symm.trans (address.trans (congrArg _ (cancel _)))
  change _=A.ownerAt full s _
  rw [exact,DiskCovering.N26.Lower.Minimality.FanDomain.«macro» D A hb full hR]
  rw [Nat.add_comm (advanceBefore (DiskCovering.N26.Lower.Minimality.NineRings.word D A hb b) i),Function.iterate_add_apply]
  exact congrArg _ head.symm

theorem source_row (hR : R≤workingUpper) (hsize : A.rim.size≤10) (i : Nat) (hi : i<A.rim.size)
    {t : Face} (mem : t∈outerAt A.rim.size (advanceBefore ((fans D A hb full b).map List.sum) i) i
      (steps D A hb full (sector A b i))) : trueRow D (relative D A hb b) t := by
  let s := sector A b i
  let prev := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim s
  let pos := advanceBefore ((fans D A hb full b).map List.sum) i
  let ws := steps D A hb full s
  let real := relative D A hb b
  rcases List.mem_cons.mp mem with join|body
  · subst t
    have head := support_address D A (DiskCovering.N26.Lower.Minimality.EightSteps.step D A hb) (DiskCovering.N26.Lower.Minimality.EightSteps.owner_transport D A hb) b i hi.le
    have p : real (pos%15)=D.boundary.owner (A.supportOwner prev) := by
      calc
        _=D.boundary.owner (D.boundary.next^[pos] (first D A b)) := at_owner D A hb b pos
        _=_ := by
          dsimp only [pos]
          rw [DiskCovering.N26.Lower.Minimality.FanDomain.«macro» D A hb full hR]
          exact congrArg _ head.symm
    have curr : real (15+i)=A.rim.vertex s := at_shell D A hb b hsize i hi
    have nonempty : 0<A.rim.size := by omega
    have before : real (15+(i+A.rim.size-1)%A.rim.size)=A.rim.vertex prev :=
      (at_shell D A hb b hsize _ (Nat.mod_lt _ nonempty)).trans
        (congrArg A.rim.vertex (previous_sector D A b i).symm)
    have geo := join_triangle A prev
    have rot : finRotate A.rim.size prev=s := (finRotate A.rim.size).apply_symm_apply _
    change TrueFace D (real (pos%15)) (real (15+i)) (real (15+(i+A.rim.size-1)%A.rim.size))
    rw [p,curr,before]
    have initial : TrueFace D (A.rim.vertex s) (A.rim.vertex prev) (D.boundary.owner (A.supportOwner prev)) := by
      obtain ⟨sh,e⟩ := geo
      rw [rot] at sh e
      exact ⟨_,sh.trans (by ext x; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto),e⟩
    exact (initial.rotate D).rotate D
  · obtain ⟨j,_,found⟩ := List.mem_flatMap.mp body
    have len : ws.length=A.advance s := by simp [ws,steps]
    have jlt : j.val<ws.length := j.isLt
    let idx : Fin (A.advance s) := ⟨j.val,len ▸ jlt⟩
    let x := pos+advanceBefore ws j.val
    have d : ws[j]=DiskCovering.N26.Lower.Minimality.NineFans.width D A hb full s idx := by
      unfold ws steps
      exact List.getElem_ofFn _
    have left : real (x%15)=D.boundary.owner (A.ownerAt full s idx.castSucc) :=
      (at_owner D A hb b x).trans (congrArg _ (past D A hb full b hR i j.val hi idx.isLt.le))
    have right : real ((x+ws[j])%15)=D.boundary.owner (A.ownerAt full s idx.succ) := by
      refine (at_owner D A hb b _).trans (congrArg D.boundary.owner ?_)
      have z := past D A hb full b hR i (j.val+1) hi idx.isLt
      change D.boundary.next^[pos+advanceBefore ws (j.val+1)] (first D A b)=A.ownerAt full s idx.succ at z
      rw [advanceBefore,List.getElem?_eq_getElem jlt,Option.getD_some,←Nat.add_assoc] at z
      exact z
    rcases List.mem_cons.mp found with main|cap
    · subst t
      change TrueFace D (real (x%15)) (real ((x+ws[j])%15)) (real (15+i))
      rw [left,right,show real (15+i)=A.rim.vertex s from at_shell D A hb b hsize _ hi]
      exact DiskCovering.N26.Lower.Minimality.NineFans.physical_face D A hb full s idx
    · split at cap <;> rename_i hz
      · obtain rfl := List.mem_singleton.mp cap
        have ear := DiskCovering.N26.Lower.Minimality.NineFans.ear D A hb full hR s idx (d.symm.trans hz)
        change TrueFace D (real (x%15)) (real ((x+1)%15)) (real ((x+2)%15))
        have arrow := past D A hb full b hR i j.val hi idx.isLt.le
        rw [left,show real ((x+1)%15)=_ from at_owner D A hb b (x+1),
          show real ((x+2)%15)=_ from at_owner D A hb b (x+2)]
        change D.boundary.next^[x] (first D A b)=A.ownerAt full s idx.castSucc at arrow
        have eq₁ : D.boundary.next^[x+1] (first D A b)=D.boundary.next (A.ownerAt full s idx.castSucc) := by
          rw [Function.iterate_succ_apply',arrow]
        have eq₂ : D.boundary.next^[x+2] (first D A b)=D.boundary.next (D.boundary.next (A.ownerAt full s idx.castSucc)) := by
          rw [show x+2=(x+1)+1 by omega,Function.iterate_succ_apply',eq₁]
        rw [eq₁,eq₂]
        obtain ⟨f,hf,dir⟩ := ear
        exact ⟨f,hf,dir⟩
      · exact (List.not_mem_nil cap).elim

theorem outside_sound (hR : R≤workingUpper) (hsize : A.rim.size≤10) {t : Face}
    (mem : t∈outside (fans D A hb full b)) : trueRow D (relative D A hb b) t := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp mem
  have k : (fans D A hb full b).length=A.rim.size := by simp [fans]
  apply source_row D A hb full b hR hsize i.val (k ▸ i.isLt)
  have nth : (fans D A hb full b)[i]=steps D A hb full (sector A b i.val) := by
    unfold fans
    exact List.getElem_ofFn _
  change t∈outerAt (fans D A hb full b).length _ _ (fans D A hb full b)[i] at hi
  rw [nth] at hi
  exact (congrArg (fun n => outerAt n (advanceBefore ((fans D A hb full b).map List.sum) i.val)
    i.val (steps D A hb full (sector A b i.val))) k) ▸ hi

end
end DiskCovering.N26.Lower.Minimality.FanAddress
