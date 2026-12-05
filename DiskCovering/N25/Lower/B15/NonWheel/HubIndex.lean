module

public import DiskCovering.N25.Lower.B15.NonWheel.AngularIndex
public import DiskCovering.N25.Lower.B15.K9.Exterior.HubPrices.Catalog

@[expose] public section

/-! The selection concerns the seven original faces on the specified hub,
including the same three-step shoulder as in the priced shell chord. -/
namespace DiskCovering.N25.B15.NonWheel
open Classification NineExterior BoundaryPhase CentralPatchBoundary UnitDiskVoronoi

def hubFacesBy (adj : Fin 10 → Fin 10 → Bool) (q : CyclicMap 9) : Bool :=
  (List.finRange 7).all fun i=>
    let a := NineCore.shellVertex (Relabel.rim q (HubLengths.ring i))
    let b := NineCore.shellVertex (Relabel.rim q (HubLengths.ring (HubLengths.next i)))
    decide (adj 9 a=true ∧ adj a b=true ∧ adj b 9=true)

def hubFaces (t : Core) (q : CyclicMap 9) : Bool := hubFacesBy (fun a b => decide (t.edge a b)) q

def hubTicket (w : Word) (t : Core) : Option (Fin 3 × CyclicMap 9) :=
  if t.number.val≠77 then none else
    let mask := (List.finRange 9).foldl (fun n i=>if w i=0 then n else n+2^(NineCore.Frame.turn t.frame i.val)) 0
    let b := NineCore.Frame.inv t.frame
    let q : CyclicMap 9 := ⟨b.1,b.2⟩
    if mask=499 then some (0,q) else if mask=507 then some (1,q) else if mask=511 then some (2,q) else none

def hubCutBy (w : Word) (t : Core) (fs : Finset (Finset Nat)) (adj : Fin 10 → Fin 10 → Bool) : Bool :=
  match hubTicket w t with
  | none=>false
  | some (k,q) =>
    let spec := (HubPrices.rows k).val
    AngularRoles.matches spec (fanEnd w) fs q &&
      spec.chords.all (fun z=>decide (z.2≤7)) && hubFacesBy adj q

def hubCut (w : Word) (t : Core) : Bool := hubCutBy w t t.faces (fun a b => decide (t.edge a b))

theorem join_rim (m q : CyclicMap 9) (i : Fin 9) :
    Relabel.rim (joinMap m q) i=Relabel.rim m (Relabel.rim q i) := by
  apply Fin.ext
  have := m.shift.isLt
  have := q.shift.isLt
  have := i.isLt
  cases a : m.reversed <;> cases b : q.reversed <;> simp [joinMap,Relabel.rim,CyclicMap.index,a,b] <;> omega

noncomputable section
variable {ρ : ℝ} {C : Prepared25 ρ} {D : Data C.center C.centralBlock}
    {P : NineCore.Actual.Parameters C} {hB : C.boundary.count=15}

theorem Source.hub_faces (S : Source C D P hB) (q : CyclicMap 9) (ok : hubFaces S.core q=true) :
    HubLengths.Present C D P (joinMap S.map q) := by
  let m := S.map
  let T := FanBook.actualBook C D P hB m S.reversed
  let K := SourceFaces.labels C D P hB m S.reversed
  have hub : T.site (inner 9)=C.originSite.val := by
    have h := K.binding 9
    change T.site (inner 9)=NineCore.Actual.label C D P (Relabel.centerIndex m 9) at h
    simpa [Relabel.centerIndex,NineCore.Actual.label_hub] using h
  have site (i : Fin 9) : T.site (inner (NineCore.shellVertex (Relabel.rim q i)))=
      HubLengths.site C D P (joinMap m q) i := by
    rw [show inner (NineCore.shellVertex (Relabel.rim q i))=shell (Relabel.rim q i) from rfl]
    rw [show T.site (shell (Relabel.rim q i))=_ from FaceWindows.site_shell C D P hB m S.reversed (Relabel.rim q i)]
    change D.vertex (PhysicalWord.edge C D P (Relabel.rim m (Relabel.rim q i)))=
      D.vertex (PhysicalWord.edge C D P (Relabel.rim (joinMap m q) i))
    rw [join_rim]
  intro i
  let a := NineCore.shellVertex (Relabel.rim q (HubLengths.ring i))
  let b := NineCore.shellVertex (Relabel.rim q (HubLengths.ring (HubLengths.next i)))
  have adj : S.core.edge 9 a ∧ S.core.edge a b ∧ S.core.edge b 9 :=
    by
      have e := of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_finRange i))
      simpa only [decide_eq_true_eq] using e
  have origin := VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces C.normalizedCover C.private_points
    ((S.matches 9 a).mp adj.1) ((S.matches a b).mp adj.2.1) ((S.matches b 9).mp adj.2.2)
  change ({T.site (inner 9),T.site (inner a),T.site (inner b)} : Finset _)∈_ at origin
  dsimp only [a,b] at origin
  rw [hub,site,site] at origin
  exact ⟨⟨_,origin⟩,rfl⟩

theorem Source.hub_allowed (S : Source C D P hB) :
    hubCut (FaceWindows.W C D P hB S.map S.reversed) S.core=false := by
  cases h : hubTicket (FaceWindows.W C D P hB S.map S.reversed) S.core with
  | none => simp only [hubCut,hubCutBy,h]
  | some v =>
    obtain ⟨k,q⟩ := v
    cases bad : hubCut (FaceWindows.W C D P hB S.map S.reversed) S.core
    · rfl
    rw [hubCut,hubCutBy,h] at bad
    obtain ⟨pair,star⟩ := Bool.and_eq_true_iff.mp bad
    obtain ⟨matched,small⟩ := Bool.and_eq_true_iff.mp pair
    exact ((HubPrices.rows k).property C D P hB _
      (Source.angular_domain C D P hB S q _ matched small) (Source.hub_faces S q star)).elim

def allAngles (w : Word) (t : Core) : Bool := angleCut w t || hubCut w t

theorem Source.all_angles_allowed (S : Source C D P hB) :
    allAngles (FaceWindows.W C D P hB S.map S.reversed) S.core=false := by
  simp only [allAngles,Source.angle_allowed S,Source.hub_allowed S,Bool.false_or]

end
end DiskCovering.N25.B15.NonWheel
