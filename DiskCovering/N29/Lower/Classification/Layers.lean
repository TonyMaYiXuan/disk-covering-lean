module

public import DiskCovering.N29.Lower.Classification.LayersLower
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitScheduleBank
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitSupply
public import DiskCovering.N29.Lower.B17.K11.FullGate
public import DiskCovering.N29.Lower.B17.ThreeEarsExit
public import DiskCovering.N29.Lower.B18.TwoDeep
public import DiskCovering.N29.Lower.B18.FanOriginal
public import DiskCovering.N29.Lower.B18.FanRunFull
public import DiskCovering.N29.Lower.B18.TwoFans
public import DiskCovering.N29.Lower.B18.PortExit
public import DiskCovering.N29.Lower.B18.DuplicateExit
public import DiskCovering.N29.Lower.B18.EarBankExit
public import DiskCovering.N29.Lower.B18.OneEarFull
public import DiskCovering.N29.Lower.B18.ThreeExit
public import DiskCovering.N29.Lower.B18.PortMultiplicity
public import DiskCovering.N29.Lower.B18.EarPlacement
public import DiskCovering.N29.Lower.B18.EarFirstExit
public import DiskCovering.N29.Lower.B18.MixedExit
public import DiskCovering.N29.Lower.B18.MixedFull
public import DiskCovering.N29.Lower.B18.SharedExit
public import DiskCovering.N29.Lower.B18.ShortChords
public import DiskCovering.N29.Lower.B17.FarCycleExit
public import DiskCovering.N29.Lower.B17.Fan.RoleProbe
public import DiskCovering.N29.Lower.B17.AngleWholeExit
public import DiskCovering.N29.Lower.Residual.Fingerprint
public import DiskCovering.N29.Lower.Residual.Twelve.Defect
public import DiskCovering.N29.Lower.Residual.Twelve.PatchStrongAll
public import DiskCovering.N29.Lower.Residual.Bridge.StrictBank
public import DiskCovering.N29.Lower.Residual.Nine.EarFirstPlacement
public import DiskCovering.N29.Lower.Residual.Nine.EarLocalPaid
public import DiskCovering.N29.Lower.Residual.Twelve.AnalyticAll
public import DiskCovering.N29.Lower.Residual.Twelve.PatchRods
public import DiskCovering.N29.Lower.Candidate.FlowPackedFull
public import DiskCovering.N29.Lower.Candidate.FlowRootMinimum
public import DiskCovering.N29.Lower.B17.K10.Zero.FiveAnnulusExit
public import DiskCovering.N29.Lower.B17.K11.JumpRoot
public import DiskCovering.N29.Lower.B17.Central.CatalogExit
public import DiskCovering.N29.Lower.B17.K11.EarExit
public import DiskCovering.N29.Lower.B17.K11.ManyFrontier
public import DiskCovering.N29.Lower.B17.CompoundExit

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (cross length)
open scoped BigOperators Classical
noncomputable section

namespace Layers
variable {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem seventeen_28_pair (M : Mother D Q) (hn : n=28) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    (blockSize : Q.card=11) (full : Q=Finset.univ \ positiveOwners d)
    (_noChord : Residual.Bridge.Receiver.BridgeLeaf.NoChord D)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (x y i j : Fin n) (_hxy : x≠y) (_hij : i≠j)
    (_radial : DiskCovering.N29.Lower.Classification.TenInnerRadial.deeps d r={x,y})
    (_inner : Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1={x,y})
    (_adjacent : y∈DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 x)
    (_hi : i∈DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)
    (_hj : j∈DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)
    (_fi : ({x,y,i}:Finset (Fin n))∈onBlock D.labels.1 Q)
    (_fj : ({x,y,j}:Finset (Fin n))∈onBlock D.labels.1 Q) : False := by
  exact DiskCovering.N29.Lower.Classification.AnnularPrice.exclude_pair DiskCovering.N29.Lower.Classification.AnnularPrice.rim_checked M.least M.autonomous M.coarse M.cap.le hn hb P hs
    blockSize full noOOO

theorem seventeen_28 (M : Mother D Q) (hn : n = 28) (hb : (positiveOwners d).card = 17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : 9 ≤ P.size ∧ P.size ≤ 10)
    (blockSize : Q.card=11) (full : Q=Finset.univ \ positiveOwners d) : False := by
  let S := DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
  have size : S.card=P.size := P.size_eq.symm
  have hc := Finset.card_sdiff_add_card_eq_card (show S⊆Q from Finset.filter_subset _ _)
  have radial := DiskCovering.N29.Lower.Classification.SmallDeep.two_radial D M.window M.least.covering M.cap.le hn.le hb.ge full
    (show (Q \ S).card≤2 by omega)
  have two : (Q \ S).card=2 := radial.1 ▸ radial.2
  have nine : P.size=9 := by omega
  have attach : n<(positiveOwners d).card+Q.card+4 := by omega
  obtain ⟨x,y,hxy,inner,edge,_,i,hi,j,hj,hij,fi,fj⟩ := B18.Classification.Eighteen.Chord.two_deep_edge D
    M.autonomous M.least M.window M.cap.le attach (by omega) blockSize (P.size_eq ▸ nine)
  have chords := Residual.Receiver.BridgeLeaf.Cut.eleven_no_chord (D:=D) (hb:=hb) Residual.Receiver.BridgeLeaf.Cut.all_checks
    M.autonomous M.least M.window M.cap.le P (by omega) nine blockSize
  exact seventeen_28_pair M hn hb P nine blockSize full chords
    (Residual.Bridge.Receiver.BridgeLeaf.no_owner_face D hb chords) x y i j hxy hij
    (radial.1.trans inner) inner edge hi hj fi fj

theorem eighteen_nine_remaining (M : Mother D Q) (_hn : n=29) (hb : (positiveOwners d).card=18)
    (v o : Fin 9→Fin n) (a : B18.K9.Classification.Eighteen.Chord.Lifts 9)
    (L : B18.K9.Classification.Eighteen.Chord.NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1))
      (positiveOwners d) D.labels.1 v o) (G : B18.K9.Classification.Eighteen.Chord.NineGeometry d v a)
    (_area : B18.K9.Classification.Eighteen.Chord.FaceArea d r Q.card v)
    (_short : ∀ i j : Fin 9, v j∈DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 (v i) →
      j=B18.K9.Classification.Eighteen.Chord.slot i 1 ∨ i=B18.K9.Classification.Eighteen.Chord.slot j 1 ∨
      j=B18.K9.Classification.Eighteen.Chord.slot i 2 ∨ i=B18.K9.Classification.Eighteen.Chord.slot j 2)
    (_inside : B18.Classification.Eighteen.Marked.InnerThirds D.labels.1 Q v)
    (incidences : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v)
    (_ports : B18.Classification.Eighteen.Ports.PhysicalPorts d r v o)
    (ears : B18.Classification.Eighteen.Chord.EarPositions (onBlock D.labels.1 Q)
      (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v)
    (_groups : B18.Classification.Eighteen.PortRow.Members o)
    (_demand : Real.pi-((9+(B18.Classification.Eighteen.PortRow.duplicates o).card:ℕ):ℝ)*B18.Classification.Eighteen.Chord.arcCap≤
      ∑ i,DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q (B18.Classification.Eighteen.Ports.radial (d (o i)))/
        (B18.Classification.Eighteen.PortRow.multiplicity (B18.Classification.Eighteen.PortRow.duplicates o) i:ℝ))
    (_full : Q=Finset.univ \ positiveOwners d)
    (pair : let S := DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
      let F := onBlock D.labels.1 Q
      ∃ x y : Fin n,x≠y ∧ Q \ S={x,y} ∧ y∈DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 x ∧
        (F.filter (fun f => x∈f ∧ y∈f)).card=2 ∧
        B18.Classification.Eighteen.Chord.FanCounts D Q x y ∧ B18.Classification.Eighteen.EarLookup.Addressed F v x y ∧
        B18.Classification.Eighteen.EarLookup.SamePlacement d F v o x y ∧
        B18.Classification.Eighteen.Mixed.OrderedNetwork d F v o x y ∧
        (1-3*r≤length (d y) → B18.Classification.Eighteen.Chord.HighProfiles D Q x y) ∧
        (∃ i,o i=o (finRotate 9 i)) ∧
        ((B18.Classification.Eighteen.Chord.earStarts F v).card≤1 ∧
          3≤(B18.Classification.Eighteen.Chord.starOnly F x y).card ∧ 3≤(B18.Classification.Eighteen.Chord.starOnly F y x).card) ∧
        ∃ i∈S,∃ j∈S,i≠j ∧ ({x,y,i}:Finset (Fin n))∈F ∧ ({x,y,j}:Finset (Fin n))∈F) : False := by
  obtain ⟨x,y,xy,pair,dd,dds,fans,order,_,_,_,rep,surviving,_⟩ := pair
  exact B18.Classification.Eighteen.Mixed.Bank.exclude D M.least M.window M.cap.le hb L G incidences ears
    xy pair dd fans dds order surviving rep

theorem eighteen_nine (M : Mother D Q) (hn : n=29) (hb : (positiveOwners d).card=18)
    (v o : Fin 9→Fin n) (a : B18.K9.Classification.Eighteen.Chord.Lifts 9)
    (L : B18.K9.Classification.Eighteen.Chord.NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1))
      (positiveOwners d) D.labels.1 v o) (G : B18.K9.Classification.Eighteen.Chord.NineGeometry d v a)
    (area : B18.K9.Classification.Eighteen.Chord.FaceArea d r Q.card v)
    (short : ∀ i j : Fin 9, v j∈DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 (v i) →
      j=B18.K9.Classification.Eighteen.Chord.slot i 1 ∨ i=B18.K9.Classification.Eighteen.Chord.slot j 1 ∨
      j=B18.K9.Classification.Eighteen.Chord.slot i 2 ∨ i=B18.K9.Classification.Eighteen.Chord.slot j 2)
    (inside : B18.Classification.Eighteen.Marked.InnerThirds D.labels.1 Q v)
    (incidences : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v)
    (ports : B18.Classification.Eighteen.Ports.PhysicalPorts d r v o)
    (full : Q=Finset.univ \ positiveOwners d)
    (pair : let S := DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
      let F := onBlock D.labels.1 Q
      ∃ x y : Fin n,x≠y ∧ Q \ S={x,y} ∧ y∈DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 x ∧
        (F.filter (fun f => x∈f ∧ y∈f)).card=2 ∧
        B18.Classification.Eighteen.Chord.FanCounts D Q x y ∧
        (1-3*r≤length (d y) → B18.Classification.Eighteen.Chord.HighProfiles D Q x y) ∧
        ∃ i∈S,∃ j∈S,i≠j ∧ ({x,y,i}:Finset (Fin n))∈F ∧ ({x,y,j}:Finset (Fin n))∈F) : False := by
  obtain ⟨x,y,xy,deep,dd,dds,fans,high,ends⟩ := pair
  have ears := B18.Classification.Eighteen.Chord.original_ear_positions D M.autonomous L short
  have sectors := B18.Classification.Eighteen.EarLookup.original D L incidences ears xy deep dd fans dds
  have groups := B18.Classification.Eighteen.PortRow.actual_groups D M.least M.window M.cap.le L G
  have demand := B18.Classification.Eighteen.PortRow.repeated_demand M.least M.cap.le hb o groups L.2.2.1
  have surviving := B18.Classification.Eighteen.EarBank.residual D M.least M.window M.cap.le hb L G incidences inside ears xy deep dd fans dds
  apply eighteen_nine_remaining M hn hb v o a L G area short inside incidences ports ears groups demand full
  refine ⟨x,y,xy,deep,dd,dds,fans,sectors,
    B18.Classification.Eighteen.EarLookup.original_network D M.least M.cap.le L ears sectors fans ports,
    B18.Classification.Eighteen.Mixed.original_network D M.least M.window M.cap.le hb L G ears sectors fans,high,?_,surviving,ends⟩
  exact B18.Classification.Eighteen.OneEar.repeated D M.least M.window M.cap.le hb L G incidences inside ears xy deep dd fans dds surviving

theorem eighteen_fan_joint : ∀ (k : Fin 3) {s t v δ : ℝ},B18.Classification.Eighteen.Fan.EdgeDomain s t v δ →
    B18.Classification.Eighteen.Fan.charge k s t v δ≤213/1000 :=
  B18.Classification.Eighteen.Fan.allRadial_sound B18.Classification.Eighteen.Fan.checked_full_radial

theorem eighteen_seven_to_nine (M : Mother D Q) (_hn : n=29) (hb : (positiveOwners d).card=18)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (_hs : P.size=10) (j : Fin n)
    (_deep : Q \ ownerShell Q (positiveOwners d) (diskEdges D.labels.1)={j})
    (seven : 7≤(DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 j).card)
    (_circleMass : Real.pi ≤ (∑ i∈DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1,
      B18.Classification.Eighteen.Fan.mass (DiskCovering.N29.Lower.Classification.EightPrice.radial d i))+∑ i∈positiveOwners d,B18.Classification.Eighteen.Fan.mass (DiskCovering.N29.Lower.Classification.EightPrice.radial d i))
    (upper : (DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 j).card≤9)
    (physical : B18.Classification.Eighteen.Marked.MarkedRows D Q j) : False :=
  B18.Classification.Eighteen.Shared.exclude D M.autonomous M.least M.window M.cap.le hb seven upper physical

theorem eighteen_29 (M : Mother D Q) (hn : n = 29) (hb : (positiveOwners d).card = 18)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : 9 ≤ P.size ∧ P.size ≤ 10) : False := by
  rcases (show P.size=9 ∨ P.size=10 by omega) with h | h
  · obtain ⟨v,o,a,L,G,area,inside,inc⟩ := B18.Classification.Eighteen.Marked.original_with_incidence D M.autonomous M.cap.le
      (by have := M.autonomous.ten; omega) (P.size_eq ▸ h)
    have budget := M.block_budget
    have attach : n<(positiveOwners d).card+Q.card+4 := by have := M.autonomous.ten; omega
    have eleven := DiskCovering.N29.Lower.Classification.NinePair.eleven_sites (D:=D) M.least M.window M.autonomous M.cap.le attach
      (by omega) (P.size_eq ▸ h)
    have q : Q.card=11 := by omega
    obtain ⟨x,y,xy,deep,dd,dds,seams⟩ := B18.Classification.Eighteen.Chord.two_deep_edge D M.autonomous M.least M.window
      M.cap.le attach hb.le q (P.size_eq ▸ h)
    exact eighteen_nine M hn hb v o a L G area (fun i j edge =>
      B18.Classification.Eighteen.Chord.shell_edge_span D M.least M.window M.cap.le hb.le L G (i:=i) (j:=j) edge)
      inside inc (B18.Classification.Eighteen.Ports.original_ports D M.least M.window M.cap.le L G) (M.all_nonowners (by omega))
      ⟨x,y,xy,deep,dd,dds,B18.Classification.Eighteen.Chord.actual_fan_counts D M.autonomous hn hb q (P.size_eq ▸ h) xy deep dds,
        B18.Classification.Eighteen.Chord.high_deep_profiles D M.autonomous M.least M.window M.cap.le hn hb q (P.size_eq ▸ h) xy deep dds,seams⟩
  · obtain ⟨j,deep,hj⟩ := B18.Classification.Eighteen.ten_shell_degree (D:=D) M.autonomous M.least.covering M.window
      M.cap.le hn hb P h B18.Classification.Eighteen.all_six_neighbor_checks
    let S := DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
    have size : S.card=10 := P.size_eq.symm.trans h
    have hS := M.autonomous.shell_lt
    change S.card<Q.card at hS
    have budget := M.block_budget
    have q : Q.card=11 := by omega
    have all := M.all_nonowners (by omega)
    have jmem : j∈Q \ S := by rw [deep]; simp
    have sub : DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 j⊆S := by
      intro k hk
      by_cases hO : k∈positiveOwners d
      · exact ((Finset.mem_sdiff.mp jmem).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp jmem).1,
          k,hO,DiskCovering.N29.Lower.Classification.Eighteen.mem_neighbors.mp hk⟩)).elim
      by_contra bad
      have kQ : k∈Q := all.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hO⟩
      have kin : k∈Q \ S := Finset.mem_sdiff.mpr ⟨kQ,bad⟩
      have eq := Finset.mem_singleton.mp (deep ▸ kin)
      exact DiskCovering.N29.Lower.Classification.Eighteen.not_self _ j (eq ▸ hk)
    have htop := Finset.card_le_card sub
    by_cases ten : (DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 j).card=10
    · exact B18.Classification.Eighteen.Fan.exclude_degree_ten_of_joint D M.autonomous M.least M.window M.cap.le
        hn hb (P.size_eq ▸ h) jmem ten eighteen_fan_joint
    · exact eighteen_seven_to_nine M hn hb P h j deep hj
        (B18.Classification.Eighteen.Fan.physical_mass D M.autonomous M.least M.window M.cap.le hn hb P h) (by omega)
        (B18.Classification.Eighteen.Marked.shared_edges D M.autonomous M.least M.window M.cap.le hn hb size deep hj (by omega))

theorem candidate_checks : Candidate.FlowRoot.RemainingChecks := Candidate.FlowRoot.Colex.remaining

theorem candidate_complement : Candidate.FlowRoot.OtherCoefficients :=
  fun v t ht => Candidate.FlowRoot.remaining_covers candidate_checks t ht v

theorem candidate_nonneg (P : Residual.Receiver.CandidatePlacement d r) :
    0 ≤ Candidate.FlowVariance.potential Candidate.FlowRoot.mass
      (Candidate.FlowRoot.physicalHarmonic (Residual.Receiver.absoluteAngle P.base P.gap)) radius :=
  Candidate.FlowRoot.placement_nonnegative_of_complement candidate_complement P

theorem seventeen_nine_after_bridge (M : Mother D Q) (hn : n = 29) (hb : (positiveOwners d).card = 17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size = 9)
    (_usedOwners : 8≤(Finset.univ.image P.supporter).card)
    (_shortChord : ∀ i j : Fin 17,Residual.Bridge.Receiver.BridgeLeaf.ownerAt D hb j∈DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 (Residual.Bridge.Receiver.BridgeLeaf.ownerAt D hb i) →
      Residual.Bridge.Receiver.BridgeLeaf.steps i j≤3 ∨ Residual.Bridge.Receiver.BridgeLeaf.steps j i≤3)
    (_unmatched : ¬ Residual.Receiver.Fingerprint.Hit D hb)
    (domain : Q=Finset.univ \ positiveOwners d ∧ (∃ B : Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Placed D Q hb P hs,∃ K : Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical B,
      Nonempty (Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch.Receipt K) ∧ ∀ a,B.word≠Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.First.shiftedWord a)) :
    Q=Finset.univ \ positiveOwners d ∧ (∀ f∈D.labels.1,¬ f⊆positiveOwners d) ∧
      Function.Injective P.supporter ∧ ∀ i∈Q,6≤Residual.Receiver.shellDegree D.labels i := by
  obtain ⟨full,B,K,⟨R⟩,_⟩:=domain
  exact (Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch.impossible K M.least hn full M.coarse M.cap.le R).elim

theorem seventeen_nine_core (M : Mother D Q) (hn : n = 29) (hb : (positiveOwners d).card = 17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size = 9)
    (qsize : 11≤Q.card ∧ Q.card≤12) :
    Q=Finset.univ \ positiveOwners d ∧ (∀ f∈D.labels.1,¬ f⊆positiveOwners d) ∧
      Function.Injective P.supporter ∧ ∀ i∈Q,6≤Residual.Receiver.shellDegree D.labels i := by
  by_cases found : Residual.Receiver.Fingerprint.Hit D hb
  · obtain ⟨placement⟩ := Residual.Receiver.Fingerprint.candidate_of_hit D hn hb M.least.covering M.cap.le found
    exact ((not_le_of_gt M.strict) (Candidate.FlowRoot.placement_radius_le placement M.least.covering.1
      (candidate_nonneg placement))).elim
  have usedOwners := Residual.Receiver.BridgeLeaf.eight_supporters M.autonomous P M.cap.le hn hb hs
  have shortChord (i j : Fin 17) :=
    Residual.Receiver.BridgeLeaf.three_shell_chord (D:=D) (hb:=hb) M.autonomous M.least M.window M.cap.le P hn.le hs (i:=i) (j:=j)
  by_cases full : Q.card=12
  · have whole := M.all_nonowners (by omega)
    apply seventeen_nine_after_bridge M hn hb P hs usedOwners shortChord found
    by_cases ear : ∃ f∈D.labels.1,f⊆positiveOwners d
    · obtain ⟨E⟩ := Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.original D hb P M.autonomous M.least M.coarse M.cap.le hn hs whole ear
      obtain ⟨B⟩ := Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.labeled E hs whole hn M.least.covering M.cap.le
      obtain ⟨W⟩ := Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.placed B M.autonomous.nonowners usedOwners M.least.covering
      obtain ⟨K⟩ := Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.canonical W M.autonomous.nonowners usedOwners
      exact ⟨whole,W,K,Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch.selected K M.least hn whole M.autonomous M.window M.coarse M.cap.le,fun a eq => Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.First.excludes W a eq M.least.covering M.cap.le⟩
    · have noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d := fun f mem sub => ear ⟨f,mem,sub⟩
      obtain ⟨row⟩ := Residual.Twelve.Receiver.BridgeLeaf.exterior D P hn hb hs whole noOOO
      obtain ⟨physical⟩ := Residual.Twelve.Receiver.BridgeLeaf.observe row hs whole hn M.least.covering M.cap.le usedOwners
      obtain ⟨word⟩ := Residual.Twelve.Receiver.BridgeLeaf.worded physical M.autonomous.nonowners
      by_cases low : ∃ i∈Q \ Finset.univ.image P.vertices,Residual.Receiver.shellDegree D.labels i≤5
      · have which : Residual.Twelve.Receiver.BridgeLeaf.Irregular.EarFace P hs ∨
            Nonempty (Residual.Twelve.Receiver.BridgeLeaf.Irregular.Patch P hs) := by
          rcases Residual.Twelve.Receiver.BridgeLeaf.Irregular.chord_or_patch P hs full low with edge|fan
          · exact Or.inl (Residual.Twelve.Receiver.BridgeLeaf.Irregular.ear_of_chord word whole M.autonomous M.least M.window M.cap.le (by omega) edge)
          · exact Or.inr fan
        have measured := Residual.Twelve.Receiver.BridgeLeaf.Irregular.measured word M.least.covering which
        have tax := Residual.Twelve.Receiver.BridgeLeaf.Irregular.StarTax.original word M.least M.autonomous.nonowners low
        have costs := Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.remaining word
          M.autonomous.nonowners usedOwners measured.2.2 M.least.covering M.cap.le
        have patches := Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.remaining
          costs hn M.autonomous.nonowners tax M.least.covering M.cap.le
        have rest := Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.remaining
          patches hn M.autonomous.nonowners tax M.least.covering M.cap.le
        exact (Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.no_remaining rest hn whole
          tax M.autonomous M.least M.window M.cap.le (by omega)).elim
      · obtain ⟨R⟩ := Residual.Twelve.Receiver.BridgeLeaf.regular word hn whole (fun i hi => by
          by_contra! fail
          exact low ⟨i,hi,by omega⟩)
        obtain ⟨K⟩ := R.canonical_disk
        exact (Residual.Twelve.Receiver.BridgeLeaf.Bank.eliminate Residual.Twelve.Receiver.BridgeLeaf.Bank.checkedAll
          R K hn found M.least.covering M.cap.le).elim
  have eleven : Q.card=11 := by omega
  by_cases short : Nonempty (Residual.Bridge.Receiver.BridgeLeaf.Window.Realization D hb Residual.Bridge.Receiver.BridgeLeaf.shortRows)
  · obtain ⟨Z⟩ := short
    exact (Residual.Bridge.Receiver.BridgeLeaf.short_rows_exit Z M.least.covering M.cap.le).elim
  by_cases cycle : Nonempty (Residual.Bridge.Receiver.BridgeLeaf.Window.Realization D hb Residual.Bridge.Receiver.BridgeLeaf.Window.Selected.rows)
  · obtain ⟨Z⟩ := cycle
    exact (Residual.Bridge.Receiver.BridgeLeaf.Window.Selected.impossible Z M.least.covering M.cap.le).elim
  obtain ⟨x,rest⟩ := Residual.Bridge.Receiver.BridgeLeaf.remaining_of_unmatched M.autonomous P hs hn hb eleven M.least M.window M.cap.le short cycle
  exact (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.no_placed
    (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.five_excluded (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.restrict (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.five_remaining (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.remaining (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.sharpen (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.core_remaining (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.remaining (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.remaining (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.original (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Census.original (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.remaining_codes
      (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.measured rest P hs M.least.covering M.cap.le) M.least.covering.1 M.cap.le) M.least.covering M.cap.le) rest M.autonomous M.least M.window M.cap.le hn P hs) rest M.autonomous M.least M.window M.cap.le hn P hs) M.least.covering.1 M.cap.le) rest M.autonomous M.least M.window M.cap.le hn P hs) rest M.autonomous M.least M.window M.cap.le hn P hs) rest M.autonomous M.least M.window M.cap.le hn P hs) rest M.autonomous M.least M.window M.cap.le hn P hs) rest M.autonomous M.least M.window M.cap.le hn P hs) rest M.autonomous M.least M.window M.cap.le hn P hs)).elim

theorem seventeen_nine (M : Mother D Q) (hn : n = 29) (hb : (positiveOwners d).card = 17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size = 9)
    (qsize : 11≤Q.card ∧ Q.card≤12) :
    ∃ label : Fin 29 ↪ Fin n, Nonempty (Residual.Receiver.PhysicalCollar D.labels label) := by
  obtain ⟨full,noOOO,distinct,six⟩ := seventeen_nine_core M hn hb P hs qsize
  obtain ⟨L,collar⟩ := Residual.Receiver.SpokeWalk.physical_of_high_patch D hn hb P hs full noOOO distinct six
  exact ⟨L.toEmbedding,collar⟩

theorem unit22_remaining (M : Mother D Q) (_hn : n = 29) (_hb : (positiveOwners d).card = 17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (_hs : P.size = 10)
    (T : Unit22Placement D) (i : ℕ) (hit : B17.B17Unit22.words[i]? = some T.word)
    (hr : B17.Valence.B17Unit22.ValenceBudget.Refit.remaining T.word i = true)
    (_valence : B17.Valence.B17Unit22.ValenceBudget.Sample.Required T.word (B17.B17Unit22.TipChain.scaled d T.label) i)
    (_angles : B17.B17Unit22.OuterStar.Signed T.word (B17.B17Unit22.TipChain.scaled d T.label))
    (_cost : B17.Fan.B17Unit22.FanCorners.remaining T.word (B17.B17Unit22.TipChain.scaled d T.label))
    (_circle : B17.B17Unit22.SecondMetric.required T.word d T.label r i) : False := by
  exact B17.B17Unit22.ValenceBudget.AngleRate.Whole.original T M.least M.coarse M.cap.le hit hr

theorem unit22_outlier (M : Mother D Q) (_hn : n=29) (_hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (_hs : P.size=10)
    (T : Unit22Placement D) (i : ℕ) (_hit : B17.B17Unit22.words[i]?=some T.word)
    (hswitch : B17.Fan.B17Unit22.FanFine.isRadial T.word i=true) (face : B17.B17Unit22.MarkedLedger.Chart.Bisector.required T.word d T.label i) :
    False := B17.B17Unit22.FarCycle.original T M.least M.cap.le hswitch face

def SeventeenTenGoal : Prop :=
  ∀ {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
    (M : Mother D Q) (_hn : n=29) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (_hs : P.size=10)
    (_hnoswitch : ¬SwitchMatch D) (_h22 : ¬Nonempty (Unit22Placement D))
    (_earCount : (B17.K11.Classification.SeventeenEleven.Ear.origins D hb).card≤2)
    (_observed : Q.card=12 ∧ Q=Finset.univ \ positiveOwners d ∧ B17.K10.Classification.SeventeenTen.Inner D Q ∧ B17.K10.Classification.SeventeenTen.Adjacent D Q ∧
        B17.Central.Classification.SeventeenCentral.Catalog.Routed D Q P hb M.least.covering ∧ Nonempty (B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Supply D Q hb M.least.covering)), False

theorem seventeen_ten_closed : SeventeenTenGoal := by
  intro n d r mark D Q M hn hb P hs hnoswitch h22 earCount observed
  obtain ⟨_,_,_,_,_,⟨S⟩⟩ := observed
  exact B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Schedule.original S M.least M.cap.le

theorem seventeen_ten_other (M : Mother D Q) (hn : n = 29) (hb : (positiveOwners d).card = 17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size = 10)
    (hnoswitch : ¬ SwitchMatch D) (h22 : ¬ Nonempty (Unit22Placement D)) : False := by
  have size := P.size_eq.symm.trans hs
  have lt := M.autonomous.shell_lt
  have bd := M.block_budget
  by_cases q : Q.card=11
  · exact B17.K10.Classification.SeventeenTen.outside_excluded
      (B17.K10.Classification.SeventeenTen.outside D M.autonomous M.least M.window M.coarse M.cap.le P hs hn hb q)
  · apply seventeen_ten_closed M hn hb P hs hnoswitch h22
      (B17.Classification.SeventeenThreeEars.at_most_two D hb M.least M.coarse M.cap.le hn.le)
    have twelve : Q.card=12 := by omega
    have full := M.all_nonowners (by omega)
    have deep:=B17.K10.Classification.SeventeenTen.inner D M.autonomous M.least M.window M.coarse M.cap.le P hs twelve full
    have adjacent := B17.K10.Classification.SeventeenTen.adjacent_of_inner B17.K11.Classification.SeventeenEleven.Domain.full_chart_root
      M.autonomous M.least M.window M.coarse M.cap.le hn hb P hs twelve full deep
    exact ⟨twelve,full,deep,adjacent,
      B17.Central.Classification.SeventeenCentral.Catalog.from_original D M.least.covering P hb hn hs twelve full,
      B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.supply M.least M.cap.le M.autonomous P hn M.coarse deep adjacent full <|
      B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.supply M.least M.cap.le M.autonomous P hn M.coarse deep adjacent full <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.original D M.least M.cap.le M.autonomous M.coarse hn full <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.original D M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.original D <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.GradedStars.original_fees D M.least M.autonomous deep hn M.coarse M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea.original_angles D M.least M.autonomous deep hn M.coarse M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.original_direct D M.least M.autonomous hn M.coarse M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.original_windows D M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.original_moments D M.least M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.original_responses D M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.original_ports D M.least M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.original_areas D M.least M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.original_charges D M.least M.coarse M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.original_costs D M.least M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.original_route D M.least deep M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.original_index D M.least M.autonomous hn full M.coarse M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.original_profiles D M.least M.autonomous hn full M.coarse M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Unpaid.original_localized D M.least M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Radial.original_radial D M.least M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Phase.original_cycles D M.least M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.original_boxes D M.least M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight.original_filtered D M.least M.cap.le <|
      B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.original_zero D M.least M.cap.le <|
      B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.original_windows D M.least M.cap.le <|
      B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.original_guard D M.least M.cap.le <|
      B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.original_filter D M.least M.cap.le <|
      B17.K10.Classification.SeventeenTen.FanLength.SparseSource.original_networks D M.least M.cap.le <|
      B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.original_dispatch D M.least M.coarse M.cap.le <|
      B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.original_mark D <| B17.K10.Classification.SeventeenTen.FanLength.original_aligned D h22 <| B17.K10.Classification.SeventeenTen.FanLength.original_words D
        (B17.K10.Zero.Classification.SeventeenTen.FanLength.original_both D M.least M.autonomous hn M.coarse M.cap.le full
        (B17.Central.Classification.SeventeenCentral.Annular.read_original D
        (B17.Central.Classification.SeventeenCentral.Annular.actual_tour D M.least M.autonomous hb hn M.coarse M.cap.le
          (B17.Central.Classification.SeventeenCentral.Annular.original D M.least M.autonomous hb hn full M.coarse M.cap.le
            (B17.Central.Classification.SeventeenCentral.Network.original D M.least M.autonomous hb hn full M.coarse M.cap.le
              (B17.Central.Classification.SeventeenCentral.Disk.original_catalogue D M.least M.autonomous P hb hn M.coarse M.cap.le
                (B17.Central.Classification.SeventeenCentral.Disk.original D deep (B17.Central.Classification.SeventeenCentral.real_short D M.autonomous M.least M.window M.cap.le P hb hn hs twelve full))))))))⟩

/-- All original words of the labelled single-ear unit 22, including its four radial alternatives. -/
theorem unit22_excluded (M : Mother D Q) (_hn : n=29) (_hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (_hs : P.size=10) (T : Unit22Placement D) : False := by
  exact T.excluded M.least M.coarse M.cap.le

theorem seventeen_ten (M : Mother D Q) (hn : n = 29) (hb : (positiveOwners d).card = 17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size = 10)
    (hnoswitch : ¬ SwitchMatch D) : False := by
  classical
  by_cases h22 : Nonempty (Unit22Placement D)
  · obtain ⟨T⟩ := h22
    exact unit22_excluded M hn hb P hs T
  · exact seventeen_ten_other M hn hb P hs hnoswitch h22

/-- The two ordinary mark states, four SSO mark pairs and the doubly marked jump. -/
theorem seventeen_eleven_other_charts :
    B17.K11.Classification.SeventeenEleven.Domain.otherSeven B17.K11.Classification.SeventeenEleven.Domain.scheduled=true :=
  B17.K11.Classification.SeventeenEleven.Domain.seven_chart_roots

theorem seventeen_eleven_chart_check :
    B17.K11.Classification.SeventeenEleven.Domain.Certified B17.K11.Classification.SeventeenEleven.Domain.scheduled :=
  B17.K11.Classification.SeventeenEleven.Domain.all_of_seven (fun _ h g e=>B17.K11.Classification.SeventeenEleven.Domain.JumpCover.all_unmarked_jumps h g e) seventeen_eleven_other_charts

theorem seventeen_eleven_remaining (M : Mother D Q) (hn : n=29) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (_hs : P.size=11)
    (_q : Q.card=12) (_full : Q=Finset.univ \ positiveOwners d) (T : B17.K11.Classification.SeventeenEleven.Original D Q)
    (_physical : B17.Central.Classification.SeventeenCentral.MarkedFrontier T P hb) (_earCount : (B17.K11.Classification.SeventeenEleven.Ear.origins D hb).card≤2)
    (observed : (B17.K11.Classification.SeventeenEleven.Ear.Other D hb P ∧ (B17.K11.Classification.SeventeenEleven.Ear.origins D hb).card=2 ∧ B17.K11.Classification.SeventeenEleven.Ear.Many.Frontier T hb) ∨
      (B17.K11.Classification.SeventeenEleven.Ear.OneFailure T P hb ∧ ¬B17.K11.Classification.SeventeenEleven.Domain.Certified B17.K11.Classification.SeventeenEleven.Domain.scheduled) ∨
      (B17.K11.Classification.SeventeenEleven.Domain.Missed T hb P ∧ B17.K11.Classification.SeventeenEleven.Domain.noEarRun B17.K11.Classification.SeventeenEleven.Domain.scheduled=false)) : False := by
  have gate := seventeen_eleven_chart_check
  rcases observed with ⟨_,_,(⟨_,compound⟩|⟨_,miss,_⟩)⟩|⟨_,miss⟩|⟨_,miss⟩
  · exact B17.Classification.SeventeenEleven.Ear.Compound.no_row T M.least M.cap.le hn.le compound
  · exact miss gate
  · exact miss gate
  · exact Bool.noConfusion (gate.noEar.symm.trans miss)

theorem seventeen_eleven (M : Mother D Q) (hn : n = 29) (hb : (positiveOwners d).card = 17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size = 11) : False := by
  have size := P.size_eq.symm.trans hs
  have lt := M.autonomous.shell_lt
  have bd := M.block_budget
  have q : Q.card=12 := by omega
  have full := M.all_nonowners (by omega)
  obtain ⟨T⟩ := B17.K11.Classification.SeventeenEleven.original D M.autonomous M.least M.window M.coarse M.cap.le hn hb q full size
  have count := B17.K11.Classification.SeventeenEleven.Ear.Count.at_most_three T M.least M.cap.le (hb:=hb)
  by_cases three : (B17.K11.Classification.SeventeenEleven.Ear.origins D hb).card=3
  · have physical := B17.Classification.SeventeenThreeEars.at_most_two D hb M.least M.coarse M.cap.le hn.le
    omega
  have two : (B17.K11.Classification.SeventeenEleven.Ear.origins D hb).card≤2 := by omega
  apply seventeen_eleven_remaining M hn hb P hs q full T
    (B17.Central.Classification.SeventeenCentral.marked_original T P hb M.least.covering hn hs q full) two
  by_cases ear : ∃ f∈D.labels.1,f⊆positiveOwners d
  · by_cases single : ∃ i,B17.K11.Classification.SeventeenEleven.Ear.Single D hb i
    · exact Or.inr (Or.inl (B17.K11.Classification.SeventeenEleven.Ear.observed T P M.least M.coarse M.cap.le hn hs q full single))
    · have other := B17.K11.Classification.SeventeenEleven.Ear.other T M.autonomous P M.least M.cap.le hb hn.le ear single
      have short : B17.K10.Classification.SeventeenTen.BridgeEars.short D hb := fun i j adj =>
        B17.Classification.SeventeenThreeChord.short D hb M.least M.coarse M.cap.le hn.le adj
      have lo := (other.2.1 short).2.1
      exact Or.inl ⟨other,Nat.le_antisymm two lo,
        B17.K11.Classification.SeventeenEleven.Ear.Many.observed T P M.least M.coarse M.cap.le hn hs q full⟩
  · apply Or.inr
    have failure := B17.K11.Classification.SeventeenEleven.observed_no_ear D T M.least M.cap.le P hs hn hb q full
      (fun f mem sub => ear ⟨f,mem,sub⟩)
    refine Or.inr ⟨B17.K11.Classification.SeventeenEleven.Domain.missed T M.least M.coarse M.cap.le full hb P failure,?_⟩
    cases value : B17.K11.Classification.SeventeenEleven.Domain.noEarRun B17.K11.Classification.SeventeenEleven.Domain.scheduled with
    | false => rfl
    | true => exact (B17.K11.Classification.SeventeenEleven.Domain.exclude_no_ear value T M.least M.coarse M.cap.le full hb P failure).elim

theorem seventeen (M : Mother D Q) (hb : (positiveOwners d).card = 17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hn : n = 28 ∨ n = 29)
    (hnoswitch : ¬ SwitchMatch D) : False := by
  have hs := nine_shell_min M P (by omega)
  have ht := M.autonomous.shell_lt
  rw [← P.size_eq] at ht
  have hq := M.block_budget
  rcases hn with hn | hn
  · have eleven : 11≤Q.card := by
      by_cases h : P.size=9
      · exact DiskCovering.N29.Lower.Classification.NinePair.eleven_sites (D:=D) M.least M.window M.autonomous M.cap.le
          (by have := M.autonomous.ten; omega) (by omega) (P.size_eq ▸ h)
      · omega
    exact seventeen_28 M hn hb P (by omega) (by omega) (M.all_nonowners (by omega))
  · have cases' : P.size = 9 ∨ P.size = 10 ∨ P.size = 11 := by omega
    rcases cases' with h | h | h
    · have eleven := DiskCovering.N29.Lower.Classification.NinePair.eleven_sites (D:=D) M.least M.window M.autonomous M.cap.le
        (by have := M.autonomous.ten; omega) (by omega) (P.size_eq ▸ h)
      obtain ⟨label,⟨W⟩⟩ := seventeen_nine M hn hb P h ⟨eleven,by omega⟩
      obtain ⟨placement⟩ := W.candidate D.incidences.recurs M.least.covering M.cap.le
      exact (not_le_of_gt M.strict) (Candidate.FlowRoot.placement_radius_le placement M.least.covering.1
        (candidate_nonneg placement))
    · exact seventeen_ten M hn hb P h hnoswitch
    · exact seventeen_eleven M hn hb P h

theorem exhaust (M : Mother D Q) (hnoswitch : ¬ SwitchMatch D) : False := by
  have hlow := M.window.positive_min
  have hhigh := M.window.positive_max
  have hmin := M.rank
  have hmax := M.least.count_le
  have hn : n = 28 ∨ n = 29 := by omega
  have hq := M.autonomous.ten
  have hb : (positiveOwners d).card = 15 ∨ (positiveOwners d).card = 16 ∨
      (positiveOwners d).card = 17 ∨ (positiveOwners d).card = 18 ∨ (positiveOwners d).card = 19 := by omega
  rcases hb with b | b | b | b | b
  · rcases hn with hn | hn
    · obtain ⟨P⟩ := M.autonomous.patch (by omega)
      exact fifteen_28 M hn b P (by rw [P.size_eq]; exact (M.autonomous.shell_counts M.cap.le (by omega)).1 (by omega))
    · have eleven := B15.Classification.FifteenRim.fifteen_block M.autonomous M.cap.le (by omega)
      obtain ⟨P, stokes, outward, _, winding⟩ := M.autonomous.oriented_winding_patch (by omega)
      have k := (B15.Classification.FifteenRim.shell_counts M.autonomous M.cap.le).1 (by omega)
      have d := M.autonomous.shell_lt
      have budget := M.block_budget
      exact fifteen_29 M hn b P ⟨stokes, outward, winding⟩ (by rw [P.size_eq]; omega) eleven
  · obtain ⟨P⟩ := M.autonomous.patch (by omega)
    have hs := nine_shell_min M P (by omega)
    exact sixteen M b P ⟨hs,by rw [P.size_eq]; exact M.autonomous.shell_lt⟩ hn
  · obtain ⟨P⟩ := M.autonomous.patch (by omega)
    exact seventeen M b P hn hnoswitch
  · obtain ⟨P⟩ := M.autonomous.patch (by omega)
    rcases hn with hn | hn
    · exact exclude_28_18 M.autonomous M.window M.least.covering M.cap.le hn b
    · have hs := nine_shell_min M P (by omega)
      have ht := M.autonomous.shell_lt
      rw [← P.size_eq] at ht
      have hq' := M.block_budget
      exact eighteen_29 M hn b P (by omega)
  · have hsum := M.block_budget
    exact exclude_29_19 (D:=D) M.autonomous M.window M.least M.cap.le (by omega) b

end Layers
end
end DiskCovering.N29.Lower.Classification
