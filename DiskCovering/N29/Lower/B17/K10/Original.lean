module

public import DiskCovering.N29.Lower.B17.Bridge.Certified
public import DiskCovering.N29.Lower.B17.DeepDegree
public import DiskCovering.N29.Lower.B17.K10.TwoEarChords
public import DiskCovering.N29.Lower.B17.K10.RatioRows
public import DiskCovering.N29.Lower.B17.K10.BridgeChain
public import DiskCovering.N29.Lower.Residual.Twelve.Exterior

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open Geometry.Basic (length length_vsub_swap length_vsub_triangle)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Marked Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def Parent (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17) (z : Fin n) : Prop :=
  ∃ p∈shell Q (positiveOwners d) D.labels.1,Q.filter (fun i => i∈neighbors D.labels.1 z)={p} ∧
      (sideFaces D.labels.1 (positiveOwners d) z).card+2=(neighbors D.labels.1 z).card ∧
      Bridge.Classification.SeventeenBridgeCorner.Remaining D hb z p ∧
      (Bridge.Classification.SeventeenBridgeCorner.Star D z p ∧ Bridge.Classification.SeventeenBridgeCorner.RemainingAngle D z p) ∧
      Bridge.Classification.SeventeenBridgeCorner.Shell.Budget D Q z p ∧ Bridge.Classification.SeventeenBridgeCorner.Budget D hb z p ∧ Bridge.Classification.SeventeenBridgeCorner.PathBudget D hb z p ∧ Bridge.Classification.SeventeenBridgeCorner.Dynamics.LocalFailure D hb z p ∧ Bridge.Classification.SeventeenBridgeCorner.Dynamics.Reduced D hb z p ∧
      Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.Address D hb z ∧ Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.Known D hb z p ∧ ∃ l∈positiveOwners d,∃ h∈positiveOwners d,l≠h ∧
        ({z,p,l}:Finset (Fin n))∈D.labels.1 ∧ ({z,p,h}:Finset (Fin n))∈D.labels.1

def Outside (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17) : Prop :=
  ∃ z b : Fin n,rest (positiveOwners d) Q={z} ∧ Q \ shell Q (positiveOwners d) D.labels.1={b} ∧
    OneDeep d r b ∧ 5≤(neighbors D.labels.1 b).card ∧
    3≤((positiveOwners d).filter (fun i => i∈neighbors D.labels.1 z)).card ∧
    2≤(sideFaces D.labels.1 (positiveOwners d) z).card ∧
    (Q.filter (fun i => i∈neighbors D.labels.1 z)).card≤1 ∧
    Parent D Q hb z

/-- The actual eleven-site block picks one of the six checked bridge paths. -/
theorem outside_excluded {hb : (positiveOwners d).card=17} (h : Outside D Q hb) : False := by
  obtain ⟨z, b, rest, deep, one, degree, owners, sides, attachment, parent⟩ := h
  obtain ⟨p, onShell, unique, mass, star, angle, shellBudget, cornerBudget, pathBudget,
    failure, reduced, address, remaining⟩ := parent
  exact Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.reject_all address
    Bridge.Classification.SeventeenBridgeCorner.Dynamics.Certified.six_witnesses

theorem outside (D : PhysicalDiagram d mark r) (A : Autonomous d mark r D.labels Q) (L : CappedMinimum 29 n r d)
    (W : CountWindow d r) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hs : P.size=10) (hn : n=29) (hb : (positiveOwners d).card=17) (q : Q.card=11) : Outside D Q hb := by
  obtain ⟨z,only⟩ := sole_site A hn hb q
  let O := positiveOwners d
  let S := shell Q O D.labels.1
  have s : S.card=10 := P.size_eq.symm.trans hs
  have c := Finset.card_sdiff_add_card_eq_card (show S⊆Q from Finset.filter_subset _ _)
  obtain ⟨b,core⟩ := Finset.card_eq_one.mp (show (Q \ S).card=1 by omega)
  have zrest : z∈rest (positiveOwners d) Q := only.symm ▸ Finset.mem_singleton_self _
  have sides := three_owners_two_sides A only
  have zrad : 1-3*r≤length (d z) := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<((positiveOwners d).filter (fun i => i∈neighbors D.labels.1 z)).card by omega)
    obtain ⟨owner,leg⟩ := Finset.mem_filter.mp hj
    have t := length_vsub_triangle (d j) (d z) (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (d j) _] at t
    linarith only [DiskCovering.N29.Lower.Classification.NineDisk.far L.covering.1 j (W.positive_touch owner),t,edge_length D L.covering leg]
  have one := original_one_deep L.covering cap (j:=b) (fun i ne => by
    rcases site_cases z only i with l|o|eq
    · apply Or.inr;apply shell_lower D L.covering W
      by_contra out
      have mem : i∈({b}:Finset (Fin n)) := core ▸ Finset.mem_sdiff.mpr ⟨l,out⟩
      exact ne (Finset.mem_singleton.mp mem)
    · exact Or.inl (W.positive_touch o)
    · exact Or.inr (eq ▸ zrad))
  have short : BridgeEars.short D hb := fun i j edge => DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb L coarse cap hn.le edge
  have promote (w : ∃ p∈Q,Q.filter (fun i => i∈neighbors D.labels.1 z)={p}) : Parent D Q hb z := by
    obtain ⟨p,pq,parent⟩ := w
    obtain ⟨shell,mass,faces⟩ := parent_faces A only parent
    have zo : z∉positiveOwners d := fun h => (Finset.mem_sdiff.mp zrest).2 (Finset.mem_union_right _ h)
    have po := Finset.disjoint_left.mp A.nonowners pq
    have pn := (Finset.mem_filter.mp (parent.symm ▸ Finset.mem_singleton_self p)).2
    have zp : z≠p := fun e => not_self _ _ (e.symm ▸ pn)
    have chart := DiskCovering.N29.Lower.B17.Classification.SeventeenFiveExit.shorten D hb L coarse cap hn.le zo
      (BridgeChain.original D A only parent hb L.covering cap short)
    have small := DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Exit.shorten D hb L coarse cap hn.le zo po zp chart
    have paid := Bridge.Classification.SeventeenBridgeCorner.Price.original D hb L cap zo po zp small
    have ledger := Bridge.Classification.SeventeenBridgeCorner.original_ledger D hb L zo po zp paid
    have angles := Bridge.Classification.SeventeenBridgeCorner.remaining_angle D hb L hn P A short zo po zp mass
    have bound := Bridge.Classification.SeventeenBridgeCorner.Shell.original D hb P hs q A L cap hn short only parent
    have clipped := (K11.Classification.SeventeenEleven.Ear.enumerate D hb P A short).1
    have paths := Bridge.Classification.SeventeenBridgeCorner.original_paths D hb L zo po clipped (Bridge.Classification.SeventeenBridgeCorner.outer_count D hb P A short) ledger angles.2 bound
    have fail := Bridge.Classification.SeventeenBridgeCorner.Dynamics.original_failure D hb L coarse cap hn.le zo ledger paths
    exact ⟨p,shell,parent,mass,ledger,angles,bound,
      Bridge.Classification.SeventeenBridgeCorner.original_budget D hb zo po clipped ledger angles.2 bound,
      paths,fail,Bridge.Classification.SeventeenBridgeCorner.Dynamics.reduced D hb L coarse cap fail,
      Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.actual_address D hb L coarse cap hn.le zo po clipped (Bridge.Classification.SeventeenBridgeCorner.outer_count D hb P A short) ledger angles.2 bound,
      Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.actual_known D hb L coarse cap zo clipped ledger,faces⟩
  have bound := unique_attachment A zrest
  exact ⟨z,b,only,core,one,DiskCovering.N29.Lower.B17.Classification.SeventeenDeepDegree.single L W cap one,sides.1,sides.2,bound,
    promote (BridgeEars.parent D hb A P only short)⟩

def Inner (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) : Prop :=
  ∃ x y : Fin n,x≠y ∧ Q \ shell Q (positiveOwners d) D.labels.1={x,y} ∧
    Pair d D.labels.1 x y ∧ (y∉neighbors D.labels.1 x → Unmarked D Q x y) ∧
    (((K11.Classification.SeventeenEleven.eccentricity:ℝ)<length (K11.Classification.SeventeenEleven.scaled d x)) →
      length (K11.Classification.SeventeenEleven.scaled d x)*length (K11.Classification.SeventeenEleven.scaled d y)≤1-(testR:ℝ)^2 ∧
      length (K11.Classification.SeventeenEleven.scaled d x)+length (K11.Classification.SeventeenEleven.scaled d y)<2) ∧
    (y∈neighbors D.labels.1 x ∨ (5≤(neighbors D.labels.1 x).card ∧
      (length (K11.Classification.SeventeenEleven.scaled d y)≤(K11.Classification.SeventeenEleven.eccentricity:ℝ) → 5≤(neighbors D.labels.1 y).card))) ∧
    (∀ p : Point,length p≤(testR:ℝ) → sqDist p (K11.Classification.SeventeenEleven.scaled d x)<1 ∨ sqDist p (K11.Classification.SeventeenEleven.scaled d y)<1) ∧
    ∀ b∈({x,y}:Finset (Fin n)),4≤(neighbors D.labels.1 b).card ∧
      ((onBlock D.labels.1 Q).filter (fun f => b∈f)).card=(neighbors D.labels.1 b).card

theorem inner (D : PhysicalDiagram d mark r) (A : Autonomous d mark r D.labels Q) (L : CappedMinimum 29 n r d)
    (W : CountWindow d r) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hs : P.size=10) (q : Q.card=12) (full : Q=Finset.univ \ positiveOwners d) : Inner D Q := by
  let S := shell Q (positiveOwners d) D.labels.1
  have sz : S.card=10 := P.size_eq.symm.trans hs
  have cnt := Finset.card_sdiff_add_card_eq_card (show S⊆Q from Finset.filter_subset _ _)
  obtain ⟨x,y,ne,deep⟩ := Finset.card_eq_two.mp (show (Q \ S).card=2 by omega)
  have all : Q∪positiveOwners d=Finset.univ := by
    rw [full]; ext i; simp
  have build {x y : Fin n} (xy : x≠y) (eq : Q \ S={x,y})
      (order : length (K11.Classification.SeventeenEleven.scaled d x)≤length (K11.Classification.SeventeenEleven.scaled d y)) : Inner D Q := by
    have pair := physical_pair D L W cap xy full eq order
    refine ⟨x,y,xy,eq,pair,unmarked L W coarse cap xy full eq pair,product_of_original L W cap full eq pair,DiskCovering.N29.Lower.B17.Classification.SeventeenDeepDegree.pair L W cap full eq pair,fun p hp => inner_disk D L W cap full eq hp,?_⟩
    intro b mem
    exact B18.Classification.Eighteen.Chord.block_degree D A all (eq.symm ▸ mem)
  rcases le_total (length (K11.Classification.SeventeenEleven.scaled d x)) (length (K11.Classification.SeventeenEleven.scaled d y)) with ord|ord
  · exact build ne deep ord
  · exact build ne.symm (by simpa [Finset.pair_comm] using deep) ord
def Adjacent (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) : Prop :=
  ∃ x y : Fin n,x≠y ∧ Q \ shell Q (positiveOwners d) D.labels.1={x,y} ∧ Pair d D.labels.1 x y ∧ y∈neighbors D.labels.1 x ∧
    length (K11.Classification.SeventeenEleven.scaled d y)<(shellR:ℝ) ∧ CompactGeometry D Q x y ∧ DeepStars D Q x y ∧ CompleteStars D Q x y ∧ FourStarFeasibility D x y ∧
      TwoEarDegrees D x y ∧ RatioSector D x y ∧ Ratio.ActualRows D x y ∧ TwoEarChords D x y ∧
      ∀ (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=10),CoreAddresses D Q P hs x y

theorem adjacent_of_inner {fuel : K11.Classification.SeventeenEleven.Domain.Fuel} (gate : K11.Classification.SeventeenEleven.Domain.Certified fuel)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (n29 : n=29) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=10) (qsize : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) (original : Inner D Q) : Adjacent D Q := by
  obtain ⟨x,y,ne,deep,p,unmarked,rest⟩ := original
  obtain ⟨adj,above⟩ := compact_pair gate A M W coarse cap n29 hb P hs qsize full ne deep p
  have stars := deep_stars P A hs qsize full ne deep adj
  have short : BridgeEars.short D hb := fun i j edge => DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap n29.le edge
  have four:=four_feasibility A P M cap n29 hb short deep
  have ratioDomain:=original_ratio M W cap ne full deep p
  exact ⟨x,y,ne,deep,p,adj,above,compact_geometry M W cap ne full deep p adj above,stars,complete_stars M A cap n29 hb full deep adj,
    four,two_ear_degrees A M P n29 coarse cap four,ratioDomain,Ratio.actual M ne ratioDomain,
    two_ear_chords M A P n29 coarse cap ne deep adj p ratioDomain,
    fun patch size => original_core_addresses patch size ne deep stars⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
