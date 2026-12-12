module

public import DiskCovering.N29.Lower.B15.K11.RingNetwork

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O)
open DiskCovering.Energy.Graph (weightedEnergy)
open DiskCovering.Energy DiskCovering.Energy.Graph
open Bridge.Classification.FifteenBridgeTrace.RunBook.Plain (low scale)
open Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.Net (mask mode ordered_phases whole_circle)
open scoped BigOperators Classical
noncomputable section
abbrev Triple := Site×Site×Site
abbrev Table := Vector Triple 26
abbrev Weights := Vector ℕ 108

def prices (i : Id) : Weights :=
  let n := (price i).toNat
  Vector.ofFn fun j => (rodPrices.getD (108*n+j.val) 0).toNat

def row (t : Triple) : Finset Site := {t.1,t.2.1,t.2.2}
def table (i : Id) : Table := Vector.ofFn fun j =>
  let n := (faceCodes.getD (26*i.val+j.val) 0).toNat
  (⟨n%26,by omega⟩,⟨n/26%26,by omega⟩,⟨n/676%26,by omega⟩)
def edge (t : Table) (e : Net.E) : Net.Node×Net.Node :=
  if h : e.val<78 then
    let f : Fin 26 := ⟨e.val/3,by omega⟩
    let a := t.get f
    (Net.site (if e.val%3=0 then a.1 else if e.val%3=1 then a.2.1 else a.2.2),Net.witness f)
  else
    let i : O := ⟨(e.val-78)/2,by omega⟩
    (Net.site (outside (if (e.val-78)%2=0 then i else i+1)),Net.anchor i)
def money (w : Weights) (e : Net.E) : ℤ := (w.get e*scale:ℕ)
def pivots := (List.range 52).reverse.map (·+15)
def input (t : Table) (w : Weights) := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (Net.graph (edge t) (money w))
def terminal (t : Table) (w : Weights) := (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached (n:=67) pivots (input t w)).getD #[]
def keep (a : Array (Array ℤ)) (p : Net.Pair) :=
  if p.1<p.2 then (a.getD p.1.val #[]).getD p.2.val 0 else 0
def limit (w : Weights) : ℚ := (∑ e : Net.E,(money w e:ℚ))*Root.cap^2
def cert (t : Table) (w : Weights) (a : Array (Array ℤ)) : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 67 where
  boundary := 15
  pivots := pivots
  input := input t w
  output := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (Net.graph Net.boundary (keep a))
def checked (i : Id) : Bool :=
  let g := gAt i
  let t := table i
  let w := prices i
  let a := terminal t w
  decide (0≤price i ∧ price i<153 ∧ ∀ j,row (t.get j)∈centers g) &&
  (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 52 (cert t w a) &&
    decide ((∀ p,0≤keep a p) ∧ ∀ u v : O,limit w+1≤∑ p : Net.Pair,
      2*(keep a p:ℚ)*low (mode p) (mask p u) (mask p v)))

private def place {g : S→ℕ} {r : ℝ} (B : Placement g r) (w : Fin 26→Point) (k : Net.Node) :=
  if h : k.val<15 then B.anchor ⟨k.val,h⟩ else if h' : k.val<41 then B.center ⟨k.val-15,by omega⟩
  else w ⟨k.val-41,by omega⟩

theorem physical {g : S→ℕ} {r : ℝ} (B : Placement g r) (t : Table)
    (orig : ∀ j,row (t.get j)∈centers g) :
    ∃ z : Net.Node→Point,(∀ j,z (Net.anchor j)=B.anchor j) ∧ (∀ j,z (Net.site j)=B.center j) ∧
      ∀ e,sqDist (z (edge t e).1) (z (edge t e).2)≤r^2 := by
  have each (j : Fin 26) := B.face (row (t.get j)) (orig j)
  choose p cost using each
  let z := place B p
  have qa (i) : z (Net.anchor i)=B.anchor i := by simp [z,place,Net.anchor,i.isLt]
  have cen (i : Fin 26) : z (Net.site i)=B.center i := by
    have low : ¬15+i.val<15 := by omega
    have high : 15+i.val<41 := by omega
    simp only [z,place,Net.site,low,high,dite_false,dite_true,Nat.add_sub_cancel_left,Fin.eta]
  have wit (i : Fin 26) : z (Net.witness i)=p i := by
    have low : ¬41+i.val<15 := by omega
    have high : ¬41+i.val<41 := by omega
    simp only [z,place,Net.witness,low,high,dite_false,Nat.add_sub_cancel_left,Fin.eta]
  have rods (e : Net.E) : sqDist (z (edge t e).1) (z (edge t e).2)≤r^2 := by
    unfold edge
    split
    · dsimp only
      simp only [cen,wit]
      apply cost
      split_ifs <;> simp [row]
    · dsimp only
      simp only [cen,qa]
      split
      · exact (B.seam _).1
      · exact (B.seam _).2
  exact ⟨z,qa,cen,rods⟩

/-- The positive rod network bound on a physically realized eleven-shell annulus, for an arbitrary
retained price vector and its checked 52-site elimination. -/
theorem network_budget {g : S→ℕ} {r : ℝ} (B : Placement g r) (t : Table) (w : Weights)
    (a : Array (Array ℤ)) (orig : ∀ j,row (t.get j)∈centers g)
    (net : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 52 (cert t w a)=true) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) :
    (∑ p : Net.Pair,(keep a p:ℝ)*sqDist (B.anchor p.1) (B.anchor p.2))≤(limit w:ℝ) := by
  obtain ⟨z,qa,_,rods⟩ := physical B t orig
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at net
  have cut := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound (cert t w a) net z z (fun _ _ => rfl)
  have bound : weightedEnergy Net.boundary (fun p => (keep a p:ℝ)) z≤weightedEnergy (edge t) (fun e => (money w e:ℝ)) z := by
    simpa only [cert,input,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,Net.graph_cast,networkEnergy_edgeNetwork] using cut
  have pay : weightedEnergy (edge t) (fun e => (money w e:ℝ)) z≤(limit w:ℝ) := by
    unfold weightedEnergy limit
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left ((rods e).trans (pow_le_pow_left₀ hr hu 2))
    unfold money;positivity
  have upper := bound.trans pay
  change (∑ p : Net.Pair,(keep a p:ℝ)*sqDist (z (Net.anchor p.1)) (z (Net.anchor p.2)))≤_ at upper
  simp only [qa] at upper
  exact upper

theorem exclude {g : S→ℕ} {r : ℝ} (B : Placement g r) (id : Id) (same : g=gAt id)
    (ok : checked id=true) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : False := by
  subst g
  let g := gAt id
  let t := table id
  let w := prices id
  let a := terminal t w
  obtain ⟨src,yes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨net,charge⟩ := Bool.and_eq_true_iff.mp yes
  have orig := (of_decide_eq_true src).2.2
  obtain ⟨pos,coeff⟩ := of_decide_eq_true charge
  obtain ⟨base,phase⟩ := ordered_phases B.order
  have lo := whole_circle (keep a) (limit w) pos (fun p hp => by simp [keep,hp]) coeff
    B.order.degree_one (fun i => ⟨B.order.nonnegative i,B.order.capped i⟩) B.anchor phase
  exact lo.not_ge (network_budget B t w a orig net hr hu)

def entryCheck (i : Id) : Bool :=
  decide (transports i) && (if 0 ≤ price i then checked i else true)

def priceRange (lo width : Nat) : Bool := (List.range width).all fun d =>
  if h : lo+d < 426 then entryCheck ⟨lo+d,h⟩ else false

theorem range_at {lo width : Nat} (ok : priceRange lo width = true) (i : Id)
    (left : lo ≤ i.val) (right : i.val < lo+width) : entryCheck i = true := by
  have d : i.val-lo < width := by omega
  have h := List.all_eq_true.mp ok (i.val-lo) (List.mem_range.mpr d)
  have eq : lo+(i.val-lo) = i.val := by omega
  have hi : lo+(i.val-lo) < 426 := by rw [eq]; exact i.isLt
  simp only [dite_eq_left hi] at h
  exact (show (⟨lo+(i.val-lo),hi⟩ : Id) = i from Fin.ext eq) ▸ h

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings
