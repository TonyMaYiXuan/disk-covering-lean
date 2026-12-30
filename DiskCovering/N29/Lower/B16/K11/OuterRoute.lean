module

public import DiskCovering.N29.Lower.B16.K11.PriceSample
public import DiskCovering.N29.Lower.B16.K11.AnchorSample
public import DiskCovering.N29.Lower.B16.K11.PhasePatch
public import DiskCovering.N29.Lower.B16.K11.CoreChoiceGate
public import DiskCovering.N29.Lower.B16.K11.CoreMeshGate
public import DiskCovering.N29.Lower.B16.K11.AreaController
public import DiskCovering.N29.Lower.B16.K11.SpecialRoutes

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (WholeTax)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Basic (cross dot)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open scoped BigOperators Classical
noncomputable section
variable {n k : Nat} [NeZero k] {d : Fin n→Point} {m : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {v o : Fin k→Fin n} {hb : (positiveOwners d).card=16}
def AnchorCosts (i : Id) (z : Node→Point) :=
  (Direct.chargedFloor:ℝ)≤Direct.charge (z∘anchor) ∧ ((anchored i).isSome=true → Direct.cash i=true) ∧
  ((anchored i).isSome=true → ∀ u j : O,u<j →
    let p := Direct.phase (Direct.matrixAt (g i)) u j
    (-(p.cosine:ℝ)*dot (z (anchor u)) (z (anchor j))-(p.sine:ℝ)*cross (z (anchor u)) (z (anchor j))≤(p.intercept:ℝ)))
def Routed {v o : S→Fin n} (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (shape : CoreMesh.Shape) : Prop:=
  ∃ i : Id,retained i ∧ (i≠287 ∧ i≠3779) ∧ (polynomial i).isSome=false ∧ (anchored i).isSome=false ∧ classAt i=3 ∧
    ∃ (b : Bool) (a : S), W.g=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (g i) b a ∧
      ∃ Z : Placed W (g i) b a,Charges (g i) Z.z r ∧ AreaWallet (g i) Z.z r ∧ AnchorCosts i Z.z ∧ Shifted.entry i = none ∧ Joint.Located i ∧ ¬ Shifted.Filled.Covered i ∧ ¬ Shifted.PhasePatch.Covered i ∧ ¬ Shifted.BoundaryPrice.Covered i ∧ Shifted.Controller.High i Z.z ∧ Joint.Choices.AtThreshold i ∧ ¬Screen.finished i ∧ (i=8950 ∨ i=9311) ∧
    (∃ C : SignedCore.Cut.Chart (Z.z∘inn) shape r,(∀ j,EmptyEar.common (g i) j → ¬Ear.present shape (Ear.addr C j)) ∧ (∀ q : Fin 423,
      (Shifted.Chord.item q).entry.word=i →
        ¬SignedCore.Cut.edge shape (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start (Shifted.Chord.item q).start)
          C.back (Shifted.Chord.item q).four) ∧
      (∀ q : Fin 1928,(Shifted.Ears.item q).entry.word=i →
        ¬ (∀ j∈Shifted.Ears.used (Shifted.Ears.item q),Ear.present shape (Ear.addr C j))) ∧
      ∀ q : Fin 221,(Screen.menu q).word=i → ¬Screen.covers (Screen.menu q) shape C.back C.start) ∧
    (shellArea Z.z ≤ (CoreMesh.cost (CoreMesh.source shape):ℝ)*(Root.cap:ℝ)^2 ∧ ∀ j : CoreMesh.Site, 11≤j.val →
      shellArea Z.z ≤ ((13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar.amount shape j:ℚ):ℝ)*(Root.cap:ℝ)^2)

def OnOriginal (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (h : k=11) (atlas : Attached D Q v h) : Prop:=by
  subst k;exact Routed W atlas.index ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore.Physical atlas

set_option maxHeartbeats 600000 in
theorem physical (A : Full D Q v o) (Y : Measured A) (auto : Autonomous d m r D.labels Q)
    (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (h : k=11) (active : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Eleven.Active W.g h)
    (ports : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Physical v h d r) (count : (onBlock D.labels.1 Q).card≤13)
    (identity : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) (tax : WholeTax D) (atlas : Attached D Q v h) : OnOriginal W h atlas:=by
  subst k
  obtain ⟨⟨i,b,a⟩,unpaid,fit⟩:=active
  have hit : W.g=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (g i) b a:=funext fit
  have whereAt : retained i:=unpaid
  have geo:=all_poses i whereAt b a
  obtain ⟨Z⟩:=realize A W Y M (g i) b a geo hit
  have costs:=charged A Y auto M coarse cap none geo hit Z ports
  have areas:=area_wallet A Y auto M cap none geo hit (tiled i whereAt) Z count identity tax
  have no (ok : (polynomial i).isSome=true) : Price.Signed.checkFast i=false:=by
    cases result:Price.Signed.checkFast i with
    | false=>rfl
    | true=>exact (Price.Signed.exclude_of_checkFast ok Z costs areas M.covering.1 cap result).elim
  have noAnchor : (anchored i).isSome=false:=by
    cases h:(anchored i).isSome with
    | false=>rfl
    | true=>exact (Direct.excludes_of_nonnegative h Z costs areas M.covering.1 cap
        (Direct.schurNonnegative i (Direct.all_matrices i h) Z.z)).elim
  have noShift : Shifted.entry i = Option.none := by
    cases eq : Shifted.entry i with
    | none => rfl
    | some x => exact (Shifted.exclude x i (Shifted.entry_good i x eq).2 Z costs areas M cap
        (tiled i whereAt)).elim
  have noPoly : (polynomial i).isSome=false := by
    cases eq : (polynomial i).isSome with
    | false => rfl
    | true =>
      have live : Price.Signed.condition i = true := by simp [Price.Signed.condition,whereAt,eq,noShift]
      exact (Price.Signed.exclude_of_checkFast eq Z costs areas M.covering.1 cap (Price.Signed.original_polynomial i live)).elim
  have noFill : ¬ Shifted.Filled.Covered i := by
    rintro ⟨j,eq⟩
    let e := Shifted.Filled.entry j
    have pass := Shifted.Filled.checked j
    exact Shifted.excludeWith e.src pass.1 e.pose i (eq ▸ pass.2)
      Z costs areas M cap (tiled i whereAt)
  have noPhase : ¬ Shifted.PhasePatch.Covered i := by
    rintro ⟨j,eq⟩
    subst i
    let item := Shifted.PhasePatch.item j
    exact Shifted.PhasePatch.exclude item.1 item.2 (Shifted.PhasePatch.paid j)
      Z costs areas M cap (tiled _ whereAt)
  have noBoundary : ¬ Shifted.BoundaryPrice.Covered i := by
    rintro ⟨j,eq⟩
    subst i
    let item := Shifted.BoundaryPrice.item j
    obtain ⟨credit⟩ := Discount.physical atlas Z M cap identity
    exact Shifted.BoundaryPrice.exclude item.1 item.2 (Shifted.BoundaryPrice.paid j)
      Z costs areas M cap (tiled _ whereAt) credit
  have high : Shifted.Controller.High i Z.z := by
    intro j eq
    subst i
    exact Shifted.Controller.lower (Shifted.Controller.item j) (Shifted.Controller.paid j)
      Z costs areas M cap (tiled _ whereAt)
  have tag : classAt i=3 := by simp [classAt,whereAt,noPoly,noAnchor]
  have trueCore := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore.physical atlas M identity
  obtain ⟨chart,names⟩ := SignedCore.Cut.chart atlas Z M cap areas trueCore
  have noChord (q : Fin 423) (eq : (Shifted.Chord.item q).entry.word=i) :
      ¬SignedCore.Cut.edge atlas.index (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin chart.back chart.start (Shifted.Chord.item q).start)
        chart.back (Shifted.Chord.item q).four := by
    intro observed
    subst i
    let s := Shifted.Chord.item q
    exact Shifted.Chord.excludes s (Shifted.Chord.paid q) Z costs areas M cap (tiled _ whereAt)
      (SignedCore.Cut.observed chart s.start s.four observed)
  have noEars (q : Fin 1928) (eq : (Shifted.Ears.item q).entry.word=i) :
      ¬ (∀ j∈Shifted.Ears.used (Shifted.Ears.item q),Ear.present atlas.index (Ear.addr chart j)) := by
    intro observed
    subst i
    let s := Shifted.Ears.item q
    exact Shifted.Ears.excludes s (Shifted.Ears.paid q) Z costs areas M cap (tiled _ whereAt) chart observed
  have budgets := CoreMesh.physical atlas Z M cap identity
  have survive (q : Fin 221) (eq : (Screen.menu q).word=i) :
      ¬Screen.covers (Screen.menu q) atlas.index chart.back chart.start := by
    subst i
    exact Screen.excludes _ (Screen.bound q) Z M.covering.1 cap chart high noChord noEars
      (EmptyEar.physical atlas Z chart names) budgets
  have unfinished : ¬Screen.finished i := by
    intro full
    obtain ⟨q,eq,cover⟩:=Screen.select full
    exact survive q eq (cover _ _ _)
  have last : i=8950 ∨ i=9311 := by
    rcases Terminal.last_words i tag noShift noFill noPhase noBoundary with first|second|⟨q,eq⟩
    · exact Or.inl first
    · exact Or.inr second
    · obtain gone|found := Terminal.routed q atlas.index chart.back chart.start
      · exact (survive q eq gone).elim
      · let p := Terminal.pick (Terminal.table q) atlas.index chart.back chart.start
        let row := Shifted.Sector.item p.1
        change row.ear.entry.word=(Screen.menu q).word ∧ Shifted.Sector.location row atlas.index chart.back chart.start p.2 at found
        have exclude (receipt : Shifted.Sector.Receipt) (paid : Shifted.Sector.check receipt=true)
            (swap : Bool) (atWord : receipt.ear.entry.word=i)
            (seen : Shifted.Sector.location receipt atlas.index chart.back chart.start swap) : False := by
          subst atWord
          exact Shifted.Sector.excludes receipt paid Z costs areas M cap (tiled _ whereAt) chart swap seen
        exact (exclude row (Shifted.Sector.paid p.1) p.2 (found.1.trans eq) found.2).elim
  refine ⟨?_,trueCore⟩
  exact ⟨i,whereAt,Price.remainder i no,noPoly,noAnchor,tag,b,a,hit,Z,costs,areas,
    ⟨Direct.charged Z.order,Direct.cash_paid i,Direct.angles Z M.covering.1 cap⟩,
    noShift, Joint.Schedule.original i (by simp [Joint.live,tag,noShift]),noFill,noPhase,noBoundary,high,Joint.Choices.original i,unfinished,last,⟨chart,EmptyEar.physical atlas Z chart names,noChord,noEars,survive⟩,budgets⟩
/-- The two genuine mobile exterior words complete the original B16 eleven-shell exclusion. -/
theorem eliminate_at (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (h : k=11) (atlas : Attached D Q v h)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (placed : OnOriginal W h atlas) : False := by
  subst k
  change Routed W atlas.index ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore.Physical atlas at placed
  obtain ⟨i,live,_,_,_,_,fl,start,_,Z,fees,areas,_,_,_,_,_,_,_,_,_,last,⟨C,empty,_⟩,_⟩:=placed.1
  rcases last with first|second
  · subst i
    exact Last.rules true _ (Last.bound true) Z fees areas M cap (tiled _ live) C empty
      (Last.covered true atlas.index C.back C.start)
  · subst i
    exact Last.rules false _ (Last.bound false) Z fees areas M cap (tiled _ live) C empty
      (Last.covered false atlas.index C.back C.start)

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
