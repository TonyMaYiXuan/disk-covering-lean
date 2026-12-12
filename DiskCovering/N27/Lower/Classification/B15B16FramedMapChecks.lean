module

public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N27.Lower.Exact.BoundaryDihedral
public import DiskCovering.N27.Lower.Classification.BoundarySourceRealization

@[expose] public section

/-! Check a source in relative owner coordinates. Absolute angular coordinates are
reintroduced by the proved unordered-endpoint identity at each boundary switch.
Every required face arm still uses the same source center and the same three images. -/
namespace DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks
open DiskCovering.N27.Lower.Residual DiskCovering.N27.Lower.Classification.BoundarySourceRealization DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval

def canonical {B : ℕ} (relative : Fin B → Fin B) (faces : Finset (Finset ℕ)) :
    Residual.SourceGraphMap.Graph B 27 where
  owner := fun i => ![ownerLabel (relative i), ownerLabel (relative (finRotate B i))]
  adjacency := fun a b => faces.checkAny (fun f => decide (a.val ∈ f ∧ b.val ∈ f))

def rodCheck {B : ℕ} (m : Residual.SourceGraphMap.Map 27) (g : Residual.SourceGraphMap.Graph B 27) :
    Hub × ℕ → Bool
  | (.anchor i, v) => if hi : i < B then
      decide (m.center v = g.owner ⟨i, hi⟩ 0 ∨ m.center v = g.owner ⟨i, hi⟩ 1)
    else false
  | (.face f, v) => decide ((∃ j : Fin 3, m.center v = m.image f j) ∧
      ∀ i j : Fin 3, g.Related (m.image f i) (m.image f j))

@[noinline] def check {B : ℕ} (m : Residual.SourceGraphMap.Map 27) (g : Residual.SourceGraphMap.Graph B 27)
    (d : DiskCovering.N27.Lower.Residual.Data) : Bool :=
  d.check && d.geometry.rods.zipIdx.all (fun row =>
    if d.positiveScope = false ∨ 0 < d.weights.getD row.2 0 then rodCheck m g row.1 else true)

private theorem check_valid {B : ℕ} (m : Residual.SourceGraphMap.Map 27)
    (g : Residual.SourceGraphMap.Graph B 27) (d : DiskCovering.N27.Lower.Residual.Data) (h : check m g d = true) :
    m.Valid g d := by
  intro e he
  have hmem : (d.geometry.rods.get e, e.val) ∈ d.geometry.rods.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by
      rw [List.get_eq_getElem, List.getElem?_eq_getElem e.isLt])
  have hr := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ hmem
  have hreq : d.positiveScope = false ∨ 0 < d.weights.getD e.val 0 := he
  change (if d.positiveScope = false ∨ 0 < d.weights.getD e.val 0 then
    rodCheck m g (d.geometry.rods.get e) else true) = true at hr
  rw [ite_eq_left hreq] at hr
  rcases hh : d.geometry.rods.get e with ⟨hub, v⟩
  rw [hh] at hr
  cases hub with
  | anchor i =>
      by_cases hi : i < B
      · exact ⟨⟨i, hi⟩, rfl, of_decide_eq_true (by simpa only [rodCheck, dite_eq_left hi] using hr)⟩
      · simp [rodCheck, hi] at hr
  | face f => exact of_decide_eq_true hr

theorem check_target {B K : ℕ} (m : Residual.SourceGraphMap.Map 27) (d : DiskCovering.N27.Lower.Residual.Data)
    (relative : Fin B → Fin B) (faces : Finset (Finset ℕ)) (absolute : Fin B ≃ Fin B)
    (composite : BoundaryCycleRelabel B K)
    (hcompose : ∀ i, composite.owner i = absolute (relative i))
    (h : check m (canonical relative faces) d = true) :
    m.check (faceGraph absolute composite.frame faces) d = true := by
  have hpre := check_valid m (canonical relative faces) d h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(Bool.and_eq_true_iff.mp h).1, decide_eq_true ?_⟩
  intro e he
  have hp := hpre e he
  rcases hh : d.geometry.rods.get e with ⟨hub, v⟩
  rw [hh] at hp
  cases hub with
  | face f =>
      refine ⟨hp.1, fun i j => ?_⟩
      rcases hp.2 i j with hij | hij
      · exact Or.inl hij
      · right
        obtain ⟨face, hface, hpair⟩ := (Finset.checkAny_eq_true _ _).mp hij
        exact decide_eq_true ⟨face, hface, of_decide_eq_true hpair⟩
  | anchor a =>
      obtain ⟨i, hi, hv⟩ := hp
      refine ⟨i, hi, ?_⟩
      have hinv (j : Fin B) : absolute.symm (composite.owner j) = relative j := by
        rw [hcompose, Equiv.symm_apply_apply]
      change m.center v = ownerLabel (relative i) ∨
        m.center v = ownerLabel (relative (finRotate B i)) at hv
      change m.center v = ownerLabel (absolute.symm (composite.frame.anchor i)) ∨
        m.center v = ownerLabel (absolute.symm (finRotate B (composite.frame.anchor i)))
      rw [← hinv i, ← hinv (finRotate B i)] at hv
      rcases composite.owner_edge i with hpair | hpair
      · simpa only [hpair.1, hpair.2] using hv
      · rw [hpair.1, hpair.2] at hv
        exact hv.symm

theorem dihedral_check {B K : ℕ} (hb : B ≤ 17) (hb3 : 3 ≤ B) (hk : K ≤ 17)
    (m : Residual.SourceGraphMap.Map 27) (d : DiskCovering.N27.Lower.Residual.Data) (outer relative : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data B K)
    (faces : Finset (Finset ℕ))
    (h : check m (canonical (DiskCovering.N27.Lower.Exact.BoundaryDihedral.owner relative) faces) d = true) :
    m.check (faceGraph (DiskCovering.N27.Lower.Exact.BoundaryDihedral.ownerEquiv hb outer)
      (DiskCovering.N27.Lower.Exact.BoundaryDihedral.frame (DiskCovering.N27.Lower.Exact.BoundaryDihedral.compose outer relative)) faces) d = true :=
  check_target m d (DiskCovering.N27.Lower.Exact.BoundaryDihedral.owner relative) faces (DiskCovering.N27.Lower.Exact.BoundaryDihedral.ownerEquiv hb outer)
    (DiskCovering.N27.Lower.Exact.BoundaryDihedral.toBoundary hb hb3 hk (DiskCovering.N27.Lower.Exact.BoundaryDihedral.compose outer relative))
    (DiskCovering.N27.Lower.Exact.BoundaryDihedral.owner_compose hb outer relative) h

end DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks
