module

public import DiskCovering.N30.Lower.B18.Planar.Run
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Marks

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing

open DiskCovering.N30.Lower.Classification Classification.EighteenFan.Dominant.Triangle
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps Classification.ShortSeparator Classification.BoundaryFacePrices
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink B15.PositiveCells.ShellFan
open scoped BigOperators Classical Fin.NatCast

noncomputable section

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {hk : P.size=9} {a b : ℕ} (T : Marking M P hk a b)
variable (whole : originalBlock M.root=interiorSites M.diagram.center)

/-- Shell zero is the first shell of the marked triangle, including for
the clockwise (2,4,3) representative. -/
def shell (k : ℕ) := Classification.TwoFanTours.index hk T.base (k : Fin 9)

def word (i : Fin 9) := Planar.B18Actual.RunGeometry.steps M P whole (Classification.TwoFanTours.index hk T.base i)

def «prefix» (k : ℕ) := ∑ j ∈ Finset.range k, word T whole (j : Fin 9)

def ownerAt (k : ℕ) : Fin M.diagram.B :=
  path M.diagram (Planar.B18Actual.RunGeometry.first M P (shell T 0)) k

private theorem shell_succ (k : ℕ) : shell T (k+1) = finRotate P.size (shell T k) := by
  unfold shell
  rw [← Classification.TwoFanTours.index_next, finRotate_apply, Nat.cast_add, Nat.cast_one]

private theorem after_shell (few : ears M.diagram≤1) (s : Fin P.size) :
    B15.PositiveCells.ShellFan.index M P s =
      path M.diagram (Planar.B18Actual.RunGeometry.first M P s) (Planar.B18Actual.RunGeometry.steps M P whole s) := by
  have h := Planar.B18Actual.RunGeometry.serial_at M P whole few s (width M P whole s) le_rfl
  change serial M P whole s ⟨width M P whole s,_⟩ = _ at h
  rw [last_serial] at h
  exact h

theorem first_owner (few : ears M.diagram≤1) (k : ℕ) :
    Planar.B18Actual.RunGeometry.first M P (shell T k) = ownerAt T («prefix» T whole k) := by
  induction k with
  | zero => simp [«prefix»,ownerAt,path]
  | succ k ih =>
    have prev : previous P (shell T (k+1)) = shell T k := by
      rw [shell_succ]
      exact (finRotate P.size).symm_apply_apply _
    change B15.PositiveCells.ShellFan.index M P (previous P (shell T (k+1))) = _
    rw [prev,after_shell whole few,ih]
    simp only [«prefix»,Finset.sum_range_succ,ownerAt,B15.PositiveCells.ShellFan.path_add,word,shell]

theorem total (hb : M.diagram.B=18) (few : ears M.diagram≤1) : ∑ i,word T whole i = 18 := by
  let e : Fin 9 ≃ Fin P.size := (Equiv.addLeft (T.base.cast hk)).trans (finCongr hk.symm)
  change (∑ i, Planar.B18Actual.RunGeometry.steps M P whole (e i)) = 18
  rw [e.sum_comp]
  simpa only [Planar.B18Actual.RunGeometry.sum_steps,hb] using (runs M P whole few).total

def startIndex (i : Fin 9) : Fin 18 := («prefix» T whole i.val : Fin 18)

theorem next_start (hb : M.diagram.B=18) (few : ears M.diagram≤1) (i : Fin 9) :
    startIndex T whole (i+1) = startIndex T whole i + (word T whole i : Fin 18) := by
  have add (n : ℕ) : «prefix» T whole (n+1) = «prefix» T whole n + word T whole (n : Fin 9) :=
    Finset.sum_range_succ _ _
  have full : «prefix» T whole 9 = 18 := by
    unfold «prefix»
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [Fin.cast_val_eq_self] using total T whole hb few
  by_cases last : i.val=8
  · have ii : i=8 := Fin.ext last
    subst i
    change (0 : Fin 18) = («prefix» T whole 8 : Fin 18) + (word T whole 8 : Fin 18)
    rw [←Nat.cast_add,show word T whole 8=word T whole (8 : ℕ) from rfl,←add 8,full]; decide +kernel
  · have bound : i.val+1<9 := by omega
    have value : (i+1).val=i.val+1 := Nat.mod_eq_of_lt bound
    unfold startIndex
    rw [value,add,Nat.cast_add,Fin.cast_val_eq_self]

theorem cap (hn : M.diagram.m=30) (hb : M.diagram.B=18) (few : ears M.diagram≤1) (i : Fin 9) :
    word T whole i ≤ 4 :=
  (Planar.B18Actual.RunGeometry.prefix_cap M P whole ⟨by omega,hb.le⟩ hn.le few _ _ le_rfl).1

/-- At each shell-shell edge the outside face uses the owner reached by the
entire preceding block, in the same cyclic numbering as its proper prefixes. -/
theorem rim_face (few : ears M.diagram≤1) (k : ℕ) :
    (P.outsideFace (shell T k)).val =
      {P.vertex (shell T k), P.vertex (shell T (k+1)),
       O M.diagram (ownerAt T («prefix» T whole (k+1)))} := by
  have first := first_owner T whole few (k+1)
  have same : previous P (shell T (k+1)) = shell T k := by
    rw [shell_succ]; exact (finRotate P.size).symm_apply_apply _
  change B15.PositiveCells.ShellFan.index M P (previous P (shell T (k+1))) = _ at first
  rw [same] at first
  rw [P.outside_vertices,← first,shell_succ]
  dsimp only [O,B15.PositiveCells.ShellFan.index]
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq]

/-- Every ordinary SOO entry and each paired SOO/OOO entry starts at its
actual owner prefix and has the same two end owners as the original face. -/
theorem face_at (few : ears M.diagram≤1) (k : ℕ) (j : Fin (width M P whole (shell T k))) :
    let D := M.diagram
    let s := shell T k
    let q := ownerAt T («prefix» T whole k + Planar.B18Actual.RunGeometry.offset M P whole s j.val)
    let f := atom M P whole s j
    (jump M P whole s j = 1 ∧ Classification.BoundaryFacePrices.face D q = f ∧ f.val = {P.vertex s,O D q,O D (N D q)}) ∨
      (jump M P whole s j = 2 ∧ Ear D f q ∧
       (Classification.BoundaryFacePrices.face D q).val = {O D q,O D (N D q),O D (N D (N D q))} ∧
       f.val = {P.vertex s,O D q,O D (N D (N D q))}) := by
  dsimp only
  let s := shell T k
  have start := Planar.B18Actual.RunGeometry.serial_at M P whole few s j.val j.isLt.le
  change left M P whole s j = _ at start
  rw [show Planar.B18Actual.RunGeometry.first M P s = _ from first_owner T whole few k] at start
  unfold ownerAt at start ⊢
  rw [B15.PositiveCells.ShellFan.path_add] at start
  have incidence := (atom_incidence M P whole s j).1
  rcases jump_shape M P whole few s j with ⟨one,last,original⟩|⟨two,last,ear⟩
  · rw [last,start] at incidence
    exact Or.inl ⟨one,start ▸ original,incidence⟩
  · rw [last,start] at incidence
    exact Or.inr ⟨two,start ▸ ear,start ▸ triple M.diagram ear.same.symm,incidence⟩

/-- Translation from the ring origin to the eighteen original owner labels. -/
def ownerNumbering (hb : M.diagram.B=18) : Fin 18 ≃ Fin M.diagram.B :=
  (Equiv.addLeft ((Planar.B18Actual.RunGeometry.first M P (shell T 0)).cast hb)).trans (finCongr hb.symm)

theorem owner_number (hb : M.diagram.B=18) (n : ℕ) :
    ownerAt T n = ownerNumbering T hb (n : Fin 18) := by
  apply Fin.ext
  rw [ownerAt,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
  have hmod : ((Planar.B18Actual.RunGeometry.first M P (shell T 0)).val+n)%M.diagram.B=
      ((Planar.B18Actual.RunGeometry.first M P (shell T 0)).val+n)%18 := congrArg (_%·) hb
  rw [hmod]
  change (_ + n) % 18 = (_ + n % 18) % 18
  rw [Nat.add_mod_mod]

/-- The marked port is unique when the owner ring has one ear. All other
physical ports contribute exactly one step, also in the zero-ear case. -/
theorem cut_word (few : ears M.diagram≤1) :
    (ears M.diagram=0 ∧ ∀ i j,jump M P whole i j=1) ∨
      (ears M.diagram=1 ∧ ∃ c : Port M P whole, ∀ i j,
        jump M P whole i j = if (⟨i,j⟩ : Port M P whole)=c then 2 else 1) := by
  have count := Planar.B18Actual.RunGeometry.ear_count M P whole few
  rcases (show ears M.diagram=0 ∨ ears M.diagram=1 by omega) with h|h
  · refine Or.inl ⟨h,?_⟩
    have empty := Finset.card_eq_zero.mp (count.trans h)
    intro i j
    rcases jump_shape M P whole few i j with ⟨one,_⟩|⟨two,_⟩
    · exact one
    · have mem : (⟨i,j⟩ : Port M P whole) ∈ Planar.B18Actual.RunGeometry.marked M P whole :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
      rw [empty] at mem
      exact False.elim (Finset.notMem_empty _ mem)
  · obtain ⟨c,single⟩ := Finset.card_eq_one.mp (count.trans h)
    refine Or.inr ⟨h,c,?_⟩
    intro i j
    have test : jump M P whole i j=2 ↔ (⟨i,j⟩ : Port M P whole)=c := by
      calc
        jump M P whole i j=2 ↔ (⟨i,j⟩ : Port M P whole) ∈ Planar.B18Actual.RunGeometry.marked M P whole := by
          simp [Planar.B18Actual.RunGeometry.marked]
        _ ↔ _ := by rw [single,Finset.mem_singleton]
    by_cases eq : (⟨i,j⟩ : Port M P whole)=c
    · rw [ite_eq_left eq]; exact test.mpr eq
    · rw [ite_eq_right eq]
      exact (jump_shape M P whole few i j).elim And.left (fun two => (eq (test.mp two.1)).elim)

include T in
/-- One and the same actual original circumcenter pays all three legs of an inner face. -/
def innerWitness (j : Fin 13) : M.diagram.Face :=
  Classical.choose (Classification.EighteenFan.Dominant.Triangle.contains T j)

theorem inner_rods (j : Fin 13) (k : Fin 3) :
    sqDist (M.diagram.witness (innerWitness T j))
      (M.diagram.center (siteAt T (Classification.EighteenFan.Dominant.Triangle.face a b j k))) ≤
      M.diagram.rho ^ 2 :=
  M.diagram.witness_rods _ (Classical.choose_spec
    (Classification.EighteenFan.Dominant.Triangle.contains T j) k)

end
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing
