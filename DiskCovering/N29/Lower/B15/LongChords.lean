module

public import DiskCovering.N29.Lower.B15.Four.Chord

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.LongChords
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow FaceSet PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n} {a : Lifts m}

theorem six (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card≤18)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (i : Fin m) : span a i 6<2*Real.pi-2*(chordHalf:ℝ) := by
  have pos:=DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos L M W cap
  let tag (j : Fin 6) : ↥(positiveOwners d):=⟨o (B18.K9.Classification.Eighteen.Chord.slot i j.val),L.2.2.1 _⟩
  by_cases distinct : Function.Injective tag
  · let δ:=fun j : Fin 6=>(a (B18.K9.Classification.Eighteen.Chord.slot i j.val)).val
    have bound:=six_face_angles D M W cap hb tag distinct δ fun j=>by
      apply (le_abs_self _).trans
      rw [lift_angle G pos]
      exact face_step D M W cap (L.2.2.1 _) (L.2.2.2 _)
    have eq : ∑ j,δ j=span a i 6 := by rw [span,←Fin.sum_univ_eq_sum_range]
    linarith only [eq,bound]
  · have coll : ∃ j k : Fin 6,tag j=tag k ∧ j≠k := by
      by_contra! h;exact distinct (fun {j k} eq=>h j k eq)
    obtain ⟨j,k,eq,ne⟩:=coll
    have b : span a i 6≤122/100+4*(82/100) := by
      rcases lt_or_gt_of_ne ne with p|p
      · exact repeated_six (D:=D) M W cap L G pos i p (congrArg Subtype.val eq.symm)
      · exact repeated_six (D:=D) M W cap L G pos i p (congrArg Subtype.val eq)
    norm_num [chordHalf] at b ⊢;linarith only [b,Real.pi_gt_d4]

theorem span_full (a : Lifts m) (i : Fin m) : span a i m=∑ j,(a j).val := by
  let perm:=Equiv.addLeft i
  have eq (j : Fin m) : B18.K9.Classification.Eighteen.Chord.slot i j.val=perm j := Fin.ext rfl
  unfold span
  rw [←Fin.sum_univ_eq_sum_range (fun j => (a (B18.K9.Classification.Eighteen.Chord.slot i j)).val) m]
  simp_rw [eq]
  exact Equiv.sum_comp perm (fun j : Fin m => (a j).val)

theorem obstruct (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card≤18)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (i : Fin m) {k l : ℕ} (size : k+l=m) (hk : k≤6) (hl : l≤6)
    (edge : v (B18.K9.Classification.Eighteen.Chord.slot i k)∈neighbors D.labels.1 (v i)) : False := by
  let j:=B18.K9.Classification.Eighteen.Chord.slot i k
  have pos:=DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos L M W cap
  have upper (u : Fin m) {s : ℕ} (h : s≤6) : span a u s<2*Real.pi-2*(chordHalf:ℝ) := by
    by_cases eq : s=6
    · exact eq.symm ▸ six M W cap hb L G u
    have h5 : (s:ℝ)≤5:=by exact_mod_cast (show s≤5 by omega)
    have crude:=span_abs a (step_limit (D:=D) M W cap L G pos) u s
    norm_num [chordHalf] at crude ⊢
    linarith only [h5,crude,le_abs_self (span a u s),Real.pi_gt_d4]
  have full : span a i k+span a j l=2*Real.pi := by rw [←span_add,size,span_full,G.1]
  have left:=upper i hk;have right:=upper j hl
  have h0 : 0≤span a i k := by norm_num [chordHalf] at right;linarith only [full,right]
  have reach := chord_angle M W cap
    (L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)) (L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)) edge
  have wrap:=unwrap (by rw [abs_of_nonneg h0];exact left) (Geometry.Basic.VectorAngle.angle_mem_Icc _ _) reach (cos_span G pos i k)
  linarith only [full,wrap,le_abs_self (span a i k),right]

def Avoid {n m : ℕ} (F : FaceSet n) (v : Fin m→Fin n) :=
  (∀ sz : m=11,∀ i : Fin 11,v (finCongr sz.symm (B18.K9.Classification.Eighteen.Chord.slot i 5))∉neighbors F (v (finCongr sz.symm i))) ∧
  (∀ sz : m=12,∀ i : Fin 12,v (finCongr sz.symm (B18.K9.Classification.Eighteen.Chord.slot i 6))∉neighbors F (v (finCongr sz.symm i)))

theorem original {b : ℕ} {v o : Fin b→Fin n} {a : Lifts b}
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=15)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o) (G : NineGeometry d v a) :
    Avoid D.labels.1 v := by
  constructor
  · intro sz;subst b;intro i edge
    exact obstruct (l:=6) M W cap (by omega) L G i (by decide) (by decide) (by decide) edge
  · intro sz;subst b;intro i edge
    exact obstruct (l:=6) M W cap (by omega) L G i (by decide) (by decide) (by decide) edge

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.LongChords
