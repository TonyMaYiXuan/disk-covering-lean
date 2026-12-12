module

public import DiskCovering.N29.Lower.B15.SevenPrice
meta import DiskCovering.N29.Lower.B15.SevenPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.LongChords
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow FaceSet PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n} {a : Lifts m}

/-- Both original paths of a true diagonal cannot each have at most
seven shell sides. No monotonicity of the signed increments is needed. -/
theorem seven_cut (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=15)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (i : Fin m) {k l : ℕ} (size : k+l=m) (hk : k≤7) (hl : l≤7)
    (edge : v (B18.K9.Classification.Eighteen.Chord.slot i k)∈neighbors D.labels.1 (v i)) : False := by
  let j:=B18.K9.Classification.Eighteen.Chord.slot i k
  have upper (u : Fin m) {s : ℕ} (h : s≤7) : span a u s<2*Real.pi-139/100 := by
    by_cases eq : s=7
    · exact eq.symm ▸ seven_signed M W cap hb L G u
    by_cases eq6 : s=6
    · subst s
      have A:=six M W cap (by omega) L G u
      norm_num [chordHalf] at A;linarith only [A]
    have cnt : (s:ℝ)≤5 := by exact_mod_cast (show s≤5 by omega)
    have b:=span_abs a (step_limit (D:=D) M W cap L G (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos L M W cap)) u s
    linarith only [le_abs_self (span a u s),cnt,b,Real.pi_gt_d4]
  have full : span a i k+span a j l=2*Real.pi := by rw [←span_add,size,span_full,G.1]
  have left:=upper i hk;have right:=upper j hl
  have h0 : 0≤span a i k := by linarith only [full,right]
  have reach:=Ten.Four.Chord.sharp M W cap hb (L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
    (L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)) edge
  have wrap:=unwrap (by rw [abs_of_nonneg h0];exact left) (Geometry.Basic.VectorAngle.angle_mem_Icc _ _) reach
    (cos_span G (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos L M W cap) i k)
  linarith only [wrap,le_abs_self (span a i k),full,right]

def Locality {m : ℕ} (F : FaceSet n) (v : Fin m→Fin n) :=
  (∀ sz : m=11,∀ i j : Fin 11,v (finCongr sz.symm j)∈neighbors F (v (finCongr sz.symm i)) →
    ∃ k : Fin 4,0<k.val ∧ (j=B18.K9.Classification.Eighteen.Chord.slot i k.val ∨ i=B18.K9.Classification.Eighteen.Chord.slot j k.val)) ∧
  (∀ sz : m=12,∀ i j : Fin 12,v (finCongr sz.symm j)∈neighbors F (v (finCongr sz.symm i)) →
    ∃ k : Fin 5,0<k.val ∧ (j=B18.K9.Classification.Eighteen.Chord.slot i k.val ∨ i=B18.K9.Classification.Eighteen.Chord.slot j k.val))

theorem locality {b : ℕ} {v o : Fin b→Fin n} {a : Lifts b}
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=15)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o) (G : NineGeometry d v a) :
    Locality D.labels.1 v := by
  constructor
  · intro sz;subst b;intro i j e
    change v j∈neighbors D.labels.1 (v i) at e
    have tbl : ∀ i j : Fin 11,(∃ k : Fin 4,0<k.val ∧ (j=B18.K9.Classification.Eighteen.Chord.slot i k.val ∨ i=B18.K9.Classification.Eighteen.Chord.slot j k.val)) ∨
        i=j ∨ ∃ k : Fin 8,k.val≤7 ∧ 11≤k.val+7 ∧ j=B18.K9.Classification.Eighteen.Chord.slot i k.val := by native_decide
    rcases tbl i j with ret|same|⟨k,hi,lo,eq⟩
    · exact ret
    · exact (not_self D.labels.1 (v i) (same.symm ▸ e)).elim
    · exact (seven_cut (k:=k.val) (l:=11-k.val) M W cap hb L G i (by omega) hi (by omega) (eq ▸ e)).elim
  · intro sz;subst b;intro i j e
    change v j∈neighbors D.labels.1 (v i) at e
    have tbl : ∀ i j : Fin 12,(∃ k : Fin 5,0<k.val ∧ (j=B18.K9.Classification.Eighteen.Chord.slot i k.val ∨ i=B18.K9.Classification.Eighteen.Chord.slot j k.val)) ∨
        i=j ∨ ∃ k : Fin 8,k.val≤7 ∧ 12≤k.val+7 ∧ j=B18.K9.Classification.Eighteen.Chord.slot i k.val := by native_decide
    rcases tbl i j with ret|same|⟨k,hi,lo,eq⟩
    · exact ret
    · exact (not_self D.labels.1 (v i) (same.symm ▸ e)).elim
    · exact (seven_cut (k:=k.val) (l:=12-k.val) M W cap hb L G i (by omega) hi (by omega) (eq ▸ e)).elim

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.LongChords
