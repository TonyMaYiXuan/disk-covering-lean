module

public import DiskCovering.N29.Lower.B16.DeepFourLocation
meta import DiskCovering.N29.Lower.B16.DeepFourLocation

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B17.K10.Classification.SeventeenTen DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
noncomputable section
variable {n k:ℕ} [NeZero k] {r:ℝ} {d:Fin n→Point} {mark:Fin n→Rim} {D:PhysicalDiagram d mark r}
variable {Q:Finset (Fin n)} {v o:Fin k→Fin n}
def Loss (D:PhysicalDiagram d mark r) (G:FaceSet n) (amount:ℝ):Prop:=
  ∀ T:Orientation D.labels,(∀ f,0<tripleArea d (T.val f)) →
    (∑ f∈G,raw T d f)≤((G.card:ℝ)*(faceCap:ℝ)-amount)*r^2

omit [NeZero k] in
/-- One interior opposite pays into the central disk, while all four distinct opposite
triangles pay into the central disk together with its shell-side faces. -/
theorem observations (P:ShellPatch (positiveOwners d) Q D.labels.1) (size:P.size=10∨P.size=11∨P.size=12)
    (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (M:CappedMinimum 29 n r d) (A:Autonomous d mark r D.labels Q)
    (R:Full D Q v o) {x:Fin n} (deep:x∈B15.Classification.FifteenOuter.deep D Q) (deg:(neighbors D.labels.1 x).card=4) :
    Loss D (onBlock D.labels.1 Q) (133/100) ∧ Loss D (band D Q v o) (179/100) ∧
    Loss D D.labels.1 (179/100) := by
  have no:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  obtain ⟨S⟩:=paired_star M A deep
  obtain ⟨J⟩:=DiskCovering.N29.Lower.Classification.FourLink.ordered D no deg
  obtain ⟨a,inside⟩:=nonrim P size J
  have central:StarSet D x⊆onBlock D.labels.1 Q:=by
    intro f m;obtain ⟨known,hit⟩:=Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨known,B.incident_in A deep known hit⟩
  have known:band D Q v o⊆D.labels.1:=by
    intro f m;rcases Finset.mem_union.mp m with a|b
    · exact (Finset.mem_filter.mp a).1
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp b;exact R.shellFaces i
  have cb:onBlock D.labels.1 Q⊆band D Q v o:=Finset.subset_union_left
  have rows (i:Fin 4):adjacentRow J S i∈band D Q v o:=by
    let t:=starAt (D:=D) J i
    have xi (j:Fin 4):J.label j≠x:=fun h=>not_self _ x (h ▸ J.adjacent j)
    have diff:J.label i≠J.label (i+1):=J.label.injective.ne ((by native_decide:∀ i:Fin 4,i≠i+1) i)
    have e:({J.label i,J.label (i+1)}:Finset (Fin n))⊆t.val.erase x:=by
      intro j hj
      have mem : j∈t.val := by
        change j∈DiskCovering.N29.Lower.Classification.FourLink.faceAt J i
        exact Finset.mem_insert_of_mem hj
      refine Finset.mem_erase.mpr ⟨?_,mem⟩
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact xi i
      · obtain rfl := Finset.mem_singleton.mp h
        exact xi (i+1)
    have eq: t.val⊆Q:=(Finset.mem_filter.mp (central t.property)).2
    have both:=e.trans (S.shared t)
    have q:=e.trans ((Finset.erase_subset _ _).trans eq)
    exact lies_in_band A R (S.actual t) (q (by simp)) (q (by simp)) diff (both (by simp)) (both (by simp))
  have all:StarSet D x ∪ Finset.univ.image (adjacentRow J S)⊆band D Q v o:=by
    apply Finset.union_subset (central.trans cb)
    rintro f m;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m;exact rows i
  have one:StarSet D x ∪ ({a}:Finset (Fin 4)).image (adjacentRow J S)⊆onBlock D.labels.1 Q:=by
    apply Finset.union_subset central
    simpa using internal_opposite P B A deep J S inside
  have weaken (p:Finset (Fin 4)) (G:FaceSet n) (sub:G⊆D.labels.1) (inc:StarSet D x∪p.image (adjacentRow J S)⊆G)
      (c:ℝ) (budget:c≤4*(faceCap:ℝ)-4+p.card*((faceCap:ℝ)-2301/2000)) : Loss D G c:=by
    intro T pos
    exact (original_subset S M T pos no deg J p G sub inc).trans
      (mul_le_mul_of_nonneg_right (by linarith only [budget]) (sq_nonneg r))
  exact ⟨weaken {a} _ (Finset.filter_subset _ _) one _ (by norm_num [faceCap]),
    weaken Finset.univ _ known all _ (by norm_num [faceCap]),
    weaken Finset.univ _ (Finset.Subset.refl _) (all.trans known) _ (by norm_num [faceCap])⟩
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four
