module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceFrame
public import DiskCovering.N25.Lower.B15.K9.Exterior.WordCircuit

@[expose] public section

/-! Each triple in a relative core row supplies a single common original
face. The angular constraints on its shoulders consequently refer to the
same original fifteen boundary phases as the word circuit. -/
namespace DiskCovering.N25.B15.NonWheel.FaceWindows
open Classification CentralPatchBoundary UnitDiskVoronoi BoundaryPhase NineExterior
open NineExterior.SwitchPaths NineExterior.WindowReplay NineExterior.WindowProgram NineExterior.WindowFrame
open scoped Classical
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
  (P : NineCore.Actual.Parameters C) (hB : C.boundary.count=15)
  (m : CyclicMap 9) (rev : Bool)

abbrev W := Relabel.word C D P hB m (CanonicalWord.orientation m rev)
abbrev M := PhysicalWord.order (Relabel.supports C D P hB m) (CanonicalWord.orientation m rev)
abbrev T := FanBook.actualBook C D P hB m rev
abbrev innerPhase := NormalizedWindows.angles C hB (M C D P hB m rev)

theorem site_shell (i : Fin 9) : (T C D P hB m rev).site (shell i)=D.vertex (CanonicalWindows.edge C D P m i) := by
  change PhysicalWord.site C D P hB _ (Relabel.siteIndex m (shell i))=_
  rw [Relabel.shell_index,PhysicalWord.site_shell]; rfl

theorem face {t : Core} (fits : Matches (T C D P hB m rev) t) {f : Finset Nat} (hf : f∈t.faces) :
    ∃g : VoronoiFace C.center,∀i : Fin 9,i.val∈f → D.vertex (CanonicalWindows.edge C D P m i)∈g.val := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨mem,triangle⟩ := Finset.mem_filter.mp hq
  have bounds := NineCore.triangle_bounds mem
  let a : Fin 10 := ⟨q.1,by omega⟩
  let b : Fin 10 := ⟨q.2.1,by omega⟩
  let c : Fin 10 := ⟨q.2.2,bounds.2.2⟩
  have t₀ : t.edge a b ∧ t.edge b c ∧ t.edge c a := by
    have eqn (v : Fin 10) : Fin.ofNat 10 v.val=v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
    change t.edge (Fin.ofNat 10 a.val) (Fin.ofNat 10 b.val) ∧
      t.edge (Fin.ofNat 10 b.val) (Fin.ofNat 10 c.val) ∧
      t.edge (Fin.ofNat 10 c.val) (Fin.ofNat 10 a.val) at triangle
    simpa only [eqn] using triangle
  let site (v : Fin 10) := (T C D P hB m rev).site (inner v)
  let g : VoronoiFace C.center := ⟨{site a,site b,site c},
    VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces C.normalizedCover C.private_points
      ((fits a b).mp t₀.1) ((fits b c).mp t₀.2.1) ((fits c a).mp t₀.2.2)⟩
  refine ⟨g,?_⟩
  intro i hi
  rw [←site_shell C D P hB m rev]
  have shellId : (T C D P hB m rev).site (shell i)=site (NineCore.shellVertex i) := rfl
  rw [shellId]
  simp only [NineCore.faceVertices,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi
  · have h : NineCore.shellVertex i=a := Fin.ext hi; simp [h,g]
  · have h : NineCore.shellVertex i=b := Fin.ext hi; simp [h,g]
  · have h : NineCore.shellVertex i=c := Fin.ext hi; simp [h,g]

structure Feasible (w : Word) (t : Core) (x : Fin 15→ℝ) : Prop where
  word : WordCircuit.Realizes w x
  shared : ∀f∈t.faces, let S := FaceProgram.anchors (NormalizedWindows.normalized w ∅ ∅) f
    1<S.card → ∃a b,(a,b)∈FaceGap.endpoints S ∧ gap x a b≤(ticks 3 : ℝ)

theorem actual (two : TwoSteps C) {t : Core} (fits : Matches (T C D P hB m rev) t)
    (short : ∀i,PhysicalWord.word (PhysicalWord.supporter C D P hB) rev i≤4) :
    Feasible (W C D P hB m rev) t (innerPhase C D P hB m rev) := by
  refine ⟨WordCircuit.actual C D P hB two m rev short,?_⟩
  intro f hf S enough
  obtain ⟨g,member⟩ := face C D P hB m rev fits hf
  let raw := SectorWord.raw C D P hB rev short
  let a := Relabel.supports C D P hB m
  let b := CanonicalWord.orientation m rev
  have small (i : Fin 9) : W C D P hB m rev i≤4 := by
    calc
      W C D P hB m rev i = CanonicalWord.atShell m (PhysicalWord.word (PhysicalWord.supporter C D P hB) rev) i :=
        congrFun (CanonicalWord.physical_shift (PhysicalWord.supporter C D P hB) m rev) i
      _ ≤ 4 := short (Relabel.rim m i)
  apply FaceFrame.extremal C D P hB _ two g raw S enough
  intro z hz
  obtain ⟨i,_,h⟩ := List.any_eq_true.mp (Finset.mem_filter.mp hz).2
  have parts := Bool.and_eq_true_iff.mp h
  refine ⟨CanonicalWindows.edge C D P m i,member i (of_decide_eq_true parts.1),?_⟩
  apply sees_at C D hB (CanonicalWindows.chart C D P hB m rev short) i _
  exact NormalizedWindows.maps_shoulder _ _ ∅ ∅ (PhysicalWord.seam a b) small i z parts.2

end
end DiskCovering.N25.B15.NonWheel.FaceWindows
