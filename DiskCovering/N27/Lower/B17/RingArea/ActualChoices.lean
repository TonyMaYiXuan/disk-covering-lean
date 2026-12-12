module

public import DiskCovering.N27.Lower.B17.RingArea.Bundle04
meta import DiskCovering.N27.Lower.B17.RingArea.Bundle04

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Choice
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification.OuterFanGrammar DiskCovering.N27.Lower.Classification.OuterFanProduct DiskCovering.N27.Lower.Classification.ShortPaths
open scoped BigOperators

def raw {n : Nat} (t : Triangle n) : List Nat := [t.1.val,t.2.1.val,t.2.2.val]
def encode {n : Nat} (t : Triangle n) := 8+64*t.1.val+8*t.2.1.val+t.2.2.val
def request (q : Nat) := if q<8 then (if q<5 then 8+8*(q+1)+(q+2) else 600) else q
def allowed {n : Nat} (g : Faces n) : Bool :=
  g.checkAll fun t => decide (¬ (1∈raw t ∧ 6∈raw t))

def pool (d : Nat) : Finset (Finset Nat) :=
  ((catalog (d+2)).filter (fun g => allowed g=true)).image (fun g => g.image encode)

private theorem small_code : ∀ a b c : Fin 7, ∀ q : Fin 8,
    8+64*a.val+8*b.val+c.val=request q.val → localIndices q.val=[a.val,b.val,c.val] := by native_decide

private theorem large_code : ∀ a b c : Fin 7,
    localIndices (8+64*a.val+8*b.val+c.val)=[a.val,b.val,c.val] := by native_decide

private theorem decode {n : Nat} (hn : n≤7) (t : Triangle n) (q : Nat) (h : encode t=request q) :
    localIndices q=raw t := by
  let a : Fin 7 := ⟨_, lt_of_lt_of_le t.1.isLt hn⟩
  let b : Fin 7 := ⟨_, lt_of_lt_of_le t.2.1.isLt hn⟩
  let c : Fin 7 := ⟨_, lt_of_lt_of_le t.2.2.isLt hn⟩
  by_cases hq : q<8
  · exact small_code a b c ⟨q,hq⟩ h
  · have same : encode t=q := by simpa [request,hq] using h
    rw [←same]
    exact large_code a b c

private theorem five_separation : ∀ (b h : Fin 17) (r : Bool),
    Residual.PhaseClosure.OwnerFrames.owner b r h ≠ Residual.PhaseClosure.OwnerFrames.owner b r (oi (h.val+5)) ∧
      4<cyclicSpan (Residual.PhaseClosure.OwnerFrames.owner b r h) (Residual.PhaseClosure.OwnerFrames.owner b r (oi (h.val+5))) := by native_decide

private theorem span_cast {m n : Nat} (h : m=n) (a b : Fin m) :
    cyclicSpan (Fin.cast h a) (Fin.cast h b)=cyclicSpan a b := by subst n; rfl

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
local instance : NeZero P.D.size := ⟨by have := P.D.size_ge_three; omega⟩
local instance : NeZero C.ownerCycle.count := ⟨ne_of_gt C.ownerCycle.count_pos⟩

private theorem forbid {j : Nat} (hc : C.ownerCycle.count=17) (f : C.Face)
    (h1 : P.physical (originalSectorLabel P.word j 1)∈f.val)
    (h6 : P.physical (originalSectorLabel P.word j 6)∈f.val) : False := by
  let n := (P.word.take j).sum
  let a := Residual.PhaseClosure.OwnerFrames.owner (base P hc) P.A.reverse (oi n)
  let b := Residual.PhaseClosure.OwnerFrames.owner (base P hc) P.A.reverse (oi (n+5))
  have eqo : oi ((oi n).val+5)=oi (n+5) := by apply Fin.ext; simp [oi,Nat.mod_add_mod]
  have hh := five_separation (base P hc) (oi n) P.A.reverse
  rw [eqo] at hh
  have m1 : C.ownerCycle.owner (Fin.cast hc.symm a)∈f.val := by
    simpa only [originalSectorLabel,show ¬(1:Nat)=0 by decide,ite_false,Nat.sub_self,Nat.add_zero,
      owner_label P hc,a,n] using h1
  have m6 : C.ownerCycle.owner (Fin.cast hc.symm b)∈f.val := by
    simpa only [originalSectorLabel,show ¬(6:Nat)=0 by decide,ite_false,show (6:Nat)-1=5 by decide,
      owner_label P hc,b,n] using h6
  have hne : C.ownerCycle.owner (Fin.cast hc.symm a)≠C.ownerCycle.owner (Fin.cast hc.symm b) := by
    intro he
    exact hh.1 (Fin.cast_injective hc.symm (C.ownerCycle.owner_injective he))
  have edge : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Adj
      (C.ownerCycle.owner (Fin.cast hc.symm a)) (C.ownerCycle.owner (Fin.cast hc.symm b)) :=
    C.face_adjacency f m1 m6 hne
  have span := C.owner_one_edge_span (SimpleGraph.Walk.cons edge SimpleGraph.Walk.nil) (by simp)
  have size := C.ownerCycle_count.symm.trans hc
  rw [span_cast,size] at span
  exact (not_lt_of_ge (show cyclicSpan a b ≤ 4 from span)) hh.2

private theorem actual_state (hc : C.ownerCycle.count=17) (i : Fin P.D.size) (hw : 0<widthAt P i) :
    let n := DiskCovering.N27.Lower.Classification.ActualSectorLabels.count C P.D P.L (P.A.sectorIndex i)
    ∃ g∈catalog n, allowed g=true ∧ ∀ t∈g, ∃ f : C.Face,
      ∀ v∈raw t, P.physical (originalSectorLabel P.word i.val v)∈f.val := by
  obtain ⟨g,hg,faces⟩ := P.canonical_sector i hw
  have real (t) (ht : t∈g) : ∃ f : C.Face,
      ∀ v∈raw t,P.physical (originalSectorLabel P.word i.val v)∈f.val := by
    let label := Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i
    let tr := vertices (P.physical ∘ label) t
    have htr : tr∈DiskCovering.N27.Lower.Classification.ActualOuterProduct.part C P.D P.L (P.A.sectorIndex i) := by
      rw [←faces]
      exact Finset.mem_image.mpr ⟨t,ht,rfl⟩
    obtain ⟨f,_,hface⟩ := Finset.mem_image.mp htr
    refine ⟨f,?_⟩
    intro v hv
    rw [hface]
    simp only [raw,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl <;> rw [label_agrees P hc i hw] <;> simp [tr,vertices,label]
  refine ⟨g,hg,?_,real⟩
  apply (Finset.checkAll_eq_true _ _).mpr
  intro t ht
  apply decide_eq_true
  rintro ⟨ha,hb⟩
  obtain ⟨f,hf⟩ := real t ht
  exact forbid P hc f (hf 1 ha) (hf 6 hb)

theorem real_choice (hc : C.ownerCycle.count=17) (j : Nat) (hj : j<P.word.length)
    (hd : 0<P.word.getD j 0) : ∃ state∈pool (P.word.getD j 0),
      ∀ q, request q∈state → HasSpoke P j q := by
  have len : P.word.length = P.D.size := Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f
  let i : Fin P.D.size := ⟨j,len ▸ hj⟩
  have eqv : widthAt P i=P.word.getD j 0 := width_eq P i
  let n := DiskCovering.N27.Lower.Classification.ActualSectorLabels.count C P.D P.L (P.A.sectorIndex i)
  have en : n=P.word.getD j 0+2 := by change 1+(widthAt P i+1)=_; omega
  have hn : 3≤n ∧ n≤7 := DiskCovering.N27.Lower.Classification.ActualSectorLabels.count_bounds C P.D P.L (P.A.sectorIndex i) P.hp (by change 0<widthAt P i; omega)
  obtain ⟨g,hg,ha,real⟩ := actual_state P hc i (by omega)
  refine ⟨g.image encode,?_,?_⟩
  · unfold pool
    rw [←en]
    exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,ha⟩,rfl⟩
  · intro q hq
    obtain ⟨t,ht,eqcode⟩ := Finset.mem_image.mp hq
    obtain ⟨f,hf⟩ := real t ht
    apply spoke_of_actual_face P j q f
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact hf v (decode hn.2 t q eqcode ▸ hv)

end
end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Choice
