module

public import DiskCovering.N30.Lower.B18.Caps.Quad.Blocks
public import DiskCovering.N30.Lower.B18.Caps.Quad.Outer
meta import DiskCovering.N30.Lower.B18.Caps.Quad.Blocks
meta import DiskCovering.N30.Lower.B18.Caps.Quad.Outer

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSeparate

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.ShortSeparator B17.Cuts.CutOwners B17.Cuts.CutPrices
open scoped BigOperators
def foot {n : Nat} [NeZero n] (p : Fin n) : Finset (Fin n) := {p,p+1,p+2,p+3}
def privateShell {n : Nat} [NeZero n] (p : Fin n) : Finset (Fin n) := {p+1,p+2}

def apartCheck (n : Nat) [NeZero n] : Bool :=
  (Finset.univ : Finset (Fin n)).checkAll fun i =>
    (Finset.univ : Finset (Fin n)).checkAll fun j =>
      if i ≠ j ∧ i + 1 ≠ j ∧ i + 2 ≠ j ∧ j + 1 ≠ i ∧ j + 2 ≠ i then
        decide (privateShell i ∩ privateShell j = ∅ ∧ (foot i ∩ foot j).card ≤ 1)
      else true

private theorem quad_apart_10 : apartCheck 10 = true := by native_decide
private theorem quad_apart_11 : apartCheck 11 = true := by native_decide
private theorem quad_ne_10 : (0 : Fin 10) ≠ 3 := by decide
private theorem quad_ne_11 : (0 : Fin 11) ≠ 3 := by decide

noncomputable section
variable {n : Nat} [NeZero n]

private theorem apart (size : n=10 ∨ n=11) (A : Finset (Fin n)) {p q : Fin n}
    (hp : p∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A) (hq : q∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A) (ne : p≠q) :
    Disjoint (privateShell p) (privateShell q) ∧ (foot p∩foot q).card≤1 := by
  have check : ∀ i j : Fin n, i≠j → i+1≠j → i+2≠j → j+1≠i → j+2≠i →
      Disjoint (privateShell i) (privateShell j) ∧ (foot i∩foot j).card≤1 := by
    have hok : apartCheck n = true := by
      rcases size with rfl|rfl
      · convert quad_apart_10
      · convert quad_apart_11
    intro i j h1 h2 h3 h4 h5
    have hrow := (Finset.checkAll_eq_true _ _).mp
      ((Finset.checkAll_eq_true _ _).mp hok i (Finset.mem_univ _)) j (Finset.mem_univ _)
    rw [ite_eq_left (⟨h1, h2, h3, h4, h5⟩ : i ≠ j ∧ i + 1 ≠ j ∧ i + 2 ≠ j ∧ j + 1 ≠ i ∧ j + 2 ≠ i)] at hrow
    have res := of_decide_eq_true hrow
    exact ⟨Finset.disjoint_iff_inter_eq_empty.mpr res.1, res.2⟩
  obtain ⟨p0,p1,p2,_⟩:=(Finset.mem_filter.mp hp).2
  obtain ⟨q0,q1,q2,_⟩:=(Finset.mem_filter.mp hq).2
  exact check p q ne (fun e=>p1 (e.symm ▸ q0)) (fun e=>p2 (e.symm ▸ q0))
    (fun e=>q1 (e.symm ▸ p0)) (fun e=>q2 (e.symm ▸ p0))

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=n) (whole : originalBlock M.root=Q M.diagram)
local notation "v" => K10.B18Actual.TenCuts.site M P hk
local notation "F" => DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.RealCap M P hk whole

def arc (p : Fin n) := Classification.ShortCaps.steps D (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.start M P whole p) (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.span M P whole p)

include hk in
theorem arc_disjoint (mix : Classification.ShortCaps.MixedSpan D) (size : n=10 ∨ n=11) (A : Finset (Fin n))
    {p q : Fin n} (hp : p∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A) (hq : q∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A)
    (ne : p≠q) : Disjoint (arc M P whole p) (arc M P whole q) := by
  have diff:=(apart size A hp hq ne).1
  have dis (i : Fin n) (hi : i∈privateShell p) (j : Fin n) (hj : j∈privateShell q) :
      Disjoint (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadBlocks.block M P whole i.val) (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadBlocks.block M P whole j.val) :=
    DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadBlocks.blocks_disjoint M P whole mix hk (fun e=>Finset.disjoint_left.mp diff hi (e.symm ▸ hj))
  simp only [arc,DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadBlocks.two_blocks M P whole mix hk]
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rcases Finset.mem_union.mp hi with h|h <;> rcases Finset.mem_union.mp hj with t|t
  all_goals exact Finset.disjoint_left.mp (dis _ (by simp [privateShell]) _ (by simp [privateShell])) h t

theorem interior {p : Fin n} (C : F p) {f : M.diagram.Face} (hc : f∈Classification.ThreeEdge.capFaces D C.cut)
    {z : Fin M.diagram.m} (zf : z∈f.val) (iz : z∈Q D) : z∈(foot p).image v := by
  have put {t : Fin n} (mem : t∈foot p) (eq : z=v t) : z∈(foot p).image v:=
    eq.symm ▸ Finset.mem_image_of_mem v mem
  by_cases l : z=C.cut.p
  · exact put (by simp [foot]) (l.trans C.p_eq)
  by_cases r : z=C.cut.s
  · exact put (by simp [foot]) (r.trans C.s_eq)
  have inside : z∈Classification.ThreeEdge.insideSites D C.cut:=Finset.mem_filter.mpr ⟨iz,l,r,f,hc,zf⟩
  rw [C.privateSites,Finset.mem_insert,Finset.mem_singleton] at inside
  exact inside.elim (put (by simp [foot])) (put (by simp [foot]))

theorem no_deep {p : Fin n} (C : F p) {f : M.diagram.Face} (hc : f∈Classification.ThreeEdge.capFaces D C.cut)
    {z : Fin M.diagram.m} (zf : z∈f.val) : z∉deepSites M.diagram.center := by
  intro dz
  obtain ⟨i,_,eq⟩:=Finset.mem_image.mp (interior M P hk whole C hc zf (Finset.mem_sdiff.mp dz).1)
  exact (Finset.mem_sdiff.mp dz).2 (eq ▸ K10.B18Actual.TenCuts.site_mem M P hk i)

private theorem anchored (mix : Classification.ShortCaps.MixedSpan D) (f : M.diagram.Face) (low : (f.val∩Q D).card≤1) :
    ∃ i : Fin M.diagram.B,∀a k (C : Classification.ThreeEdge.Cut D a (path D a k)), k≤M.diagram.B →
      (f∈Classification.ThreeEdge.capFaces D C ↔ i∈Classification.ShortCaps.steps D a k) := by
  have pure {i : Fin M.diagram.B} (eq : f=face D i) : ∀a k (C : Classification.ThreeEdge.Cut D a (path D a k)), k≤M.diagram.B →
      (f∈Classification.ThreeEdge.capFaces D C ↔ i∈Classification.ShortCaps.steps D a k) := by
    intro a k c h
    rw [eq];exact Classification.ThreeEdge.boundary_face_side D c h i
  by_cases empty : (f.val∩Q D).card=0
  · have level : f∈layer D (Q D) 0:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,empty⟩
    rw [←all_ears D mix M.root] at level
    obtain ⟨g,_,mem⟩:=Finset.mem_biUnion.mp level
    rcases (lists D mix g).shape with ⟨i,_,_,none⟩|⟨i,_,_,one⟩
    · rw [none] at mem;exact (Finset.notMem_empty _ mem).elim
    · rw [one,Finset.mem_singleton] at mem;exact ⟨i,pure mem⟩
  · have one : f∈layer D (Q D) 1:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    obtain ⟨i,eq|ear⟩:=bundle D mix one
    · exact ⟨i,pure eq.symm⟩
    · exact ⟨i,fun a k c h=>(tag_side D ⟨⟨f,one⟩,i,ear⟩ c).trans (Classification.ThreeEdge.boundary_face_side D c h i)⟩

theorem cap_disjoint (mix : Classification.ShortCaps.MixedSpan D) (size : n=10 ∨ n=11) (A : Finset (Fin n))
    {p q : Fin n} (hp : p∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A) (hq : q∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A)
    (ne : p≠q) (C : F p) (K : F q) (b9 : 9≤M.diagram.B) :
    Disjoint (Classification.ThreeEdge.capFaces D C.cut) (Classification.ThreeEdge.capFaces D K.cut) := by
  have two:=(apart size A hp hq ne).2
  have arcs:=arc_disjoint M P hk whole mix size A hp hq ne
  have inj : Function.Injective v:=fun _ _ h=>Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val (P.vertex.injective h))
  apply Finset.disjoint_left.mpr
  intro f hf hg
  have labels {z : Fin M.diagram.m} (hz : z∈f.val∩Q D) : z∈(foot p∩foot q).image v := by
    obtain ⟨zf,zq⟩:=Finset.mem_inter.mp hz
    obtain ⟨i,a,eq⟩:=Finset.mem_image.mp (interior M P hk whole C hf zf zq)
    obtain ⟨j,b,eq'⟩:=Finset.mem_image.mp (interior M P hk whole K hg zf zq)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_inter.mpr ⟨a,(inj (eq.trans eq'.symm)).symm ▸ b⟩,eq⟩
  have low:=Finset.card_le_card (show f.val∩Q D⊆(foot p∩foot q).image v from fun _ h=>labels h)
  rw [Finset.card_image_of_injective _ inj] at low
  obtain ⟨i,source⟩:=anchored M mix f (low.trans two)
  exact Finset.disjoint_left.mp arcs ((source _ _ C.cut (by have:=C.high;omega)).mp hf)
    ((source _ _ K.cut (by have:=K.high;omega)).mp hg)

theorem never_other_root {p q : Fin n} (C : F p) (K : F q) : C.root∉Classification.ThreeEdge.capFaces D K.cut := by
  obtain ⟨z,d,m⟩:=C.deepRoot
  exact fun cf=>no_deep M P hk whole K cf m d

theorem roots_distinct (size : n=10 ∨ n=11) (A : Finset (Fin n)) {p q : Fin n}
    (hp : p∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A) (hq : q∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A)
    (ne : p≠q) (C : F p) (K : F q) : C.root≠K.root := by
  have two:=(apart size A hp hq ne).2
  have inj : Function.Injective v:=fun _ _ h=>Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val (P.vertex.injective h))
  intro eq
  have same : ({p,p+3}:Finset _)= {q,q+3} := Finset.image_injective inj (by
    simp only [Finset.image_insert,Finset.image_singleton]
    rw [←C.rootBase,←K.rootBase,eq])
  have off : p≠p+3:=by
    intro e
    have k : (0:Fin n)=3:=add_left_cancel (show p+0=p+3 by simpa using e)
    have h : (0:Fin n)≠3:=by
      rcases size with rfl|rfl
      · convert quad_ne_10
      · convert quad_ne_11
    exact h k
  have sub : ({p,p+3}:Finset _)⊆foot p∩foot q:=by
    intro i hi
    have cover {j : Fin n} (h : i∈({j,j+3}:Finset _)) : i∈foot j:=by
      rcases Finset.mem_insert.mp h with e|e
      · rw [e];simp [foot]
      · rw [Finset.mem_singleton.mp e];simp [foot]
    exact Finset.mem_inter.mpr ⟨cover hi,cover (same ▸ hi)⟩
  have atLeast:=Finset.card_le_card sub
  rw [Finset.card_pair off] at atLeast
  omega

end
end DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSeparate
