module

public import DiskCovering.N21.Lower.Classification.B13ActualCaps
public import DiskCovering.N21.Lower.Classification.MixedAnnulusWord
public import DiskCovering.N21.Lower.Classification.ResourcePairs

@[expose] public section

/-!
In a complete B13 seven-wheel a genuine outer cap occupies an entire fan.

The scalar cap exclusions first prove that both of its actual endpoints
are support owners.  The one-direction theorem for the real annulus makes
each incoming and outgoing active edge unique.  Consequently, when the
seven support owners are distinct, no support owner occurs in the interior
of another actual fan.  A cap edge therefore joins that fan's two endpoints
and its full physical owner list has exactly two members.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators
noncomputable section

namespace FanPath

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem last_mem (xs : List α) {a : α} (h : xs.getLast?=some a) : a∈xs := by
  induction xs with
  | nil => simp at h
  | cons x ys ih =>
    cases ys with
    | nil => simpa using h.symm
    | cons y ys => exact List.mem_cons_of_mem x (ih h)

omit [DecidableEq α] in
theorem successor_of_not_last (xs : List α) {a : α} (ha : a∈xs)
    (hlast : xs.getLast?≠some a) : ∃ b,(a,b)∈xs.zip xs.tail := by
  induction xs with
  | nil => simp at ha
  | cons x ys ih =>
    cases ys with
    | nil =>
      have he : a=x := by simpa using ha
      exact False.elim (hlast (by simp [he]))
    | cons y ys =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y,by simp⟩
      · obtain ⟨b,hb⟩ := ih ha hlast
        exact ⟨b,List.mem_cons_of_mem (x,y) hb⟩

omit [DecidableEq α] in
theorem first_pair (xs : List α) {a b : α}
    (hfirst : xs.head?=some a) (hlast : xs.getLast?=some b) (hab : a≠b) :
    ∃ c,(a,c)∈xs.zip xs.tail := by
  cases xs with
  | nil => simp at hfirst
  | cons x ys =>
    have hxa : x=a := by simpa using hfirst
    subst x
    cases ys with
    | nil => exact False.elim (hab (by simpa using hlast))
    | cons c ys => exact ⟨c,by simp⟩

omit [DecidableEq α] in
theorem pair_right_tail (xs : List α) {a b : α} (hab : (a,b)∈xs.zip xs.tail) :
    b∈xs.tail := by
  induction xs with
  | nil => simp at hab
  | cons x ys ih =>
    cases ys with
    | nil => simp at hab
    | cons y ys =>
      change (a,b)∈(x,y)::((y::ys).zip (y::ys).tail) at hab
      rcases List.mem_cons.mp hab with he | he
      · have hby : b=y := congrArg Prod.snd he
        simp [hby]
      · exact List.mem_cons_of_mem y (ih he)

omit [DecidableEq α] in
theorem pair_not_to_first (xs : List α) (hnd : xs.Nodup)
    {a b : α} (hab : (a,b)∈xs.zip xs.tail) (hfirst : xs.head?=some b) : False := by
  cases xs with
  | nil => simp at hab
  | cons x ys =>
    have hxb : x=b := by simpa using hfirst
    exact (List.nodup_cons.mp hnd).1 (hxb.symm ▸ pair_right_tail (x::ys) hab)

theorem pair_between_endpoints (xs : List α) (hnd : xs.Nodup)
    {a b : α} (hfirst : xs.head?=some a) (hlast : xs.getLast?=some b)
    (hab : (a,b)∈xs.zip xs.tail) : xs=[a,b] := by
  cases xs with
  | nil => simp at hab
  | cons x ys =>
    have hxa : x=a := by simpa using hfirst
    subst x
    cases ys with
    | nil => simp at hab
    | cons y ys =>
      have ha : a∉y::ys := (List.nodup_cons.mp hnd).1
      change (a,b)∈(a,y)::((y::ys).zip (y::ys).tail) at hab
      have hyb : y=b := by
        rcases List.mem_cons.mp hab with he | he
        · exact (congrArg Prod.snd he).symm
        · exact False.elim (ha (DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.endpoints_mem
            ((DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.mem_edges (y::ys) a b).mpr he)).1)
      subst y
      cases ys with
      | nil => rfl
      | cons z zs =>
        have hb : b∉z::zs := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
        exact False.elim (hb (last_mem (z::zs) hlast))

end FanPath

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

/-- The common original ring direction gives a unique outgoing physical
edge at every active owner, even when many fan lists meet that owner. -/
theorem fan_successor_unique (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    {i j : Fin C.cycle.length} {a b c : Fin D.B}
    (hab : (a,b)∈C.fanEdges hR hB i) (hac : (a,c)∈C.fanEdges hR hB j) : b=c := by
  obtain ⟨rev,hdir,_⟩ := C.actual_fans_one_direction hR hB
  have hb := (C.fan_edge_active hR hB i hab).2
  have hc := (C.fan_edge_active hR hB j hac).2
  apply C.annulusRank_injective hR hB hb hc
  have hi := hdir i a b hab
  have hj := hdir j a c hac
  cases rev with
  | false => exact hi.trans hj.symm
  | true => exact (finRotate D.activeCount).injective (hi.symm.trans hj)

/-- Every actual support owner on an actual fan is one of that fan's two
endpoints when the support map is injective. -/
theorem support_on_fan_endpoint (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (hK : C.K=C.cycle.length)
    (i : Fin C.cycle.length) {o : Fin D.B}
    (ho : o∈(C.actualOuterFan hR hB i).owners) (hos : o∈C.supportOwners) :
    o=(C.support (C.fanPrev i)).owner ∨ o=(C.support i).owner := by
  classical
  let F := C.actualOuterFan hR hB i
  by_cases hlast : o=(C.support i).owner
  · exact Or.inr hlast
  have hlast' : F.owners.getLast?≠some o := by
    rw [F.last]
    exact fun he=>hlast (Option.some.inj he).symm
  obtain ⟨b,hob⟩ := DiskCovering.N21.Lower.Classification.FanPath.successor_of_not_last F.owners ho hlast'
  obtain ⟨j,hj⟩ := (C.mem_supportOwners o).mp hos
  let k := finRotate C.cycle.length j
  let G := C.actualOuterFan hR hB k
  have hprev : C.fanPrev k = j := C.fanPrev_next j
  have hfirst : G.owners.head?=some o := by
    rw [G.first, hprev, hj]
  have hne : o≠(C.support k).owner := by
    intro he
    have hjk : j=k := C.support_owner_injective_of_K_eq_length hK (hj.trans he)
    have hsites := congrArg C.cycle.vertex hjk
    exact (C.support j).edge_ne hsites
  obtain ⟨c,hoc⟩ := DiskCovering.N21.Lower.Classification.FanPath.first_pair G.owners hfirst G.last hne
  have hiEdge : (o,b)∈C.fanEdges hR hB i :=
    (C.mem_fanEdges hR hB i o b).mpr hob
  have hkEdge : (o,c)∈C.fanEdges hR hB k :=
    (C.mem_fanEdges hR hB k o c).mpr hoc
  have hbc := C.fan_successor_unique hR hB hiEdge hkEdge
  have hik : i=k := C.fan_unordered_edge_unique hR hB hiEdge hkEdge
    (by rw [hbc])
  left
  rw [hik, hprev]
  exact hj.symm

/-- Two support endpoints of a physical fan edge force that edge to be
the whole fan.  This conclusion keeps the literal original owner list. -/
theorem supported_fan_edge_is_whole (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (hK : C.K=C.cycle.length)
    (i : Fin C.cycle.length) {a b : Fin D.B}
    (hab : (a,b)∈C.fanEdges hR hB i)
    (ha : a∈C.supportOwners) (hb : b∈C.supportOwners) :
    (C.actualOuterFan hR hB i).owners=[a,b] := by
  let F := C.actualOuterFan hR hB i
  have hpair := (C.mem_fanEdges hR hB i a b).mp hab
  have hm := DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.endpoints_mem hab
  have hne := C.fan_edge_ne hR hB i hab
  rcases C.support_on_fan_endpoint hR hB hK i hm.1 ha with ha | ha <;>
    rcases C.support_on_fan_endpoint hR hB hK i hm.2 hb with hb | hb
  · exact False.elim (hne (ha.trans hb.symm))
  · exact DiskCovering.N21.Lower.Classification.FanPath.pair_between_endpoints F.owners F.nodup
      (by simpa only [ha] using F.first) (by simpa only [hb] using F.last) hpair
  · exact False.elim (DiskCovering.N21.Lower.Classification.FanPath.pair_not_to_first F.owners F.nodup hpair
      (by simpa only [hb] using F.first))
  · exact False.elim (hne (ha.trans hb.symm))

/-- The cap extracted from a nonlocal original pair retains the pair as
its two endpoints.  Both original circle directions are covered. -/
theorem b13_cap_of_pair_with_endpoints (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13) (f : D.Face) {a b : Fin D.B} (hab : a≠b)
    (hnext : D.boundary.next a≠b) (hprev : D.boundary.next b≠a)
    (ha : D.boundary.owner a∈f.val) (hb : D.boundary.owner b∈f.val) :
    ∃ E : C.ThreeOwnerCap,
      (E.first=a ∧ D.boundary.next (D.boundary.next E.first)=b) ∨
      (E.first=b ∧ D.boundary.next (D.boundary.next E.first)=a) := by
  have build (u v : Fin D.B) (huv : u≠v) (hn : D.boundary.next u≠v)
      (hu : D.boundary.owner u∈f.val) (hv : D.boundary.owner v∈f.val)
      (hs : D.outerArc u v<(B14Outer.Data.C4 : ℝ) ∧
        (D.outerBlock u v).card+10≤D.B) :
      ∃ E : C.ThreeOwnerCap,E.first=u ∧ D.boundary.next (D.boundary.next E.first)=v := by
    obtain ⟨E⟩ := C.root_cap_of_short_pair hR (Or.inl hB) f huv hu hv hs.2
    have hstep : E.step≤2 := by
      have hc := E.block_card (Or.inl hB)
      omega
    cases E with
    | edge he => exact False.elim (hn he.symm)
    | triangle q hq he =>
      have he' : v=D.boundary.next (D.boundary.next u) := by
        simpa [DiskCovering.N21.Lower.Classification.StrictVoronoiCover.capIndex] using he
      refine ⟨{first:=u,face:=q,face_eq:=?_,arc_bound:=?_},rfl,he'.symm⟩
      · simpa [DiskCovering.N21.Lower.Classification.StrictVoronoiCover.capSite,DiskCovering.N21.Lower.Classification.StrictVoronoiCover.capIndex] using hq
      · simpa only [he'] using hs.1
    | quadrilateral q t hh he =>
      norm_num [DiskCovering.N21.Lower.Classification.StrictVoronoiCover.RootCap.step] at hstep
  rcases D.actual_outer_pair_short hR (by omega) f hab ha hb with hs | hs
  · obtain ⟨E,hE⟩ := build a b hab hnext ha hb hs
    exact ⟨E,Or.inl hE⟩
  · obtain ⟨E,hE⟩ := build b a hab.symm hprev hb ha hs
    exact ⟨E,Or.inr hE⟩

namespace CompleteWheel

variable {C} (W : C.CompleteWheel)
include W

/-- In the K=7 wheel every genuine nonlocal BBI pair has its two actual
endpoints among the original support owners. -/
theorem b13_nonlocal_endpoints_supported (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13) (hk : C.cycle.length=7) (hK : C.K=7)
    (f : D.Face) {a b : Fin D.B} (hab : a≠b)
    (hnext : D.boundary.next a≠b) (hprev : D.boundary.next b≠a)
    (ha : D.boundary.owner a∈f.val) (hb : D.boundary.owner b∈f.val) :
    a∈C.supportOwners ∧ b∈C.supportOwners := by
  obtain ⟨E,hE⟩ := C.b13_cap_of_pair_with_endpoints hR hB f hab hnext hprev ha hb
  have hh := b13_K7_cap_endpoints_supported C W hR hB hk hK E
  rcases hE with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact ⟨by simpa only [h0] using hh.1,by simpa only [h1] using hh.2⟩
  · exact ⟨by simpa only [h1] using hh.2,by simpa only [h0] using hh.1⟩

/-- Every nonordinary physical BBI edge in the full seven-wheel is the
entire fan containing it.  Thus a three-step fan cannot contain a cap. -/
theorem b13_nonlocal_fan_is_single_edge (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) {a b : Fin D.B}
    (hab : (a,b)∈C.fanEdges hR (Or.inr (Or.inl hB)) i)
    (hnext : D.boundary.next a≠b) (hprev : D.boundary.next b≠a) :
    (C.actualOuterFan hR (Or.inr (Or.inl hB)) i).owners=[a,b] := by
  have hne := C.fan_edge_ne hR (Or.inr (Or.inl hB)) i hab
  obtain ⟨f,hf⟩ := (C.actualOuterFan hR (Or.inr (Or.inl hB)) i).pair_face a b
    ((C.mem_fanEdges hR (Or.inr (Or.inl hB)) i a b).mp hab)
  have haf : D.boundary.owner a∈f.val := by rw [hf]; simp
  have hbf : D.boundary.owner b∈f.val := by rw [hf]; simp
  have hallowed := C.b13_resource_pairs hR hB
  have hK : C.K=6 ∨ C.K=7 := by
    unfold DiskCovering.N21.Lower.Classification.ResourcePairs.Allowed13 at hallowed
    omega
  rcases hK with hK | hK
  · rcases C.b13_K6_outer_pair_local hR hB hk hK f hne haf hbf with he | he
    · exact False.elim (hnext he)
    · exact False.elim (hprev he)
  · have hh := W.b13_nonlocal_endpoints_supported hR hB hk hK f hne hnext hprev haf hbf
    exact C.supported_fan_edge_is_whole hR (Or.inr (Or.inl hB))
      (hK.trans hk.symm) i hab hh.1 hh.2

/-- The complete actual local classification used by the final word
transport: all edges are original neighbors, or one genuine two-step cap
is the entire fan.  Both cap and root retain their common endpoint labels. -/
theorem b13_actual_fan_alternative (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13) (hk : C.cycle.length=7) (i : Fin C.cycle.length) :
    (∀ a b : Fin D.B,(a,b)∈C.fanEdges hR (Or.inr (Or.inl hB)) i→
      D.boundary.next a=b ∨ D.boundary.next b=a) ∨
    (∃ (a b : Fin D.B) (f : D.Face) (E : C.ThreeOwnerCap),
      (C.actualOuterFan hR (Or.inr (Or.inl hB)) i).owners=[a,b] ∧
      f.val={C.cycle.vertex i,D.boundary.owner a,D.boundary.owner b} ∧
      ((E.first=a ∧ D.boundary.next (D.boundary.next E.first)=b) ∨
        (E.first=b ∧ D.boundary.next (D.boundary.next E.first)=a))) := by
  classical
  by_cases hall : ∀ a b : Fin D.B,(a,b)∈C.fanEdges hR (Or.inr (Or.inl hB)) i→
      D.boundary.next a=b ∨ D.boundary.next b=a
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨a,b,hab,hnext,hprev⟩ := hall
    have hwhole := W.b13_nonlocal_fan_is_single_edge hR hB hk i hab hnext hprev
    obtain ⟨f,hf⟩ := (C.actualOuterFan hR (Or.inr (Or.inl hB)) i).pair_face a b
      ((C.mem_fanEdges hR (Or.inr (Or.inl hB)) i a b).mp hab)
    obtain ⟨E,hE⟩ := C.b13_cap_of_pair_with_endpoints hR hB f
      (C.fan_edge_ne hR (Or.inr (Or.inl hB)) i hab) hnext hprev
      (by rw [hf];simp) (by rw [hf];simp)
    exact Or.inr ⟨a,b,f,E,hwhole,hf,hE⟩

end CompleteWheel

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N21.Lower.Classification
