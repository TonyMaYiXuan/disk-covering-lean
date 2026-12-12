module

public import DiskCovering.N20.Lower.Classification.CoreData
meta import DiskCovering.N20.Lower.Classification.CoreData

@[expose] public section

/-!
Independent full cap/fan parameter generation.  Presentations specify every
cap triangulation and every word in each actual fan; they are not defined by
membership in a precomputed graph table.  The core presentation/orbit theorem
is supplied by `CoreData`.  The geometric construction of these presentations
and their cyclic relabeling remains separate from this finite theorem.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms
open DiskCovering.N20.Lower.Classification.CoreEnumeration

structure Cap where
  removed : ℕ
  filling : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex
  deriving DecidableEq

abbrev Fan := List Cap
abbrev FanRow := List Fan

def weight : Fan → ℕ
  | [] => 0
  | cap :: rest => cap.removed+1+weight rest

def rowWeight (row : FanRow) : ℕ := (row.map weight).sum
def guards (row : FanRow) : ℕ := (row.filter (fun fan => !fan.isEmpty)).length

def CapPresented (maximum : ℕ) (cap : Cap) : Prop :=
  cap.removed ≤ maximum ∧
    PolygonPresentation (List.range (cap.removed+2)) cap.filling

inductive FanPresented (maximum : ℕ) : Fan → Prop where
  | nil : FanPresented maximum []
  | cons {cap : Cap} {rest : Fan}
      (head : CapPresented maximum cap) (tail : FanPresented maximum rest) :
      FanPresented maximum (cap::rest)

theorem length_le_weight (fan : Fan) : fan.length ≤ weight fan := by
  induction fan with
  | nil => simp [weight]
  | cons cap rest ih => simp only [List.length_cons,weight]; omega

def capOptions (maximum : ℕ) : Finset Cap :=
  (Finset.range (maximum+1)).biUnion fun removed =>
    (polygon (removed+2) (List.range (removed+2))).image fun filling => ⟨removed,filling⟩

theorem capOptions_sound {maximum : ℕ} {cap : Cap}
    (h : cap ∈ capOptions maximum) : CapPresented maximum cap := by
  unfold capOptions at h
  obtain ⟨removed,hr,hf⟩ := Finset.mem_biUnion.mp h
  obtain ⟨filling,hfilling,rfl⟩ := Finset.mem_image.mp hf
  exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hr), polygon_sound _ _ hfilling⟩

theorem capOptions_complete {maximum : ℕ} {cap : Cap}
    (h : CapPresented maximum cap) : cap ∈ capOptions maximum := by
  unfold capOptions
  refine Finset.mem_biUnion.mpr ⟨cap.removed,Finset.mem_range.mpr (Nat.lt_succ_of_le h.1),?_⟩
  exact Finset.mem_image.mpr ⟨cap.filling,
    polygon_complete _ _ (by simp) h.2,by cases cap; rfl⟩

def words (maximum : ℕ) : ℕ → ℕ → Finset Fan
  | 0,_ => {[]}
  | fuel+1,budget => {[]} ∪ (capOptions maximum).biUnion (fun cap =>
      if cap.removed+1 ≤ budget then
        (words maximum fuel (budget-(cap.removed+1))).image (List.cons cap)
      else ∅)

theorem words_sound {maximum fuel budget : ℕ} {fan : Fan}
    (h : fan ∈ words maximum fuel budget) :
    FanPresented maximum fan ∧ weight fan ≤ budget := by
  induction fuel generalizing budget fan with
  | zero =>
    have hf : fan = [] := by simpa [words] using h
    subst fan
    exact ⟨.nil,Nat.zero_le _⟩
  | succ fuel ih =>
    rcases Finset.mem_union.mp h with hempty | hnonempty
    · have hf : fan = [] := Finset.mem_singleton.mp hempty
      subst fan
      exact ⟨.nil,Nat.zero_le _⟩
    · obtain ⟨cap,hcap,hrest⟩ := Finset.mem_biUnion.mp hnonempty
      by_cases hc : cap.removed+1 ≤ budget
      · rw [ite_eq_left hc] at hrest
        obtain ⟨rest,hr,rfl⟩ := Finset.mem_image.mp hrest
        obtain ⟨hp,hw⟩ := ih hr
        exact ⟨.cons (capOptions_sound hcap) hp,by dsimp [weight]; omega⟩
      · simp [hc] at hrest

theorem words_complete {maximum fuel budget : ℕ} {fan : Fan}
    (hp : FanPresented maximum fan) (hlen : fan.length ≤ fuel)
    (hw : weight fan ≤ budget) : fan ∈ words maximum fuel budget := by
  induction fuel generalizing fan budget with
  | zero =>
    have hnil : fan = [] := by
      cases fan with
      | nil => rfl
      | cons _ _ => simp at hlen
    simp [hnil,words]
  | succ fuel ih =>
    cases hp with
    | nil => simp [words]
    | @cons cap rest hcap hrest =>
      have hc : cap.removed+1 ≤ budget := by dsimp [weight] at hw; omega
      have htail : weight rest ≤ budget-(cap.removed+1) := by dsimp [weight] at hw; omega
      have hlen' : rest.length ≤ fuel := by simp only [List.length_cons] at hlen; omega
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨cap,capOptions_complete hcap,?_⟩
      rw [ite_eq_left hc]
      exact Finset.mem_image.mpr ⟨rest,ih hrest hlen' htail,rfl⟩

def fanOptions (maximum limit : ℕ) (positive : Bool) : Finset Fan :=
  (words maximum limit limit).filter (fun fan => positive = true → fan ≠ [])

theorem fanOptions_iff {maximum limit : ℕ} {positive : Bool} {fan : Fan} :
    fan ∈ fanOptions maximum limit positive ↔
      FanPresented maximum fan ∧ weight fan ≤ limit ∧ (positive = true → fan ≠ []) := by
  constructor
  · intro h
    obtain ⟨hword,hpositive⟩ := Finset.mem_filter.mp h
    exact ⟨(words_sound hword).1,(words_sound hword).2,hpositive⟩
  · rintro ⟨hp,hw,hpositive⟩
    exact Finset.mem_filter.mpr ⟨words_complete hp ((length_le_weight fan).trans hw) hw,hpositive⟩

/-- Lists of cap/fan words for the five branches, checked against the
recursive finite-set generator. The list order has no geometric meaning. -/
def branchFans (branch : Fin 5) : List Fan :=
  ![[
      [],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩]],
    [
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩]],
    [
      [],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩]],
    [
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩]],
    [
      [],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2), (0,2,3)]⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,3), (1,2,3)]⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2), (0,2,3)]⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2), (0,2,3)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,3), (1,2,3)]⟩],
      [⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,3), (1,2,3)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2), (0,2,3)]⟩],
      [⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩, ⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,3), (1,2,3)]⟩],
      [⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2), (0,2,3)]⟩],
      [⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2), (0,2,3)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2), (0,2,3)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2), (0,2,3)]⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩],
      [⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,3), (1,2,3)]⟩],
      [⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,3), (1,2,3)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,3), (1,2,3)]⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩, ⟨0, DiskCovering.N20.Lower.Classification.CoreData.ofRows []⟩],
      [⟨2, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,3), (1,2,3)]⟩, ⟨1, DiskCovering.N20.Lower.Classification.CoreData.ofRows [(0,1,2)]⟩]]] branch

theorem branchFans_spec (branch : Fin 5) :
    (branchFans branch).toFinset = fanOptions ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-12)
      ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-9) (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep ∧
    (branchFans branch).Nodup := by
  revert branch; native_decide

@[simp] theorem mem_branchFans {branch : Fin 5} {f : Fan} :
    f ∈ branchFans branch ↔ f ∈ fanOptions ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-12)
      ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-9) (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep := by
  rw [← (branchFans_spec branch).1, List.mem_toFinset]

def rows (options : Finset Fan) : ℕ → ℕ → Finset FanRow
  | 0,remaining => if remaining = 0 then {[]} else ∅
  | slots+1,remaining => options.biUnion (fun fan =>
      if weight fan ≤ remaining then
        (rows options slots (remaining-weight fan)).image (List.cons fan)
      else ∅)

theorem rows_complete {options : Finset Fan} {slots remaining : ℕ} {row : FanRow}
    (hlen : row.length = slots) (hw : rowWeight row = remaining)
    (hall : ∀ fan ∈ row, fan ∈ options) : row ∈ rows options slots remaining := by
  induction row generalizing slots remaining with
  | nil =>
    have hs : slots = 0 := by simpa using hlen.symm
    have hr : remaining = 0 := by simpa [rowWeight] using hw.symm
    simp [hs,hr,rows]
  | cons fan rest ih =>
    have hs : slots = rest.length+1 := by simpa using hlen.symm
    have hw' : weight fan + rowWeight rest = remaining := by
      simpa [rowWeight] using hw
    have hbound : weight fan ≤ remaining := by omega
    rw [hs,rows]
    refine Finset.mem_biUnion.mpr ⟨fan,hall fan (by simp),?_⟩
    rw [ite_eq_left hbound]
    exact Finset.mem_image.mpr ⟨rest,
      ih rfl (by omega) (fun f hf => hall f (by simp [hf])),rfl⟩

theorem rows_sound {options : Finset Fan} {slots remaining : ℕ} {row : FanRow}
    (h : row ∈ rows options slots remaining) :
    row.length = slots ∧ rowWeight row = remaining ∧ ∀ fan ∈ row, fan ∈ options := by
  induction slots generalizing remaining row with
  | zero =>
    by_cases hr : remaining = 0
    · have hnil : row = [] := by simpa [rows,hr] using h
      simp [hnil,hr,rowWeight]
    · simp [rows,hr] at h
  | succ slots ih =>
    obtain ⟨fan,hfan,hrest⟩ := Finset.mem_biUnion.mp h
    by_cases hw : weight fan ≤ remaining
    · rw [ite_eq_left hw] at hrest
      obtain ⟨rest,hr,rfl⟩ := Finset.mem_image.mp hrest
      obtain ⟨hlen,hweight,hall⟩ := ih hr
      refine ⟨by simp [hlen],?_,?_⟩
      · simp only [rowWeight,List.map_cons,List.sum_cons]
        change weight fan + rowWeight rest = remaining
        omega
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hfan
        · exact hall f hf
    · simp [hw] at hrest

def coreNeighbors (core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (v : ℕ) : Finset ℕ :=
  ((core.filter (fun f => v ∈ f)).biUnion id).erase v

def degreeOK (core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (row : FanRow) : Prop :=
  ∀ i : Fin row.length, 4 ≤ (coreNeighbors core i.val).card + (row.get i).length + 1

instance (core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (row : FanRow) : Decidable (degreeOK core row) := by
  unfold degreeOK
  infer_instance

structure Parameter where
  core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex
  fans : FanRow
  deriving DecidableEq

def parameters (branch : Fin 5) : Finset Parameter :=
  let c := DiskCovering.N20.Lower.Classification.CoreData.actual branch
  let options := fanOptions (c.boundary-12) (c.boundary-9) c.deep
  c.representatives.toFinset.biUnion (fun core =>
    ((rows options c.circle c.boundary).filter (fun fans =>
      c.minimumGuards ≤ guards fans ∧ degreeOK core fans)).image (fun fans => ⟨core,fans⟩))

/-- A complete cap/fan presentation attached to one normalized actual core.
The representative choice comes from CoreData's independent orbit theorem;
no membership in `parameters` is a field of this presentation. -/
structure Presentation (branch : Fin 5) (p : Parameter) : Prop where
  core : p.core ∈ (DiskCovering.N20.Lower.Classification.CoreData.actual branch).representatives
  count : p.fans.length = (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle
  fullCycle : rowWeight p.fans = (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
  fans : ∀ fan ∈ p.fans,
    FanPresented ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-12) fan ∧
    weight fan ≤ (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-9 ∧
    ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep = true → fan ≠ [])
  guards : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).minimumGuards ≤ NormalForms.guards p.fans
  degree : degreeOK p.core p.fans

theorem parameters_complete {branch : Fin 5} {p : Parameter}
    (h : Presentation branch p) : p ∈ parameters branch := by
  unfold parameters
  refine Finset.mem_biUnion.mpr ⟨p.core,by simpa using h.core,?_⟩
  refine Finset.mem_image.mpr ⟨p.fans,?_,by cases p; rfl⟩
  exact Finset.mem_filter.mpr
    ⟨rows_complete h.count h.fullCycle (fun f hf => fanOptions_iff.mpr (h.fans f hf)),
      h.guards,h.degree⟩

theorem parameters_sound {branch : Fin 5} {p : Parameter}
    (h : p ∈ parameters branch) : Presentation branch p := by
  obtain ⟨core,hcore,hrow⟩ := Finset.mem_biUnion.mp h
  obtain ⟨fans,hfans,rfl⟩ := Finset.mem_image.mp hrow
  obtain ⟨hrow,hguards,hdegree⟩ := Finset.mem_filter.mp hfans
  obtain ⟨hlen,hweight,hall⟩ := rows_sound hrow
  exact ⟨by simpa using hcore,hlen,hweight,
    fun f hf => fanOptions_iff.mp (hall f hf),hguards,hdegree⟩

end DiskCovering.N20.Lower.Classification.NormalForms
