module

public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N20.Lower.Classification.NormalForms.ModelExpansion
public import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage
meta import DiskCovering.N20.Lower.Classification.NormalForms.ModelExpansion
meta import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage

@[expose] public section

/-! The fan degree test follows from the complete actual model's inner
degree.  For circle site i, every neighbor is either an original core
neighbor or one of the fan's successive outer endpoints.  The latter set
has at most fan.length+1 elements, including its first and last guard.
No bound on fan weight and no omitted-face assumption is used. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.ModelDegree
open Geometry.Basic (length)

open DiskCovering.N20.Lower.Classification.CoreEnumeration
open scoped BigOperators

def predecessor (k j : ℕ) : ℕ := (j+k-1)%k

theorem predecessor_lt {k j : ℕ} (hk : 0 < k) : predecessor k j<k := Nat.mod_lt _ hk

theorem predecessor_zero {k : ℕ} (hk : 0 < k) : predecessor k 0=k-1 := by
  simp only [predecessor,zero_add,Nat.mod_eq_of_lt (show k-1<k by omega)]

theorem predecessor_pos {k j : ℕ} (hj : 0 < j) (hjk : j<k) : predecessor k j=j-1 := by
  have he : j+k-1=(j-1)+k := by omega
  rw [predecessor,he,Nat.add_mod_right,Nat.mod_eq_of_lt (show j-1<k by omega)]

theorem successor_predecessor {k j : ℕ} (hk : 0 < k) (hj : j<k) :
    (predecessor k j+1)%k=j := by
  by_cases hz : j=0
  · subst j
    rw [predecessor_zero hk,show k-1+1=k by omega,Nat.mod_self]
  · rw [predecessor_pos (by omega) hj,show j-1+1=j by omega,Nat.mod_eq_of_lt hj]

theorem mem_neighbors {F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex} {v w : ℕ} :
    w ∈ coreNeighbors F v ↔ w≠v ∧ ∃ f ∈ F,v ∈ f ∧ w ∈ f := by
  simp only [coreNeighbors,Finset.mem_erase,Finset.mem_biUnion,Finset.mem_filter]
  constructor
  · rintro ⟨hne,f,⟨hf,hv⟩,hw⟩
    exact ⟨hne,f,hf,hv,hw⟩
  · rintro ⟨hne,f,hf,hv,hw⟩
    exact ⟨hne,f,⟨hf,hv⟩,hw⟩

def fanSites (B : ℕ) (fans : FanRow) (i : Fin fans.length) : Finset ℕ :=
  (Finset.range ((fans.get i).length+1)).image
    (fun q => (rowStart fans i.val+capStart (fans.get i) q)%B)

theorem fanSites_card (B : ℕ) (fans : FanRow) (i : Fin fans.length) :
    (fanSites B fans i).card ≤ (fans.get i).length+1 := by
  exact (Finset.card_image_le).trans (by simp)

theorem fanSites_first (B : ℕ) (fans : FanRow) (i : Fin fans.length) :
    rowStart fans i.val%B ∈ fanSites B fans i := by
  exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩

theorem fanSites_last (B : ℕ) (fans : FanRow) (i : Fin fans.length) :
    (rowStart fans i.val+weight (fans.get i))%B ∈ fanSites B fans i := by
  exact Finset.mem_image.mpr ⟨(fans.get i).length,
    Finset.mem_range.mpr (by omega),by rw [capStart_length]⟩

theorem fanSites_left (B : ℕ) (fans : FanRow) (i : Fin fans.length)
    (j : Fin (fans.get i).length) :
    (rowStart fans i.val+capStart (fans.get i) j.val)%B ∈ fanSites B fans i := by
  exact Finset.mem_image.mpr ⟨j.val,Finset.mem_range.mpr (by have := j.isLt; omega),rfl⟩

theorem fanSites_right (B : ℕ) (fans : FanRow) (i : Fin fans.length)
    (j : Fin (fans.get i).length) :
    (rowStart fans i.val+capStart (fans.get i) j.val+((fans.get i).get j).removed+1)%B ∈
      fanSites B fans i := by
  refine Finset.mem_image.mpr ⟨j.val+1,Finset.mem_range.mpr (by have := j.isLt; omega),?_⟩
  rw [capStart_succ]
  simp only [Nat.add_assoc]

theorem next_guard_is_last {B k : ℕ} (fans : FanRow)
    (hcount : fans.length=k) (hfull : rowWeight fans=B) (hk : 0 < k)
    (i j : Fin fans.length) (hi : i.val=predecessor k j.val) :
    rowStart fans j.val%B=(rowStart fans i.val+weight (fans.get i))%B := by
  by_cases hj : j.val=0
  · have hilast : i.val+1=fans.length := by
      rw [hj,predecessor_zero hk] at hi
      omega
    have hs := rowStart_succ fans i
    rw [hilast,rowStart_length,hfull] at hs
    rw [hj,rowStart_zero,←hs]
    simp
  · have hjk : j.val<k := by simpa only [←hcount] using j.isLt
    have he : i.val+1=j.val := by
      rw [predecessor_pos (by omega) hjk] at hi
      omega
    rw [←he,rowStart_succ]

theorem next_guard_mem {B k : ℕ} (fans : FanRow)
    (hcount : fans.length=k) (hfull : rowWeight fans=B) (hk : 0 < k)
    (i j : Fin fans.length) (hi : i.val=predecessor k j.val) :
    rowStart fans j.val%B ∈ fanSites B fans i := by
  rw [next_guard_is_last fans hcount hfull hk i j hi]
  exact fanSites_last B fans i

theorem outerCap_vertex_lt {B position : ℕ} (hB : 0 < B) (cap : Cap)
    {f : Face} (hf : f ∈ outerCap B position cap) {v : ℕ} (hv : v ∈ f) : v<B := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
  exact Nat.mod_lt _ hB

def CycleNeighbors (k : ℕ) (core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : Prop :=
  ∀ i : Fin k,predecessor k i.val ∈ coreNeighbors core i.val ∧
    (i.val+1)%k ∈ coreNeighbors core i.val

instance (k : ℕ) (core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : Decidable (CycleNeighbors k core) := by
  unfold CycleNeighbors
  infer_instance

/-- Both neighbors on the original inner circle occur in every one of
the 336 complete labelled cores, including all deep-star fillings. -/
def coreCycleCheck (branch : Fin 5) : Bool :=
  let c := DiskCovering.N20.Lower.Classification.CoreData.actual branch
  (cores c.circle c.deep).checkAll fun core => decide (CycleNeighbors c.circle core)

theorem coreCycleCheck_true (branch : Fin 5) : coreCycleCheck branch=true := by
  revert branch; native_decide

theorem actual_core_cycle (branch : Fin 5) {core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (hcore : core ∈ cores (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep) :
    CycleNeighbors (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle core := by
  have hc := coreCycleCheck_true branch
  unfold coreCycleCheck at hc
  simp only [Finset.checkAll_eq_true, decide_eq_true_eq] at hc
  exact hc core hcore

theorem core_neighbor_shift {B : ℕ} {core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex} {i w : ℕ}
    (hne : w≠B+i) {f : Face} (hf : f ∈ shiftCore B core)
    (hi : B+i ∈ f) (hw : w ∈ f) :
    w ∈ (coreNeighbors core i).image (fun v => B+v) := by
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hi
  have hai : a=i := Nat.add_left_cancel hea
  subst a
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw
  apply Finset.mem_image.mpr
  refine ⟨b,mem_neighbors.mpr ⟨?_,g,hg,ha,hb⟩,rfl⟩
  exact fun he => hne (congrArg (B+·) he)

theorem guard_neighbor {B k : ℕ} (p : Parameter)
    (hB : 0 < B) (hk : 0 < k) (hcount : p.fans.length=k)
    (hfull : rowWeight p.fans=B) (hcore : CycleNeighbors k p.core)
    (i j : Fin p.fans.length) (w : ℕ) (hne : w≠B+i.val)
    (hi : B+i.val ∈ triangle (rowStart p.fans j.val%B)
      (B+predecessor k j.val) (B+j.val))
    (hw : w ∈ triangle (rowStart p.fans j.val%B)
      (B+predecessor k j.val) (B+j.val)) :
    w ∈ (coreNeighbors p.core i.val).image (fun v => B+v) ∪ fanSites B p.fans i := by
  have ho : rowStart p.fans j.val%B<B := Nat.mod_lt _ hB
  have hjk : j.val<k := by simpa only [←hcount] using j.isLt
  have hik : i.val<k := by simpa only [←hcount] using i.isLt
  simp only [triangle,Finset.mem_insert,Finset.mem_singleton] at hi hw
  rcases hi with hi | hi | hi
  · omega
  · have hip : i.val=predecessor k j.val := by omega
    rcases hw with hw | hw | hw
    · apply Finset.mem_union_right
      rw [hw]
      exact next_guard_mem p.fans hcount hfull hk i j hip
    · exact False.elim (hne (by omega))
    · apply Finset.mem_union_left
      have hnext : (i.val+1)%k=j.val := by
        rw [hip]
        exact successor_predecessor hk hjk
      refine Finset.mem_image.mpr ⟨j.val,?_,hw.symm⟩
      rw [←hnext]
      exact (hcore ⟨i.val,hik⟩).2
  · have hij : i=j := Fin.ext (by omega)
    subst j
    rcases hw with hw | hw | hw
    · apply Finset.mem_union_right
      rw [hw]
      exact fanSites_first B p.fans i
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨predecessor k i.val,(hcore ⟨i.val,hik⟩).1,hw.symm⟩
    · exact False.elim (hne hw)

theorem bbi_neighbor {B : ℕ} (p : Parameter) (hB : 0 < B)
    (i j : Fin p.fans.length) (q : Fin (p.fans.get j).length)
    (w : ℕ) (hne : w≠B+i.val)
    (hi : B+i.val ∈ triangle
      ((rowStart p.fans j.val+capStart (p.fans.get j) q.val)%B)
      ((rowStart p.fans j.val+capStart (p.fans.get j) q.val+
        ((p.fans.get j).get q).removed+1)%B) (B+j.val))
    (hw : w ∈ triangle
      ((rowStart p.fans j.val+capStart (p.fans.get j) q.val)%B)
      ((rowStart p.fans j.val+capStart (p.fans.get j) q.val+
        ((p.fans.get j).get q).removed+1)%B) (B+j.val)) :
    w ∈ fanSites B p.fans i := by
  have hl := Nat.mod_lt (rowStart p.fans j.val+capStart (p.fans.get j) q.val) hB
  have hr := Nat.mod_lt (rowStart p.fans j.val+capStart (p.fans.get j) q.val+
    ((p.fans.get j).get q).removed+1) hB
  simp only [triangle,Finset.mem_insert,Finset.mem_singleton] at hi hw
  have hij : i=j := by
    apply Fin.ext
    rcases hi with hi | hi | hi <;> omega
  subst j
  rcases hw with hw | hw | hw
  · rw [hw]
    exact fanSites_left B p.fans i q
  · rw [hw]
    exact fanSites_right B p.fans i q
  · exact False.elim (hne hw)

theorem model_neighbors_subset {B k : ℕ} (p : Parameter)
    (hB : 0 < B) (hk : 0 < k) (hcount : p.fans.length=k)
    (hfull : rowWeight p.fans=B) (hcore : CycleNeighbors k p.core)
    (i : Fin p.fans.length) :
    coreNeighbors (model B k p) (B+i.val) ⊆
      (coreNeighbors p.core i.val).image (fun v => B+v) ∪ fanSites B p.fans i := by
  intro w hw
  obtain ⟨hne,f,hf,hi,hw⟩ := mem_neighbors.mp hw
  rcases (model_mem B k p f).1 hf with hf | ⟨j,hf⟩
  · exact Finset.mem_union_left _ (core_neighbor_shift hne hf hi hw)
  · rcases hf with hf | ⟨q,hf⟩
    · rw [hf] at hi hw
      exact guard_neighbor p hB hk hcount hfull hcore i j w hne hi hw
    · rcases hf with hf | hf
      · rw [hf] at hi hw
        exact Finset.mem_union_right _ (bbi_neighbor p hB i j q w hne hi hw)
      · have hiB := outerCap_vertex_lt hB ((p.fans.get j).get q) hf hi
        omega

theorem model_degree_upper {B k : ℕ} (p : Parameter)
    (hB : 0 < B) (hk : 0 < k) (hcount : p.fans.length=k)
    (hfull : rowWeight p.fans=B) (hcore : CycleNeighbors k p.core)
    (i : Fin p.fans.length) :
    (coreNeighbors (model B k p) (B+i.val)).card ≤
      (coreNeighbors p.core i.val).card+(p.fans.get i).length+1 := by
  have hsub := Finset.card_le_card (model_neighbors_subset p hB hk hcount hfull hcore i)
  have hu := Finset.card_union_le
    ((coreNeighbors p.core i.val).image (fun v => B+v)) (fanSites B p.fans i)
  have hc : ((coreNeighbors p.core i.val).image (fun v => B+v)).card=
      (coreNeighbors p.core i.val).card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  rw [hc] at hu
  have hf := fanSites_card B p.fans i
  omega

theorem degreeOK_of_irredundant (branch : Fin 5) (p : Parameter)
    (hcore : p.core ∈ cores (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep)
    (hcount : p.fans.length=(DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle)
    (hfull : rowWeight p.fans=(DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary)
    (hirred : Irredundant (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
      (model (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p)) :
    degreeOK p.core p.fans := by
  have hshape : 0 < (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary ∧
      0 < (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle ∧
      (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary+(DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle ≤ 20 := by
    fin_cases branch <;> norm_num [DiskCovering.N20.Lower.Classification.CoreData.actual,DiskCovering.N20.Lower.Classification.CoreData.branch0,DiskCovering.N20.Lower.Classification.CoreData.branch1,
      DiskCovering.N20.Lower.Classification.CoreData.branch2,DiskCovering.N20.Lower.Classification.CoreData.branch3,DiskCovering.N20.Lower.Classification.CoreData.branch4]
  intro i
  have hi : i.val<(DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle := by simpa only [←hcount] using i.isLt
  have hl := hirred.degree ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary+i.val) (by omega) (by omega)
  have hu := model_degree_upper p hshape.1 hshape.2.1 hcount hfull
    (actual_core_cycle branch hcore) i
  omega

end DiskCovering.N20.Lower.Classification.NormalForms.ModelDegree
