module

public import DiskCovering.N25.Lower.B16.Wheel.Reduction
public import DiskCovering.N25.Lower.B16.Wheel.Circuit.Catalog
public import DiskCovering.N25.Lower.Exact.IntegerLinearCertificate

@[expose] public section

/-! Each admissible labelled composition carries one proposed change of
frame and one canonical route number. The exhaustive list check compares
eight digits and never reruns a geometric certificate. -/

namespace DiskCovering.N25.Lower.B16.Wheel.Dispatch
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open DiskCovering.N25.Lower.Exact.LinearCertificate.IntegerPartition DiskCovering.Exact.Certificate.CompactData

def listWord (v : List Nat) : DiskCovering.N25.Lower.B16.Wheel.Frame.Word := fun i => v.getD i.val 0

def eligible (v : List Nat) : Bool :=
  let w := listWord v
  Finset.univ.checkAll (fun i : Fin 8 => decide (w i≤5) &&
    (if w i=0 then Finset.univ.checkAll (fun j : Fin 8 => decide (w j=0 → i=j)) else true))

def candidates (f : Nat) : List (List Nat) :=
  (((compositions 7 (16-f)).map (List.cons f)).filter eligible)

def hard (k : Fin 6) : DiskCovering.N25.Lower.B16.Wheel.Frame.Word :=
  ![![0,3,2,2,2,2,2,3],![1,2,2,2,2,2,2,3],![1,2,2,2,2,2,3,2],
    ![1,2,2,2,2,3,2,2],![1,2,2,2,3,2,2,2],![2,2,2,2,2,2,2,2]] k

def orient (k : Nat) : CyclicMap 8 := ⟨⟨(k/2)%8,by omega⟩,k%2==1⟩

def target (k : Nat) : DiskCovering.N25.Lower.B16.Wheel.Frame.Word :=
  if e : k<541 then DiskCovering.N25.Lower.B16.Wheel.Frame.word (EnergyBlocks.Energy.source (sparseSource ⟨k,e⟩))
  else if p : k<2149 then DiskCovering.N25.Lower.B16.Wheel.Circuit.chart (DiskCovering.N25.Lower.B16.Wheel.Circuit.digits ⟨k-541,by omega⟩)
  else hard ⟨(k-2149)%6,by omega⟩

/-- Materialize the light source words once per routing gate. The kernel
relates the array to the independently checked original source indices. -/
def routeTable : Vector (Vector Nat 8) 2155 := Vector.ofFn fun i =>
  Vector.ofFn (target i.val)

def fits (v : List Nat) (code : Nat) : Bool :=
  if hk : code/16<2155 then
    let row := routeTable.get ⟨code/16,hk⟩
    Finset.univ.checkAll (fun i : Fin 8 => decide (row.get i=DiskCovering.N25.Lower.B16.Wheel.Frame.step (orient code) (listWord v) i))
  else false

def matchRows : List (List Nat) → List Nat → Bool
  | [],[] => true
  | x::xs,k::ks => fits x k && matchRows xs ks
  | _,_ => false

def check (first : Nat) (p : Payload) : Bool :=
  match DiskCovering.Exact.Certificate.PackedData.parse p (readList readNat) with
  | some codes => matchRows (candidates first) codes
  | none => false

def Covers (f : Nat) : Prop := ∀ v∈candidates f,∃ k,fits v k=true

theorem check_sound (first : Nat) (p : Payload) (ok : check first p=true) : Covers first := by
  have member (xs : List (List Nat)) (ks : List Nat) (hd : matchRows xs ks=true) :
      ∀ v∈xs,∃ k,fits v k=true := by
    induction xs generalizing ks with
    | nil => simp
    | cons x xs ih =>
      cases ks with
      | nil => simp [matchRows] at hd
      | cons k ks =>
        obtain ⟨tested,rest⟩ := Bool.and_eq_true_iff.mp hd
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hm
        · exact ⟨k,tested⟩
        · exact ih ks rest v hm
  cases code : DiskCovering.Exact.Certificate.PackedData.parse p (readList readNat) with
  | none => simp [check,code] at ok
  | some ks => exact member _ ks (by simpa [check,code] using ok)

theorem «matches» (v : List Nat) (k : Nat) (h : fits v k=true) :
    k/16<2155 ∧ target (k/16)=DiskCovering.N25.Lower.B16.Wheel.Frame.step (orient k) (listWord v) := by
  by_cases hk : k/16<2155
  · refine ⟨hk,?_⟩
    funext i
    have hc : Finset.univ.checkAll (fun j : Fin 8 => decide (
        (routeTable.get ⟨k/16,hk⟩).get j=DiskCovering.N25.Lower.B16.Wheel.Frame.step (orient k) (listWord v) j))=true := by
      simpa only [fits,dite_eq_left hk] using h
    have het := of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp hc i (Finset.mem_univ _))
    simpa only [routeTable,DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn] using het
  · simp [fits,hk] at h

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16) (A : Ordered C hB)

def tail : List Nat := [A.steps 1,A.steps 2,A.steps 3,A.steps 4,A.steps 5,A.steps 6,A.steps 7]
def raw : List Nat := A.steps 0::tail C hB A

theorem chart_raw : listWord (raw C hB A)=A.steps := by
  funext i
  fin_cases i <;> rfl

theorem actual_member : raw C hB A ∈ candidates (A.steps 0) := by
  have total := A.total
  simp only [Fin.sum_univ_eight] at total
  have amount : (tail C hB A).sum=16-A.steps 0 := by
    change A.steps 1+(A.steps 2+(A.steps 3+(A.steps 4+(A.steps 5+(A.steps 6+(A.steps 7+0))))))=16-A.steps 0
    omega
  have mem := compositions_complete (tail C hB A)
  rw [amount,show (tail C hB A).length=7 from rfl] at mem
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨tail C hB A,mem,rfl⟩,?_⟩
  change Finset.univ.checkAll (fun i : Fin 8 => decide (listWord (raw C hB A) i≤5) &&
      (if listWord (raw C hB A) i=0 then Finset.univ.checkAll
        (fun j : Fin 8 => decide (listWord (raw C hB A) j=0 → i=j)) else true))=true
  rw [chart_raw]
  apply (Finset.checkAll_eq_true _ _).mpr
  intro i _
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (A.short i),?_⟩
  by_cases z : A.steps i=0
  · rw [ite_eq_left z]
    apply (Finset.checkAll_eq_true _ _).mpr
    exact fun j _ => decide_eq_true (DiskCovering.N25.Lower.B16.Wheel.Ordered.zero_unique C hB A i j z)
  · rw [ite_eq_right z]

theorem circuit_rejected (P : CatalogPlacement C hB) (wheel : P.row=21) (m : CyclicMap 8) (k : Fin 1608)
    (shape : DiskCovering.N25.Lower.B16.Wheel.Circuit.chart (DiskCovering.N25.Lower.B16.Wheel.Circuit.digits k)=DiskCovering.N25.Lower.B16.Wheel.Frame.step m A.steps) : False := by
  let e := Circuit.Catalog.entries k
  have bind : DiskCovering.N25.Lower.B16.Wheel.Circuit.digits k=e.digits := Circuit.Catalog.sourceData_binding k
  rw [bind] at shape
  obtain ⟨sparse,cut⟩ := Bool.and_eq_true_iff.mp (Circuit.Catalog.actual_check k)
  let H := DiskCovering.N25.Lower.B16.Wheel.Circuit.header e.digits
  have occ := DiskCovering.N25.Lower.B16.Wheel.Frame.occurs C hB A m P wheel H shape sparse
  obtain ⟨model⟩ := DiskCovering.N25.Lower.B16.Wheel.Energy.of_faces C hB H _ _ occ
  exact DiskCovering.N25.Lower.B16.Wheel.Circuit.impossible model C.cover.1 C.radius_lt e.proof cut

theorem reduce (P : CatalogPlacement C hB) (wheel : P.row=21) (gate : Covers (A.steps 0)) :
    ∃ (m : CyclicMap 8) (i : Fin 6),hard i=DiskCovering.N25.Lower.B16.Wheel.Frame.step m A.steps := by
  obtain ⟨k,hk⟩ := gate _ (actual_member C hB A)
  obtain ⟨bound,binding⟩ := «matches» _ k hk
  rw [chart_raw] at binding
  by_cases e : k/16<541
  · exact (sparse_rejected C hB P wheel A (orient k) ⟨k/16,e⟩ (by simpa only [target,dite_eq_left e] using binding)).elim
  · by_cases p : k/16<2149
    · exact (circuit_rejected C hB A P wheel (orient k) ⟨k/16-541,by omega⟩
        (by simpa only [target,dite_eq_right e,dite_eq_left p] using binding)).elim
    · exact ⟨orient k,⟨(k/16-2149)%6,by omega⟩,by simpa only [target,dite_eq_right e,dite_eq_right p] using binding⟩

end DiskCovering.N25.Lower.B16.Wheel.Dispatch
