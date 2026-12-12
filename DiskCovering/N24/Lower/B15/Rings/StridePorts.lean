module

public import DiskCovering.N24.Lower.B15.Rings.StrideFans

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.StrideGeometry
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.Circle DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.SignedAngle DiskCovering.N24.Lower.B15.Rings.ActualClock DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Minimality.B13OwnerArea
open scoped Classical BigOperators
noncomputable section

/-- The index of a positive shell fan labels its ending guard. The first
positive fan in increasing canonical shell order ends at guard zero. -/
structure Ports (w : Word) (K : ℕ) where
  host : Fin K→Fin 8
  label : Fin 8→Fin K
  identifies : ∀ i,label (host i)=i
  positive : ∀ i,0<w (host i)
  support : ∀ j,host (label j)=j ∨ w j=0 ∧ finRotate 8 (host (label j))=j
  successor : ∀ i,let h:=host i
    finRotate 8 h=host (finRotate K i) ∨ w (finRotate 8 h)=0 ∧
      finRotate 8 (finRotate 8 h)=host (finRotate K i)

def sevenHost (z : Fin 8) (u : Fin 7) : Fin 8 :=
  ⟨u.val+if z.val≤u.val then 1 else 0,by have h:=u.isLt;split <;> omega⟩
def sevenLabel (z j : Fin 8) : Fin 7 :=
  ⟨(if j.val<z.val then j.val else j.val+6)%7,by omega⟩

theorem sevenTable (z : Fin 8) :
    (∀ i,sevenLabel z (sevenHost z i)=i ∧ sevenHost z i≠z) ∧
    (∀ j,sevenHost z (sevenLabel z j)=j ∨ j=z ∧ finRotate 8 (sevenHost z (sevenLabel z j))=j) ∧
    ∀ i,finRotate 8 (sevenHost z i)=sevenHost z (finRotate 7 i) ∨
      finRotate 8 (sevenHost z i)=z ∧ finRotate 8 z=sevenHost z (finRotate 7 i) := by
  revert z;decide +kernel

def seven (w : Word) (z : Fin 8) (zeros : ∀ j,w j=0 ↔ j=z) : Ports w 7 where
  host := sevenHost z
  label := sevenLabel z
  identifies := fun i=>((sevenTable z).1 i).1
  positive := fun i=>Nat.pos_of_ne_zero (fun h=>((sevenTable z).1 i).2 ((zeros _).mp h))
  support := fun j=>((sevenTable z).2.1 j).imp_right (fun h=>⟨(zeros _).mpr h.1,h.2⟩)
  successor := fun i=>((sevenTable z).2.2 i).imp_right (fun h=>⟨(zeros _).mpr h.1,by simpa only [h.1] using h.2⟩)

def eight (w : Word) (pos : ∀ j,0<w j) : Ports w 8 where
  host := id
  label := id
  identifies := fun _=>rfl
  positive := pos
  support := fun _=>Or.inl rfl
  successor := fun _=>Or.inl rfl

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C) (a : Action)
theorem guard_numbers (hr : R≤comparisonRadius) (hb : D.B=15) :
    let W:=width D C H a
    ((B14.SupportCircle.used D C.rim).card=7 → ∃ z : Fin 8,∀ j,W j=0 ↔ j=z) ∧
    ((B14.SupportCircle.used D C.rim).card=8 → ∀ j,0<W j) := by
  let S:=Finset.univ.filter (fun j : Fin 8=>len D C H a j=0)
  let p:=(List.finRange 8).filter (fun j=>0<len D C H a j)
  have pcard:=DiskCovering.N24.Lower.B15.Rings.Admissible.active_count D C H a hr hb
  have card : S.card+(B14.SupportCircle.used D C.rim).card=8 := by
    have q : Finset.univ.filter (fun j : Fin 8=>¬len D C H a j=0)=p.toFinset := by
      ext v;simp [p,Nat.pos_iff_ne_zero]
    have all:=Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun j : Fin 8=>len D C H a j=0)
    rw [q,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),←pcard] at all
    simpa only [Finset.card_univ,Fintype.card_fin] using all
  have same (j : Fin 8) : width D C H a j=0 ↔ len D C H a j=0 := by
    let s:=order D C H a j
    constructor
    · intro zero
      have q:=B14.NoAttachment.run_forward D (guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim s)) (guard D C s)
      change B14.Footprint.run D _ (width D C H a j)=_ at q
      rw [zero] at q
      have L:=(DiskCovering.N24.Lower.B15.ZeroFans.zero_degree D C s q).1
      change (star D C s).length-3=0;omega
    · intro zero
      have q:=DiskCovering.N24.Lower.B15.Rings.Admissible.equal_guards D C (s:=s) zero
      change DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward (guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim s)) (guard D C s)=0
      rw [q];simp [DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward]
  constructor
  · intro seven
    obtain ⟨z,eq⟩:=Finset.card_eq_one.mp (show S.card=1 by omega)
    exact ⟨z,fun j=>(same j).trans (by have h:=Finset.ext_iff.mp eq j;simpa only [S,
      Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using h)⟩
  · intro eight j
    have eq : S=∅ := Finset.card_eq_zero.mp (by omega)
    by_contra! zero
    have mem : j∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,(same j).mp (by omega)⟩
    simp only [eq, Finset.notMem_empty] at mem

variable {K : ℕ} (P : Ports (width D C H a) K)

def anchor (i : Fin K) := finish D C H a (P.host i)
def stride (i : Fin K) := width D C H a (P.host (finRotate K i))
def gain (i : Fin K) := fanGap D C H a (P.host (finRotate K i))

theorem original_guard (hr : R≤comparisonRadius) (hb : D.B=15) (j : Fin 8) :
    anchor D C H a P (P.label j)=finish D C H a j := by
  rcases P.support j with eq|⟨zero,next⟩
  · exact congrArg (finish D C H a) eq
  · have joined:=DiskCovering.N24.Lower.B15.Rings.ActualClock.joins D C H hb a hr (P.host (P.label j))
    rw [next] at joined
    exact joined.trans (zero_ends D C H a hr hb j zero).1

theorem guard_set (hr : R≤comparisonRadius) (hb : D.B=15) :
    Finset.univ.image (anchor D C H a P)=B14.SupportCircle.used D C.rim := by
  rw [←nodup_guard_set D C H a hr hb]
  ext v
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨k,e⟩=>⟨P.host k,e⟩,fun ⟨j,e⟩=>⟨P.label j,(original_guard D C H a P hr hb j).trans e⟩⟩

theorem start_next (hr : R≤comparisonRadius) (hb : D.B=15) (i : Fin K) :
    anchor D C H a P i=start D C H a (P.host (finRotate K i)) := by
  let h:=P.host i
  have A:=DiskCovering.N24.Lower.B15.Rings.ActualClock.joins D C H hb a hr h
  rcases P.successor i with single|⟨zero,after⟩
  · change finish D C H a h = start D C H a (finRotate 8 h) at A
    rw [single] at A
    exact A
  · have Z := (zero_ends D C H a hr hb (finRotate 8 h) zero).1
    have B := DiskCovering.N24.Lower.B15.Rings.ActualClock.joins D C H hb a hr (finRotate 8 h)
    change finish D C H a (finRotate 8 h) = start D C H a (finRotate 8 (finRotate 8 h)) at B
    rw [after] at B
    exact A.trans (Z.trans B)

theorem gains_sum (hr : R≤comparisonRadius) (hb : D.B=15) :
    (∑ i,gain D C H a P i)=1 := by
  let g:=fanGap D C H a
  have inj : Function.Injective P.host:=Function.LeftInverse.injective P.identifies
  have remaining : ∀ j∈(Finset.univ : Finset (Fin 8)),j∉Finset.univ.image P.host → g j=0 := by
    intro j _ off;rcases P.support j with h|h
    · exact False.elim (off (Finset.mem_image.mpr ⟨P.label j,Finset.mem_univ _,h⟩))
    · exact (zero_ends D C H a hr hb j h.1).2
  calc
    (∑ i,gain D C H a P i)=∑ i,g (P.host i):=Equiv.sum_comp (finRotate K) (fun i=>g (P.host i))
    _=∑ j∈Finset.univ.image P.host,g j := (Finset.sum_image (fun _ _ _ _ h=>inj h)).symm
    _=∑ j,g j := Finset.sum_subset (Finset.subset_univ _) remaining
    _=1 := cycle D C H a hr

structure Physical : Prop where
  responsible : 1-(15-(K:ℝ))*arcMax≤∑ i,share D (anchor D C H a P i)
  realized : ∀ i,turn (p D (anchor D C H a P i)) (p D (anchor D C H a P (finRotate K i)))=
    (if flip a then -1 else 1)*gain D C H a P i
  gap_caps : ∀ i,0≤gain D C H a P i ∧ gain D C H a P i≤cap (stride D C H a P i)
  gap_local : ∀ i,gain D C H a P i≤
    (share D (anchor D C H a P i)+share D (anchor D C H a P (finRotate K i)))/2+
      ((stride D C H a P i-1:ℕ):ℝ)*arcMax
  mass : (∑ i,gain D C H a P i)=1
  barycentric : ∃ x : Fin K→ℝ,(∀ h,0≤x h) ∧ (∑ h,x h)=1 ∧
    (∀ j,gain D C H a P j=cap (stride D C H a P j)-excess (fun k=>cap (stride D C H a P k))*x j) ∧
    ∀ j,phasePrefix (gain D C H a P) j=∑ h,x h*vertex (fun i=>cap (stride D C H a P i)) h j

theorem physical (hr : R≤comparisonRadius) (hb : D.B=15) (count : (B14.SupportCircle.used D C.rim).card=K)
    (pos : 0<K) : Physical D C H a P := by
  have E:=guard_set D C H a P hr hb
  have size : (Finset.univ.image (anchor D C H a P)).card=(Finset.univ : Finset (Fin K)).card := by
    rw [E,count,Finset.card_univ,Fintype.card_fin]
  have inj : Function.Injective (anchor D C H a P) :=
    fun _ _ e=>(Finset.card_image_iff.mp size) (Finset.mem_univ _) (Finset.mem_univ _) e
  have resp:=responsibility D (D.rho_lt.le.trans hr) (B14.SupportCircle.used D C.rim)
  have owners : (D.B : ℝ) = 15 := by exact_mod_cast hb
  rw [owners, count, ← E, Finset.sum_image (fun _ _ _ _ h => inj h)] at resp
  have ends (i : Fin K):=start_next D C H a P hr hb i
  have bounds (i : Fin K):=fan_bounds D C H a hr hb (P.host (finRotate K i)) (P.positive _)
  have caps (i : Fin K) : gain D C H a P i≤cap (stride D C H a P i) := (bounds i).2.1
  have total:=gains_sum D C H a P hr hb
  refine ⟨resp,?_,fun i=>⟨(bounds i).1,caps i⟩,?_,total,
    (simplex pos _ _ caps total).2⟩
  · intro i
    rw [ends i]
    exact fan_turn D C H a hr hb (P.host (finRotate K i))
  · intro i
    rw [ends i]
    exact (bounds i).2.2

end
end DiskCovering.N24.Lower.B15.Rings.StrideGeometry
