module

public import DiskCovering.N28.Lower.B16.K9.Shell

@[expose] public section

/-! Number the actual three equal runs of deep vertices around the nine-shell
patch. The first change of colour fixes a run start, and the positive cycle
then fixes the next two starts. -/
namespace DiskCovering.N28.Lower.B16.CentralRuns
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

def band (i : Fin 9) : Fin 3 := ⟨i.val/3,by omega⟩
def ends (c : Fin 3) := Finset.univ.filter (fun i : Fin 9 => band i=c ∨ band ((finRotate 9).symm i)=c)

private theorem four : ∀ c,(ends c).card=4 := by decide +kernel

private def readAt {k : ℕ} (h : k=9) (a : Fin k) : Fin 9 ≃ Fin k :=
  (finCongr h.symm).trans (finCycle a)

private theorem read_zero {k} (h : k=9) (a : Fin k) : readAt h a 0=a := by
  subst k; simp [readAt,finCycle]

private theorem read_next {k} (h : k=9) (a : Fin k) (i : Fin 9) :
    finRotate k (readAt h a i)=readAt h a (finRotate 9 i) := by
  subst k
  change finRotate 9 (i+a)=finRotate 9 i+a
  simp only [finRotate_apply]
  abel

variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

structure Run where
  read : Fin 9 ≃ Fin A.rim.size
  next : ∀ i,finRotate A.rim.size (read i)=read (finRotate 9 i)
  deep : Fin 3 ↪ Fin n
  deep_mem : ∀ c,deep c∈deepSites d
  inside : ∀ i,(A.rim.insideFace (read i)).val={A.rim.vertex (read i),
    A.rim.vertex (read (finRotate 9 i)),deep (band i)}

private theorem change_starts {n k : ℕ} (y : Fin k → Fin n) (x : Fin k)
    (h : y x≠y (finRotate k x)) {T : Finset (Fin k)}
    (ht : T=Finset.univ.filter (fun i => y i=y (finRotate k x)))
    (hf : ∃ a,T={a,finRotate k a,finRotate k (finRotate k a)}) :
    T={finRotate k x,finRotate k (finRotate k x),finRotate k (finRotate k (finRotate k x))} := by
  obtain ⟨a,ha⟩ := hf
  have hin : finRotate k x∈T := by simp [ht]
  have hout : x∉T := by
    rw [ht]
    exact fun hm => h (Finset.mem_filter.mp hm).2
  rw [ha] at hin hout
  simp only [Finset.mem_insert,Finset.mem_singleton] at hin hout
  rcases hin with he|he|he
  · rw [he]; exact ha
  · exact (hout (Or.inl ((finRotate k).injective he))).elim
  · exact (hout (Or.inr (Or.inl ((finRotate k).injective he)))).elim

theorem exists_run (H : K9.DeepCount.Shape A) (h9 : A.rim.size=9) (h3 : (deepSites d).card=3) : Nonempty (Run A) := by
  obtain ⟨y,hy,hr⟩ := H.runs h9 h3
  let any : Fin A.rim.size := ⟨0,by omega⟩
  let z := y any
  obtain ⟨a,ha⟩ := hr z (hy any).1
  let e := readAt h9 a
  have en (i : Fin 9) : finRotate A.rim.size (e i)=e (finRotate 9 i) := read_next h9 a i
  let T (v : Fin n) := Finset.univ.filter (fun i => y i=v)
  have r0 : finRotate 9 (0:Fin 9)=1 := by decide +kernel
  have r1 : finRotate 9 (1:Fin 9)=2 := by decide +kernel
  have r2 : finRotate 9 (2:Fin 9)=3 := by decide +kernel
  have r3 : finRotate 9 (3:Fin 9)=4 := by decide +kernel
  have r4 : finRotate 9 (4:Fin 9)=5 := by decide +kernel
  have r5 : finRotate 9 (5:Fin 9)=6 := by decide +kernel
  have r6 : finRotate 9 (6:Fin 9)=7 := by decide +kernel
  have r7 : finRotate 9 (7:Fin 9)=8 := by decide +kernel
  have hzero : e 0=a := read_zero h9 a
  have ha1 : e 1=finRotate A.rim.size a := by rw [←hzero,en,r0]
  have ha2 : e 2=finRotate A.rim.size (finRotate A.rim.size a) := by rw [←ha1,en,r1]
  have H0 : T z={e 0,e 1,e 2} := by rw [hzero,ha1,ha2]; exact ha
  have label (v) (b c f : Fin 9) (H : T v={e b,e c,e f}) (i : Fin 9) :
      y (e i)=v ↔ i=b ∨ i=c ∨ i=f := by
    have h : y (e i)=v ↔ e i∈T v := by simp [T]
    rw [h,H]
    simp only [Finset.mem_insert,Finset.mem_singleton,e.injective.eq_iff]
  have h20 := (label _ _ _ _ H0 2).mpr (by decide)
  have h30 := (label _ _ _ _ H0 3).not.mpr (by decide)
  have ht3 := change_starts y (e 2) (by
    rw [en,r2,h20]; exact Ne.symm h30)
    (T:=T (y (finRotate _ (e 2)))) rfl (hr _ (hy _).1)
  have H3 : T (y (e 3))={e 3,e 4,e 5} := by simpa only [en,r2,r3,r4] using ht3
  have h53 := (label _ _ _ _ H3 5).mpr (by decide)
  have h63 := (label _ _ _ _ H3 6).not.mpr (by decide)
  have ht6 := change_starts y (e 5) (by
    rw [en,r5,h53]; exact Ne.symm h63)
    (T:=T (y (finRotate _ (e 5)))) rfl (hr _ (hy _).1)
  have H6 : T (y (e 6))={e 6,e 7,e 8} := by simpa only [en,r5,r6,r7] using ht6
  let col : Fin 3 → Fin n := ![z,y (e 3),y (e 6)]
  have hcol (i : Fin 9) (c : Fin 3) : y (e i)=col c ↔ band i=c := by
    fin_cases c
    · change y (e i)=z ↔ _
      rw [label _ _ _ _ H0]
      fin_cases i <;> decide
    · change y (e i)=y (e 3) ↔ _
      rw [label _ _ _ _ H3]
      fin_cases i <;> decide
    · change y (e i)=y (e 6) ↔ _
      rw [label _ _ _ _ H6]
      fin_cases i <;> decide
  have inj : Function.Injective col := by
    intro c t he
    let i : Fin 9 := ⟨3*c.val,by omega⟩
    have hb : band i=c := Fin.ext (by change 3*c.val/3=c.val; omega)
    exact hb.symm.trans ((hcol i t).mp (((hcol i c).mpr hb).trans he))
  refine ⟨⟨e,en,⟨col,inj⟩,?_,?_⟩⟩
  · intro c
    fin_cases c
    · exact (hy any).1
    · exact (hy _).1
    · exact (hy _).1
  · intro i
    rw [(hy (e i)).2,en,(hcol i (band i)).mpr rfl]
    rfl

namespace Run
variable {A} (R : Run A)

private theorem edge_mem (i : Fin 9) (j : Fin 9) (he : j=i ∨ j=finRotate 9 i) :
    A.rim.vertex (R.read j)∈Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (R.deep (band i)) ∩ shellSites d := by
  let f := A.rim.insideFace (R.read i)
  have hs := (Finset.mem_inter.mp (A.rim.vertex_mem (R.read j))).2
  have hD := Finset.mem_sdiff.mp (R.deep_mem (band i))
  have hf : f.val = {A.rim.vertex (R.read i),A.rim.vertex (R.read (finRotate 9 i)),
      R.deep (band i)} := R.inside i
  have hv : A.rim.vertex (R.read j)∈f.val := by
    rw [hf]; rcases he with rfl|rfl <;> simp
  have hz : R.deep (band i)∈f.val := by rw [hf]; simp
  exact Finset.mem_inter.mpr ⟨Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr
    ⟨fun e => hD.2 (e.symm ▸ hs),f.witness,f.witness_mem A.diagram.normalized.no_three_collinear _ hz,
      f.witness_mem A.diagram.normalized.no_three_collinear _ hv⟩,hs⟩

/-- Exactly the four endpoints of a run are shell neighbors of its original
deep center. This determines the port at the common endpoint of two runs. -/
theorem shell_neighbors (H : K9.DeepCount.Shape A) (h9 : A.rim.size=9) (h3 : (deepSites d).card=3)
    (c : Fin 3) : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (R.deep c) ∩ shellSites d) =
      (ends c).image (fun j => A.rim.vertex (R.read j)) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · rintro _ hm
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    rcases (Finset.mem_filter.mp hj).2 with he|he
    · rw [←he]; exact R.edge_mem j j (Or.inl rfl)
    · rw [←he]
      exact R.edge_mem _ j (Or.inr ((finRotate 9).apply_symm_apply j).symm)
  · have inj : Function.Injective (fun j => A.rim.vertex (R.read j)) :=
      A.rim.vertex.injective.comp R.read.injective
    rw [Finset.card_image_of_injective _ inj,four,
      ((H.nine h9 h3).1 _ (R.deep_mem c)).2]

theorem deep_image (h3 : (deepSites d).card=3) : Finset.univ.image R.deep=deepSites d := by
  apply Finset.eq_of_subset_of_card_le
  · rintro _ hm
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hm
    exact R.deep_mem c
  · rw [h3,Finset.card_image_of_injective _ R.deep.injective]
    simp

theorem adjacent_iff (H : K9.DeepCount.Shape A) (h9 : A.rim.size=9) (h3 : (deepSites d).card=3)
    (i : Fin 9) (c : Fin 3) : VoronoiAdjacent d (R.deep c) (A.rim.vertex (R.read i)) ↔ i∈ends c := by
  have hs := (Finset.mem_inter.mp (A.rim.vertex_mem (R.read i))).2
  rw [←Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors]
  rw [←show A.rim.vertex (R.read i)∈Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (R.deep c) ∩ shellSites d ↔
      A.rim.vertex (R.read i)∈Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (R.deep c) by simp [hs],
    R.shell_neighbors H h9 h3]
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    exact (R.read.injective (A.rim.vertex.injective he)) ▸ hj
  · exact fun hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩

theorem base (H : K9.DeepCount.Shape A) (h9 : A.rim.size=9) (h3 : (deepSites d).card=3) (i : Fin 9) :
    K9.NineShell.baseAdvance A (R.read i)=if i.val%3=0 then 1 else 2 := by
  let T := Finset.univ.filter (fun c : Fin 3 => i∈ends c)
  have eq : (deepSites d).filter (fun z => VoronoiAdjacent d z (A.rim.vertex (R.read i)))=T.image R.deep := by
    ext z
    constructor
    · intro hz
      obtain ⟨ht,ha⟩ := Finset.mem_filter.mp hz
      rw [←R.deep_image h3] at ht
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(R.adjacent_iff H h9 h3 i c).mp ha⟩,rfl⟩
    · intro hz
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨R.deep_mem c,(R.adjacent_iff H h9 h3 i c).mpr (Finset.mem_filter.mp hc).2⟩
  rw [K9.NineShell.baseAdvance,eq,Finset.card_image_of_injective _ R.deep.injective]
  change 3-(Finset.univ.filter (fun c : Fin 3 => i∈ends c)).card=_
  fin_cases i <;> decide

def minimal (i : Fin 9) : ℕ := if i.val%3=0 then 1 else 2

/-- With three deep centers the exterior word has precisely one extra
triangle: either an original all-owner ear or a single extra receiving slot. -/
theorem alternatives (H : K9.DeepCount.Shape A) (h16 : C.count=16)
    (hfull : originalBlock A.root=interiorSites d)
    (hd : ∀ z∉unitBoundaryCells d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card)
    (h9 : A.rim.size=9) (h3 : (deepSites d).card=3) :
    (Fintype.card (OwnerFace d)=1 ∧ ∀ i,A.advance (R.read i)=minimal i) ∨
    (IsEmpty (OwnerFace d) ∧ ∃ e : Fin 9,∀ i,A.advance (R.read i)=minimal i+(if i=e then 1 else 0)) := by
  let δ (i : Fin 9) := A.advance (R.read i)-K9.NineShell.baseAdvance A (R.read i)
  have hs : (∑ i,δ i)+Fintype.card (OwnerFace d)=1 := by
    rw [R.read.sum_comp (fun i => A.advance i-K9.NineShell.baseAdvance A i)]
    have h := (H.advance hfull h9 h3).2
    omega
  have hδ (i) : A.advance (R.read i)=minimal i+δ i := by
    dsimp [δ,minimal]
    rw [←R.base H h9 h3]
    exact (Nat.add_sub_of_le (K9.NineShell.advance_lower A hd h9 h3 _)).symm
  by_cases hp : ∃ e,0<δ e
  · obtain ⟨e,he⟩ := hp
    have hle : δ e≤∑ i,δ i := Finset.single_le_sum (fun j _ => Nat.zero_le (δ j)) (Finset.mem_univ _)
    have one : δ e=1 := by omega
    have hz : Fintype.card (OwnerFace d)=0 := by omega
    have hsum := Finset.sum_erase_add (s:=Finset.univ) δ (Finset.mem_univ e)
    have hrest : ∑ j∈Finset.univ.erase e,δ j=0 := by omega
    refine Or.inr ⟨Fintype.card_eq_zero_iff.mp hz,e,fun i => ?_⟩
    rw [hδ]
    by_cases hi : i=e
    · simp [hi,one]
    · have hle' : δ i≤∑ j∈Finset.univ.erase e,δ j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (δ j)) (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
      have hz' : δ i=0 := by omega
      simp [hi,hz']
  · have h0 (i) : δ i=0 := Nat.eq_zero_of_not_pos (fun hi => hp ⟨i,hi⟩)
    simp only [h0,Finset.sum_const_zero,zero_add] at hs
    exact Or.inl ⟨hs,fun i => by simpa only [h0,Nat.add_zero] using hδ i⟩

end Run
end
end DiskCovering.N28.Lower.B16.CentralRuns
