module

public import DiskCovering.N29.Lower.B18.DuplicateData
public import DiskCovering.N29.Lower.B18.PortMultiplicity
public import DiskCovering.N29.Lower.B18.PortQuartic
meta import DiskCovering.N29.Lower.B18.DuplicateData
meta import DiskCovering.N29.Lower.B18.PortMultiplicity
meta import DiskCovering.N29.Lower.B18.PortQuartic

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Duplicate
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval
open scoped BigOperators

def localCap (i : Fin 9) : ℚ := angleCap (decide (i=0))
def newCap (p : Fin 36) : ℚ := ∑ i∈mask p,localCap i
def bank : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank := ⟨(∑ i,localCap i)/2-6283185/2000000,newCap,amp,
  fun p => modes.get (modeId.get p),ticks.get,14850000⟩
def charge : ℚ := 17/100
def mult (i : Fin 9) : ℕ := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.multiplicity {0} i

theorem checked : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Checks bank ∧
    (∀ i,capRun (rimWeight i) (charge/mult i) (caps.get i) ⟨DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-1,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q⟩ 28=true) ∧
    (unitCost+(∑ i,caps.get i)-charge*(3141592/1000000-10*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap)<1484/1000) ∧
    (∀ i,0≤rimWeight i ∧ 0<mult i) := by native_decide

noncomputable section
private theorem perm_slot_eight : ∀ j i : Fin 9, slot (perm j i) 8 = perm j (slot i 8) := by
  change ∀ j i : Fin 9, slot (slot j i.val) 8 = slot j (slot i 8).val
  decide +kernel

private theorem rotated_mem {n : ℕ} (o : Fin 9→Fin n) (j i : Fin 9) :
    i∈duplicates (o ∘ perm j) ↔ perm j i∈duplicates o := by
  simp only [duplicates,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,commutes]

private theorem rotated_demand {n : ℕ} {d : Fin n→Point} {r : ℝ}
    (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    (o : Fin 9→Fin n) (j : Fin 9) (H : Members o) (owner : ∀ i,o i∈positiveOwners d)
    (id : duplicates (o ∘ perm j)={0}) :
    Real.pi-10*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d ((o ∘ perm j) i)))/(mult i:ℝ) := by
  have image : (duplicates (o ∘ perm j)).image (perm j)=duplicates o := by
    ext i
    constructor
    · intro h
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      exact (rotated_mem o j k).mp hk
    · intro h
      obtain ⟨k,rfl⟩ := (perm j).surjective i
      exact Finset.mem_image.mpr ⟨k,(rotated_mem o j k).mpr h,rfl⟩
  have cnt : (duplicates o).card=1 := by rw [←image,id]; simp
  have hmul (i) : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.multiplicity (duplicates o) (perm j i)=mult i := by
    have comm := perm_slot_eight j i
    simp only [mult,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.multiplicity,comm,←rotated_mem,id]
  have total := repeated_demand L hu hb o H owner
  rw [cnt] at total
  let M (i : Fin 9) := beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i)))/(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.multiplicity (duplicates o) i:ℝ)
  have transport := (Equiv.sum_comp (perm j) M).symm
  change Real.pi-((9+1:ℕ):ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap≤∑ i,M i at total
  rw [transport] at total
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at total
  simpa only [M,hmul,Function.comp_apply] using total

private theorem cost {n : ℕ} (d : Fin n→Point) (o : Fin 9→Fin n)
    (rad : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (demand : Real.pi-10*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i)))/(mult i:ℝ)) :
    (∑ e : Fin 60,(normalizedWeight e:ℝ)*rodCap d o e)<1484/1000 := by
  let β (i : Fin 9) := beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i)))/(mult i:ℝ)
  have lp : 0≤charge := by norm_num [charge]
  have single (i : Fin 9) : (rimWeight i:ℝ)*(1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-radial (d (o i)))^2+(charge:ℝ)*β i≤(caps.get i:ℝ) := by
    have h := cap_price (checked.2.1 i) (checked.2.2.2 i).1
      (div_nonneg lp (Nat.cast_nonneg _)) (rad i)
    push_cast at h
    convert h using 1; dsimp [β]; ring
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => single i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at total
  have cap : (unitCost:ℝ)+(∑ i,(caps.get i:ℝ))-(charge:ℝ)*(3141592/1000000-10*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ))<1484/1000 := by
    have h := Rat.cast_lt (K:=ℝ).mpr checked.2.2.1
    push_cast at h
    norm_num at h ⊢
    exact h
  have lo : (3141592/1000000:ℝ)-10*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap≤∑ i,β i := by linarith only [demand,Real.pi_gt_d6]
  rw [cap_total]
  linarith only [cap,total,mul_le_mul_of_nonneg_left lo (show 0≤(charge:ℝ) by exact_mod_cast lp)]

private theorem lower {n : ℕ} (o : Fin 9→Fin n) (w : Fin 9→Point) (role : duplicates o={0})
    (hw : ∀ i,0<length (w i)) (wind : (∑ i,turn w i)=2*Real.pi) (caps : ∀ i,|turn w i|≤(capAt o i:ℝ)) :
    1485/1000≤response w := by
  have c (i : Fin 9) : capAt o i=localCap i := by
    have eq : o i=o (finRotate 9 i) ↔ i=0 := by
      have h : i∈duplicates o ↔ i=0 := by rw [role,Finset.mem_singleton]
      simpa only [duplicates,Finset.mem_filter,Finset.mem_univ,true_and] using h
    simp only [capAt,localCap,eq]
  have sigma : deficit o=(∑ i,localCap i:ℚ)-2*Real.pi := by simp [deficit,capSum,c,Rat.cast_sum]
  have shorten : |deficit o-2*(bank.radius:ℝ)|≤(eps:ℝ) := by
    rw [sigma]
    change |((∑ i,localCap i:ℚ):ℝ)-2*Real.pi-2*(((∑ i,localCap i)/2-6283185/2000000:ℚ):ℝ)|≤(eps:ℝ)
    push_cast
    norm_num [eps]
    apply abs_le.mpr
    constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
  obtain ⟨_,positive,one,_⟩ := simplex o w wind caps
  have major := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.angular bank checked.1 (deficit o) shorten (coordinate o w) positive one
  have bot : (1485/1000:ℝ)≤∑ p : Fin 36,(amp p:ℝ)*(1-Real.cos ((newCap p:ℝ)-deficit o*share p (coordinate o w))) := by
    change ((14850000:ℤ):ℝ)/10000000≤_ at major
    change _ ≤ ∑ p : Fin 36,(amp p:ℝ)*(1-Real.cos ((newCap p:ℝ)-deficit o*share p (coordinate o w))) at major
    norm_num at major ⊢
    exact major
  refine bot.trans_eq ?_
  apply Finset.sum_congr rfl
  intro p _
  have h := unrestricted_chord o w hw wind caps p
  simp_rw [c] at h
  rw [show (newCap p:ℝ)=∑ i∈mask p,(localCap i:ℝ) by simp [newCap],h]
  simp only [amp,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  ring

/-- There is exactly one double provider, and it starts at the first of
the two actual consecutive DSS faces belonging to the short deep fan. -/
def startsTogether {n : ℕ} (F : FaceSet n) (v o : Fin 9→Fin n) (x : Fin n) : Prop :=
  (duplicates o).card=1 ∧ ∀ j,sector v x j∈F → sector v x (finRotate 9 j)∈F → j∈duplicates o

theorem exclude {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (inside : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.InnerThirds D.labels.1 Q v)
    {x y : Fin n} (xy : x≠y) (pair : Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1={x,y})
    (dd : y∈neighbors D.labels.1 x) (fans : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2)
    (noEar : ((onBlock D.labels.1 Q).filter (fun f => f⊆DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)).card=0)
    (two : (starOnly (onBlock D.labels.1 Q) x y).card=2)
    (shared : startsTogether (onBlock D.labels.1 Q) v o x) : False := by
  obtain ⟨j,s,faces,realPorts,first,second⟩ := original_layout 2 D L hu P inside (original_ports D L W hu P G)
    xy pair dd fans dds noEar two
  let o' := o ∘ perm j
  have zero : perm j 0=j := by change slot j 0=j; exact slot_zero j
  have match' := shared.2 j first second
  have exactRole : duplicates o={j} := by
    obtain ⟨u,eq⟩ := Finset.card_eq_one.mp shared.1
    rw [eq] at match'
    simpa only [Finset.mem_singleton.mp match'] using eq
  have mapped : duplicates o'={0} := by
    ext i
    rw [Finset.mem_singleton]
    change i∈duplicates (o ∘ perm j) ↔ i=0
    rw [rotated_mem,exactRole,Finset.mem_singleton]
    exact ⟨fun h => (perm j).injective (h.trans zero.symm),fun h => (congrArg (perm j) h).trans zero⟩
  have own (i : Fin 9) : o' i∈positiveOwners d := P.2.2.1 _
  obtain ⟨w,wind,hw,cap,upper⟩ := physical_response D L hu s o' faces realPorts
  have lo := lower o' w mapped hw wind cap
  have top := cost d o' (fun i => owner_range L hu _ (own i))
    (rotated_demand L hu hb o j (actual_groups D L W hu P G) P.2.2.1 mapped)
  linarith

def pricedCase {n : ℕ} (F : FaceSet n) (S : Finset (Fin n)) (x y : Fin n) (v o : Fin 9→Fin n) : Prop :=
  (F.filter (fun f => f⊆S)).card=0 ∧
    ((starOnly F x y).card=2 ∧ startsTogether F v o x ∨ (starOnly F y x).card=2 ∧ startsTogether F v o y)

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Duplicate
