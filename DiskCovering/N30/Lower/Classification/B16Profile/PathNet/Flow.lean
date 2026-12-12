module

public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Trigonometry
public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.Energy.Graph.Force
public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N30.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
open Energy.Graph (divergence scalarDivergence)
open Geometry.Basic (dot)
open Geometry.UnitDiskVoronoi
open scoped BigOperators

abbrev Packet := Array ℤ

def fvec (v : Packet) (e : Fin 152) (b : Bool) : ℤ := v.getD (2*e.val+if b then 1 else 0) 0
def amount (v : Packet) (i : Fin 16) (b : Bool) : ℤ := v.getD (304+2*i.val+if b then 0 else 1) 0
def rodCap (v : Packet) (e : Fin 152) : ℤ := (Nat.sqrt ((fvec v e false)^2+(fvec v e true)^2).natAbs:ℤ)+1
def net (E : Network) (v : Packet) (i : Node) (b : Bool) : ℤ :=
  (∑ e,if (E e).1=i then fvec v e b else 0)-(∑ e,if (E e).2=i then fvec v e b else 0)

def approx (i : Fin 16) (side y : Bool) : ℤ :=
  if y then unitY (slotAxis i side) else unitX (slotAxis i side)
def err (E : Network) (v : Packet) (i : Fin 16) (y : Bool) : ℤ :=
  |unit*net E v (node i.val) y-amount v i true*approx i true y-amount v i false*approx i false y|
def loss (E : Network) (v : Packet) (i : Fin 16) : ℤ :=
  err E v i false+err E v i true+2*(amount v i true+amount v i false)
def credit (v : Packet) (i j : Fin 16) : ℤ :=
  amount v i true*cosine (slotDiff i j) true+amount v i false*cosine (slotDiff i j) false

/-- First-order integer conditions on the original network. An interior
balance is exact. The rounding of the two pin directions is paid once in loss. -/
def Accept (E : Network) (v : Packet) : Prop :=
  (∀ e,0≤rodCap v e ∧ (fvec v e false)^2+(fvec v e true)^2≤(rodCap v e)^2) ∧
  (∀ i : Fin 69,net E v (Fin.natAdd 16 i) false=0 ∧ net E v (Fin.natAdd 16 i) true=0) ∧
  (∀ i : Fin 16,0≤amount v i true ∧ 0≤amount v i false) ∧
  ∀ j : Fin 16,218039432*unit*(∑ e,rodCap v e)+1000000000*(∑ i,loss E v i)+1≤
    1000000000*(∑ i,credit v i j)
instance (E : Network) (v : Packet) : Decidable (Accept E v) := by unfold Accept; infer_instance

noncomputable def force (v : Packet) (e : Fin 152) : Point := (fvec v e false,fvec v e true)
noncomputable def result (E : Network) (v : Packet) (i : Node) : Point := (net E v i false,net E v i true)
theorem resultant (E : Network) (v : Packet) (i : Node) :
    divergence (fun e=>(E e).1) (fun e=>(E e).2) (force v) i=result E v i := by
  ext <;> simp [divergence,scalarDivergence,net,force,result,Int.cast_ite]

private theorem coordinate {a b X Y Xo Yo d q : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hx : |1000000*X-Xo|≤1) (hy : |1000000*Y-Yo|≤1) (hq : |q|≤1) :
    a*(1000000*X*q)+b*(1000000*Y*q)-1000000*d*q ≤ |1000000*d-a*Xo-b*Yo|+a+b := by
  have ax : |a*(Xo-1000000*X)|≤a:=by rw [abs_mul,abs_of_nonneg ha,abs_sub_comm]; simpa using mul_le_mul_of_nonneg_left hx ha
  have by' : |b*(Yo-1000000*Y)|≤b:=by rw [abs_mul,abs_of_nonneg hb,abs_sub_comm]; simpa using mul_le_mul_of_nonneg_left hy hb
  let r:=1000000*d-a*Xo-b*Yo
  let l:=a*(Xo-1000000*X)
  let u:=b*(Yo-1000000*Y)
  have h : |1000000*d-a*(1000000*X)-b*(1000000*Y)|≤|r|+a+b:=by
    rw [show 1000000*d-a*(1000000*X)-b*(1000000*Y)=r+l+u by dsimp [r,l,u]; ring]
    linarith only [abs_add_le (r+l) u,abs_add_le r l,ax,by']
  calc
    _ = -((1000000*d-a*(1000000*X)-b*(1000000*Y))*q) := by ring
    _ ≤ |(1000000*d-a*(1000000*X)-b*(1000000*Y))*q| := neg_le_abs _
    _ = _ := abs_mul _ _
    _ ≤ |1000000*d-a*(1000000*X)-b*(1000000*Y)|:=by
      simpa using mul_le_mul_of_nonneg_left hq (abs_nonneg (1000000*d-a*(1000000*X)-b*(1000000*Y)))
    _ ≤ _ := h

def income {J : Type*} (v : Packet) (bill : Fin 16→J→Bool→ℤ) (i : Fin 16) (j : J) :=
  amount v i true*bill i j true+amount v i false*bill i j false

theorem pin_charge_at {J : Type*} [Fintype J] (E : Network) (v : Packet)
    (fund : ∀ i,0≤amount v i true ∧ 0≤amount v i false)
    (weight : J→ℝ) (bill : Fin 16→J→Bool→ℤ) (i : Fin 16) (q : Point)
    (qx : |q.1|≤1) (qy : |q.2|≤1)
    (axes : ∀ b : Bool,(∑ j,weight j*(bill i j b:ℝ))≤1000000*dot q (axis i b)) :
    (∑ j,weight j*(income v bill i j:ℝ))-(loss E v i:ℝ)≤1000000*dot (result E v (node i.val)) q := by
  have ha : 0≤(amount v i true:ℝ):=by exact_mod_cast (fund i).1
  have hb : 0≤(amount v i false:ℝ):=by exact_mod_cast (fund i).2
  have cx:=coordinate (d:=(net E v (node i.val) false:ℝ)) ha hb (axes_error i true).1
    (axes_error i false).1 qx
  have cy:=coordinate (d:=(net E v (node i.val) true:ℝ)) ha hb (axes_error i true).2
    (axes_error i false).2 qy
  have priceA:=mul_le_mul_of_nonneg_left (axes true) ha
  have priceB:=mul_le_mul_of_nonneg_left (axes false) hb
  have sum : (∑ j,weight j*(income v bill i j:ℝ))=
      (amount v i true:ℝ)*(∑ j,weight j*(bill i j true:ℝ))+
      (amount v i false:ℝ)*(∑ j,weight j*(bill i j false:ℝ)) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [income]; push_cast; ring
  rw [sum]
  change _-(loss E v i:ℝ)≤1000000*dot (result E v (node i.val)) q
  dsimp only [loss,err,unit,approx,ite_true,ite_false,result,dot] at priceA priceB ⊢
  push_cast
  norm_num
  linarith only [cx,cy,priceA,priceB]

theorem pin_charge (E : Network) (v : Packet) (h : Accept E v) (p : Fin 16→ℝ)
    (bound : ∀ i,gap p i≤7/100) (i : Fin 16) :
    (∑ j,coeff p j*(credit v i j:ℝ))-(loss E v i:ℝ) ≤
      1000000*dot (result E v (node i.val)) (boundaryPoint (baseTurn i+dev p i)) := by
  let q:=boundaryPoint (baseTurn i+dev p i)
  have axes (b : Bool) : (∑ j,coeff p j*(cosine (slotDiff i j) b:ℝ))≤1000000*dot q (axis i b):=by
    calc
      _ ≤ ∑ j,coeff p j*(1000000*Real.cos (2*Real.pi*((drift i j:ℝ)-(offset b:ℝ)))) :=
        Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (column_lower i j b) (coeff_nonneg p bound j)
      _ = 1000000*∑ j,coeff p j*Real.cos (2*Real.pi*((drift i j:ℝ)-(offset b:ℝ))) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (angular p bound i b) (by norm_num)
  exact pin_charge_at E v h.2.2.1 (coeff p) (fun i j=>cosine (slotDiff i j)) i q
    (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) axes

theorem rodCap_spec (v : Packet) (e : Fin 152) :
    0 ≤ rodCap v e ∧ (fvec v e false)^2 + (fvec v e true)^2 ≤ (rodCap v e)^2 := by
  unfold rodCap
  constructor
  · positivity
  · set s := (fvec v e false)^2 + (fvec v e true)^2
    have hs0 : 0 ≤ s := by positivity
    have hsq : s.natAbs < (Nat.sqrt s.natAbs + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt s.natAbs
    have hsq' : (s.natAbs : ℤ) ≤ ((Nat.sqrt s.natAbs : ℤ) + 1) ^ 2 := by exact_mod_cast hsq.le
    have habs : (s.natAbs : ℤ) = s := Int.natAbs_of_nonneg hs0
    linarith

theorem fin_sum_ge_step {N : ℕ} (f : Fin N → ℤ) (e : ℕ) (he : e < N) :
    (∑ k : Fin N, if e ≤ k.val then f k else 0) =
    f ⟨e, he⟩ + ∑ k : Fin N, if e + 1 ≤ k.val then f k else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨e, he⟩)]
  simp only [le_refl, ↓reduceIte]
  congr 1
  rw [← Finset.add_sum_erase (f := fun k : Fin N => if e + 1 ≤ k.val then f k else 0) _
    (Finset.mem_univ ⟨e, he⟩)]
  simp only [show ¬(e + 1 ≤ e) by omega, ↓reduceIte, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  have hne : k.val ≠ e := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
  have hiff : e ≤ k.val ↔ e + 1 ≤ k.val := by omega
  simp [hiff]

private theorem absInt_eq (x : ℤ) : DiskCovering.N30.Lower.NativeKernel.NativeNet.absInt x = |x| := by
  unfold DiskCovering.N30.Lower.NativeKernel.NativeNet.absInt
  by_cases h : x < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

private theorem native_unitX (k : Fin 16) : DiskCovering.N30.Lower.NativeKernel.NativeNet.unitX.getD k.val 0 = unitX k := by
  revert k; decide +kernel
private theorem native_unitY (k : Fin 16) : DiskCovering.N30.Lower.NativeKernel.NativeNet.unitY.getD k.val 0 = unitY k := by
  revert k; decide +kernel
private theorem native_highCos (k : Fin 16) : DiskCovering.N30.Lower.NativeKernel.NativeNet.highCos.getD k.val 0 = highCos k := by
  revert k; decide +kernel
private theorem native_lowCos (k : Fin 16) : DiskCovering.N30.Lower.NativeKernel.NativeNet.lowCos.getD k.val 0 = lowCos k := by
  revert k; decide +kernel

private theorem getD_setIfInBounds {a : Array ℤ} {idx j : ℕ} {val : ℤ}
    (hidx : idx < a.size) (hj : j < a.size) :
    (a.setIfInBounds idx val).getD j 0 = if j = idx then val else a.getD j 0 := by
  simp only [Array.setIfInBounds, hidx, ↓reduceDIte, Array.getD, Array.size_set, hj]
  by_cases h : j = idx
  · subst h; simp [Array.getElem_set_self]
  · simp only [h, ↓reduceIte]
    exact Array.getElem_set_ne _ _ (Ne.symm h)

private theorem accumEdges_spec (E : Network) (v : Packet) (e : ℕ) (sumCap : ℤ)
    (nx ny : Array ℤ) (hnx : nx.size = 85) (hny : ny.size = 85) :
    let res := DiskCovering.N30.Lower.NativeKernel.NativeNet.accumEdges E v e sumCap nx ny
    res.1 = sumCap + ∑ k : Fin 152, (if e ≤ k.val then rodCap v k else 0) ∧
    res.2.1.size = 85 ∧ res.2.2.size = 85 ∧
    (∀ i : Node, res.2.1.getD i.val 0 = nx.getD i.val 0 +
      (∑ k : Fin 152, if e ≤ k.val then (if (E k).1 = i then fvec v k false else 0) else 0) -
      (∑ k : Fin 152, if e ≤ k.val then (if (E k).2 = i then fvec v k false else 0) else 0)) ∧
    (∀ i : Node, res.2.2.getD i.val 0 = ny.getD i.val 0 +
      (∑ k : Fin 152, if e ≤ k.val then (if (E k).1 = i then fvec v k true else 0) else 0) -
      (∑ k : Fin 152, if e ≤ k.val then (if (E k).2 = i then fvec v k true else 0) else 0)) := by
  unfold DiskCovering.N30.Lower.NativeKernel.NativeNet.accumEdges
  by_cases h : e < 152
  · simp only [h, ↓reduceDIte]
    set fx := v.getD (2 * e) 0
    set fy := v.getD (2 * e + 1) 0
    set rc : ℤ := Int.ofNat (Nat.sqrt (fx * fx + fy * fy).natAbs) + 1
    set ep := E ⟨e, h⟩
    set nx1 := nx.setIfInBounds ep.1.val (nx.getD ep.1.val 0 + fx)
    set nx2 := nx1.setIfInBounds ep.2.val (nx1.getD ep.2.val 0 - fx)
    set ny1 := ny.setIfInBounds ep.1.val (ny.getD ep.1.val 0 + fy)
    set ny2 := ny1.setIfInBounds ep.2.val (ny1.getD ep.2.val 0 - fy)
    have hnx1 : nx1.size = 85 := by simp [nx1, hnx]
    have hnx2 : nx2.size = 85 := by simp [nx2, hnx1]
    have hny1 : ny1.size = 85 := by simp [ny1, hny]
    have hny2 : ny2.size = 85 := by simp [ny2, hny1]
    have hfx : fx = fvec v ⟨e, h⟩ false := by simp [fx, fvec]
    have hfy : fy = fvec v ⟨e, h⟩ true := by simp [fy, fvec]
    have hrc : rc = rodCap v ⟨e, h⟩ := by
      simp [rc, rodCap, hfx, hfy, sq]
    obtain ⟨hcap, hsx, hsy, hgx, hgy⟩ := accumEdges_spec E v (e + 1) (sumCap + rc) nx2 ny2 hnx2 hny2
    refine ⟨?_, hsx, hsy, ?_, ?_⟩
    · rw [hcap, fin_sum_ge_step (fun k => rodCap v k) e h, hrc]; ring
    · intro i
      rw [hgx i, fin_sum_ge_step (fun k => if (E k).1 = i then fvec v k false else 0) e h,
        fin_sum_ge_step (fun k => if (E k).2 = i then fvec v k false else 0) e h]
      have h1 : nx1.getD i.val 0 = nx.getD i.val 0 + if ep.1 = i then fx else 0 := by
        rw [getD_setIfInBounds (by omega) (by omega)]
        by_cases heq : ep.1 = i
        · subst heq; simp
        · have hne : i.val ≠ ep.1.val := fun h' => heq (Fin.ext h'.symm)
          simp [heq, hne]
      have h2 : nx2.getD i.val 0 = nx1.getD i.val 0 - if ep.2 = i then fx else 0 := by
        rw [getD_setIfInBounds (by omega) (by omega)]
        by_cases heq : ep.2 = i
        · subst heq; simp
        · have hne : i.val ≠ ep.2.val := fun h' => heq (Fin.ext h'.symm)
          simp [heq, hne]
      rw [h2, h1, hfx]; dsimp only [ep]; ring
    · intro i
      rw [hgy i, fin_sum_ge_step (fun k => if (E k).1 = i then fvec v k true else 0) e h,
        fin_sum_ge_step (fun k => if (E k).2 = i then fvec v k true else 0) e h]
      have h1 : ny1.getD i.val 0 = ny.getD i.val 0 + if ep.1 = i then fy else 0 := by
        rw [getD_setIfInBounds (by omega) (by omega)]
        by_cases heq : ep.1 = i
        · subst heq; simp
        · have hne : i.val ≠ ep.1.val := fun h' => heq (Fin.ext h'.symm)
          simp [heq, hne]
      have h2 : ny2.getD i.val 0 = ny1.getD i.val 0 - if ep.2 = i then fy else 0 := by
        rw [getD_setIfInBounds (by omega) (by omega)]
        by_cases heq : ep.2 = i
        · subst heq; simp
        · have hne : i.val ≠ ep.2.val := fun h' => heq (Fin.ext h'.symm)
          simp [heq, hne]
      rw [h2, h1, hfy]; dsimp only [ep]; ring
  · simp only [h, ↓reduceDIte, hnx, hny]
    have hge : ∀ k : Fin 152, ¬(e ≤ k.val) := fun k => by omega
    simp [hge]
termination_by 152 - e

private theorem checkInteriorZero_sound (nx ny : Array ℤ) (i : ℕ)
    (h : DiskCovering.N30.Lower.NativeKernel.NativeNet.checkInteriorZero nx ny i = true) :
    ∀ k : Fin 85, i ≤ k.val → nx.getD k.val 0 = 0 ∧ ny.getD k.val 0 = 0 := by
  unfold DiskCovering.N30.Lower.NativeKernel.NativeNet.checkInteriorZero at h
  by_cases hi : i < 85
  · simp only [hi, ↓reduceIte] at h
    split_ifs at h with h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    have ih := checkInteriorZero_sound nx ny (i + 1) h
    intro k hk
    by_cases hki : k.val = i
    · rw [hki]; exact h0
    · exact ih k (by omega)
  · intro k hk; omega
termination_by 85 - i

private theorem accumPins_spec (E : Network) (v nx ny : Array ℤ) (i : ℕ) (sumLoss res : ℤ)
    (hnx : ∀ p : Fin 16, nx.getD p.val 0 = net E v (node p.val) false)
    (hny : ∀ p : Fin 16, ny.getD p.val 0 = net E v (node p.val) true)
    (h : DiskCovering.N30.Lower.NativeKernel.NativeNet.accumPins v nx ny i sumLoss = some res) :
    (∀ p : Fin 16, i ≤ p.val → 0 ≤ amount v p true ∧ 0 ≤ amount v p false) ∧
    res = sumLoss + ∑ p : Fin 16, if i ≤ p.val then loss E v p else 0 := by
  unfold DiskCovering.N30.Lower.NativeKernel.NativeNet.accumPins at h
  by_cases hi : i < 16
  · simp only [hi, ↓reduceIte] at h
    split_ifs at h with hnonneg
    let pf : Fin 16 := ⟨i, hi⟩
    have hat : v.getD (304 + 2 * i) 0 = amount v pf true := by simp [amount, pf]
    have haf : v.getD (304 + 2 * i + 1) 0 = amount v pf false := by simp [amount, pf]
    have hloss :
        DiskCovering.N30.Lower.NativeKernel.NativeNet.absInt (1000000 * nx.getD i 0 - v.getD (304 + 2 * i) 0 * DiskCovering.N30.Lower.NativeKernel.NativeNet.unitX.getD ((i + 3) % 16) 0 -
          v.getD (304 + 2 * i + 1) 0 * DiskCovering.N30.Lower.NativeKernel.NativeNet.unitX.getD ((i + 13) % 16) 0) +
        DiskCovering.N30.Lower.NativeKernel.NativeNet.absInt (1000000 * ny.getD i 0 - v.getD (304 + 2 * i) 0 * DiskCovering.N30.Lower.NativeKernel.NativeNet.unitY.getD ((i + 3) % 16) 0 -
          v.getD (304 + 2 * i + 1) 0 * DiskCovering.N30.Lower.NativeKernel.NativeNet.unitY.getD ((i + 13) % 16) 0) +
        2 * (v.getD (304 + 2 * i) 0 + v.getD (304 + 2 * i + 1) 0) = loss E v pf := by
      rw [absInt_eq, absInt_eq, hat, haf,
        show nx.getD i 0 = net E v (node pf.val) false from hnx pf,
        show ny.getD i 0 = net E v (node pf.val) true from hny pf,
        show DiskCovering.N30.Lower.NativeKernel.NativeNet.unitX.getD ((i + 3) % 16) 0 = unitX (slotAxis pf true) from native_unitX (slotAxis pf true),
        show DiskCovering.N30.Lower.NativeKernel.NativeNet.unitX.getD ((i + 13) % 16) 0 = unitX (slotAxis pf false) from native_unitX (slotAxis pf false),
        show DiskCovering.N30.Lower.NativeKernel.NativeNet.unitY.getD ((i + 3) % 16) 0 = unitY (slotAxis pf true) from native_unitY (slotAxis pf true),
        show DiskCovering.N30.Lower.NativeKernel.NativeNet.unitY.getD ((i + 13) % 16) 0 = unitY (slotAxis pf false) from native_unitY (slotAxis pf false)]
      rfl
    rw [hloss] at h
    obtain ⟨hfund, hsum⟩ := accumPins_spec E v nx ny (i + 1) (sumLoss + loss E v pf) res hnx hny h
    refine ⟨fun p hp => ?_, ?_⟩
    · by_cases hpi : p.val = i
      · have hp' : p = pf := Fin.ext hpi
        rw [hp', ← hat, ← haf]; exact hnonneg
      · exact hfund p (by omega)
    · rw [hsum, fin_sum_ge_step (fun p => loss E v p) i hi]; dsimp only [pf]; ring
  · simp only [hi, ↓reduceIte, Option.some.injEq] at h
    refine ⟨fun p hp => by omega, ?_⟩
    have hge : ∀ p : Fin 16, ¬(i ≤ p.val) := fun p => by omega
    simp [h, hge]
termination_by 16 - i

theorem checkCore_sound {E : Network} {v : Packet} {lhs : ℤ}
    (h : DiskCovering.N30.Lower.NativeKernel.NativeNet.checkCore E v = some lhs) :
    (∀ e, 0 ≤ rodCap v e ∧ (fvec v e false)^2 + (fvec v e true)^2 ≤ (rodCap v e)^2) ∧
    (∀ i : Fin 69, net E v (Fin.natAdd 16 i) false = 0 ∧ net E v (Fin.natAdd 16 i) true = 0) ∧
    (∀ i : Fin 16, 0 ≤ amount v i true ∧ 0 ≤ amount v i false) ∧
    lhs = 218039432 * unit * (∑ e, rodCap v e) + 1000000000 * (∑ i, loss E v i) + 1 := by
  unfold DiskCovering.N30.Lower.NativeKernel.NativeNet.checkCore at h
  obtain ⟨hcap, _, _, hgx, hgy⟩ := accumEdges_spec E v 0 0 (Array.replicate 85 0) (Array.replicate 85 0)
    (by simp) (by simp)
  set res := DiskCovering.N30.Lower.NativeKernel.NativeNet.accumEdges E v 0 0 (Array.replicate 85 0) (Array.replicate 85 0)
  have hnetx : ∀ i : Node, res.2.1.getD i.val 0 = net E v i false := by
    intro i
    have h0 : (Array.replicate 85 (0 : ℤ)).getD i.val 0 = 0 := by simp [Array.getD, i.isLt]
    simpa [h0, net] using hgx i
  have hnety : ∀ i : Node, res.2.2.getD i.val 0 = net E v i true := by
    intro i
    have h0 : (Array.replicate 85 (0 : ℤ)).getD i.val 0 = 0 := by simp [Array.getD, i.isLt]
    simpa [h0, net] using hgy i
  have hcap0 : res.1 = ∑ e, rodCap v e := by simpa using hcap
  dsimp only at h
  split_ifs at h with hint
  cases hpins : DiskCovering.N30.Lower.NativeKernel.NativeNet.accumPins v res.2.1 res.2.2 0 0 with
  | none => rw [hpins] at h; cases h
  | some sumLoss =>
    rw [hpins, Option.some.injEq] at h
    have hz := checkInteriorZero_sound res.2.1 res.2.2 16 hint
    obtain ⟨hfund, hloss⟩ := accumPins_spec E v res.2.1 res.2.2 0 0 sumLoss
      (fun p => by simpa [node, Nat.mod_eq_of_lt (show p.val < 85 by omega)] using hnetx (node p.val))
      (fun p => by simpa [node, Nat.mod_eq_of_lt (show p.val < 85 by omega)] using hnety (node p.val))
      hpins
    refine ⟨rodCap_spec v, ?_, fun i => hfund i (Nat.zero_le _), ?_⟩
    · intro i
      have hi := hz (Fin.natAdd 16 i) (by simp)
      rw [hnetx, hnety] at hi
      exact hi
    · rw [← h, hcap0, hloss]; simp [unit]

private theorem creditSum_eq (v : Packet) (j : Fin 16) (i : ℕ) (acc : ℤ) :
    DiskCovering.N30.Lower.NativeKernel.NativeNet.creditSum v j.val i acc = acc + ∑ p : Fin 16, if i ≤ p.val then credit v p j else 0 := by
  unfold DiskCovering.N30.Lower.NativeKernel.NativeNet.creditSum
  by_cases hi : i < 16
  · simp only [hi, ↓reduceIte]
    rw [creditSum_eq v j (i + 1), fin_sum_ge_step (fun p => credit v p j) i hi]
    let pf : Fin 16 := ⟨i, hi⟩
    have hc :
        v.getD (304 + 2 * i) 0 * DiskCovering.N30.Lower.NativeKernel.NativeNet.highCos.getD ((i + 31 - j.val) % 16) 0 +
        v.getD (304 + 2 * i + 1) 0 * DiskCovering.N30.Lower.NativeKernel.NativeNet.lowCos.getD ((i + 31 - j.val) % 16) 0 =
        credit v pf j := by
      rw [show DiskCovering.N30.Lower.NativeKernel.NativeNet.highCos.getD ((i + 31 - j.val) % 16) 0 = highCos (slotDiff pf j) from
            native_highCos (slotDiff pf j),
          show DiskCovering.N30.Lower.NativeKernel.NativeNet.lowCos.getD ((i + 31 - j.val) % 16) 0 = lowCos (slotDiff pf j) from
            native_lowCos (slotDiff pf j)]
      rfl
    rw [hc]; dsimp only [pf]; ring
  · simp only [hi, ↓reduceIte]
    have hge : ∀ p : Fin 16, ¬(i ≤ p.val) := fun p => by omega
    simp [hge]
termination_by 16 - i

private theorem checkAcceptLoops_sound (v : Packet) (lhs : ℤ) (j : ℕ)
    (h : DiskCovering.N30.Lower.NativeKernel.NativeNet.checkAcceptLoops v lhs j = true) :
    ∀ k : Fin 16, j ≤ k.val → lhs ≤ 1000000000 * ∑ i, credit v i k := by
  unfold DiskCovering.N30.Lower.NativeKernel.NativeNet.checkAcceptLoops at h
  by_cases hj : j < 16
  · simp only [hj, ↓reduceIte] at h
    split_ifs at h with hle
    have ih := checkAcceptLoops_sound v lhs (j + 1) h
    intro k hk
    by_cases hkj : k.val = j
    · have hk' : k = ⟨j, hj⟩ := Fin.ext hkj
      rw [hk']
      simpa [creditSum_eq v ⟨j, hj⟩ 0 0] using hle
    · exact ih k (by omega)
  · intro k hk; omega
termination_by 16 - j

theorem checkAccept_sound {E : Network} {v : Packet}
    (h : DiskCovering.N30.Lower.NativeKernel.NativeNet.checkAccept E v = true) : Accept E v := by
  unfold DiskCovering.N30.Lower.NativeKernel.NativeNet.checkAccept at h
  cases hc : DiskCovering.N30.Lower.NativeKernel.NativeNet.checkCore E v with
  | none => rw [hc] at h; cases h
  | some lhs =>
    rw [hc] at h
    obtain ⟨hrod, hint, hfund, hlhs⟩ := checkCore_sound hc
    have hloops := checkAcceptLoops_sound v lhs 0 h
    refine ⟨hrod, hint, hfund, fun j => ?_⟩
    rw [← hlhs]
    exact hloops j (Nat.zero_le _)

end DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
