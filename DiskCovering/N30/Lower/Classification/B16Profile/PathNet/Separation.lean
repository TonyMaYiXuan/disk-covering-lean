module

public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Flow

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
open Root (upperRadius upperRadiusQ)
open Energy.Graph (force_work_upper)
open Geometry.Basic (dot length length_le_of_sq_le vsub)
open Geometry.UnitDiskVoronoi
open scoped BigOperators

theorem separating_work {J : Type*} [Fintype J] {E : Network} {v : Packet}
    (caps : ∀ e,0≤rodCap v e ∧ (fvec v e false)^2+(fvec v e true)^2≤(rodCap v e)^2)
    (equil : ∀ i : Fin 69,net E v (Fin.natAdd 16 i) false=0 ∧ net E v (Fin.natAdd 16 i) true=0)
    (z : Node→Point) (p : Fin 16→ℝ) (pin : ∀ i : Fin 16,z (node i.val)=circle (2*Real.pi*p i))
    (rod : ∀ e,sqDist (z (E e).1) (z (E e).2)≤upperRadius^2)
    (w : J→ℝ) (bill : Fin 16→J→ℤ) (pos : ∀ j,0≤w j) (one : ∑ j,w j=1)
    (price : ∀ i,(∑ j,w j*(bill i j:ℝ))-(loss E v i:ℝ)≤
      1000000*dot (result E v (node i.val)) (boundaryPoint (baseTurn i+dev p i)))
    (marginZ : ∀ j,0<w j → 218039432*unit*(∑ e,rodCap v e)+1000000000*(∑ i,loss E v i)+1≤
      1000000000*(∑ i,bill i j)) : False := by
  obtain ⟨c,cphase⟩:=phase p
  let q:=fun i=>rotatePoint (-c) (z i)
  have zpin (i : Fin 16) : q (node i.val)=boundaryPoint (baseTurn i+dev p i):=by
    dsimp [q]; rw [pin]
    change rotatePoint (-c) (boundaryPoint (p i))=_
    rw [Geometry.Radial.BoundaryPhase.rotate_to_origin,cphase]
  have rods (e : Fin 152) : length (vsub (q (E e).1) (q (E e).2))≤upperRadius:=by
    apply length_le_of_sq_le (by norm_num [upperRadius,upperRadiusQ])
    change sqDist (rotatePoint (-c) _) (rotatePoint (-c) _)≤_
    rw [Geometry.Radial.BoundaryPhase.sqDist_rotatePoint]; exact rod e
  have work:=force_work_upper (fun e=>(E e).1) (fun e=>(E e).2) (force v) q rods
  simp_rw [resultant E v] at work
  have zero (i : Fin 69) : dot (result E v (Fin.natAdd 16 i)) (q (Fin.natAdd 16 i))=0:=by
    simp [result,dot,(equil i).1,(equil i).2]
  have cast (i : Fin 16) : Fin.castAdd 69 i=node i.val:=by
    apply Fin.ext
    change i.val=i.val%85
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [Fin.sum_univ_add (a:=16) (b:=69)] at work
  simp_rw [zero,cast,zpin] at work
  simp only [Finset.sum_const_zero,add_zero] at work
  have cap (e : Fin 152) : length (force v e)≤(rodCap v e:ℝ):=by
    apply length_le_of_sq_le (by exact_mod_cast (caps e).1)
    change (fvec v e false:ℝ)^2+(fvec v e true:ℝ)^2≤(rodCap v e:ℝ)^2
    exact_mod_cast (caps e).2
  have upper:=work.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun e _=>cap e))
    (by norm_num [upperRadius,upperRadiusQ]))
  have pinSum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>price i)
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_comm] at pinSum
  simp_rw [←Finset.mul_sum] at pinSum
  let K:=(∑ e,(rodCap v e:ℝ))
  let L:=(∑ i,(loss E v i:ℝ))
  have margin (j : J) (hj : 0<w j) :
      218039432*1000000*K+1000000000*L+1≤1000000000*(∑ i,(bill i j:ℝ)):=by
    dsimp [K,L]
    exact_mod_cast (marginZ j hj)
  have term (j : J) : w j*(218039432*1000000*K+1000000000*L+1)≤w j*(1000000000*(∑ i,(bill i j:ℝ))):=by
    rcases (pos j).eq_or_lt with zero|positive
    · rw [←zero];simp
    · exact mul_le_mul_of_nonneg_left (margin j positive) positive.le
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>term j)
  change (∑ j, w j*(218039432*1000000*K+1000000000*L+1))≤
      ∑ j,w j*(1000000000*(∑ i,(bill i j:ℝ))) at total
  rw [←Finset.sum_mul,one,one_mul] at total
  simp_rw [show ∀ y a : ℝ,y*(1000000000*a)=1000000000*(y*a) by intros; ring] at total
  rw [←Finset.mul_sum] at total
  change (∑ j,w j*(∑ i,(bill i j:ℝ)))-L≤1000000*_ at pinSum
  change _≤upperRadius*K at upper
  have ur : upperRadius=218039432/1000000000:=by norm_num [upperRadius,upperRadiusQ]
  rw [ur] at upper
  linarith only [total,pinSum,upper]

theorem excluded {E : Network} {v : Packet} (accepted : Accept E v)
    (z : Node→Point) (p : Fin 16→ℝ)
    (pin : ∀ i : Fin 16,z (node i.val)=circle (2*Real.pi*p i))
    (bounds : ∀ i,gap p i≤7/100)
    (rod : ∀ e,sqDist (z (E e).1) (z (E e).2)≤upperRadius^2) : False := by
  exact separating_work accepted.1 accepted.2.1 z p pin rod (coeff p) (credit v)
    (coeff_nonneg p bounds) (coeff_total p) (pin_charge E v accepted p bounds)
    (fun j _=>accepted.2.2.2 j)

theorem system_excluded {s : Fin 3} {t : Word} {v : Packet} (accepted : Accept (edge s t) v)
    (S : System s t) : False :=
  excluded accepted S.z S.pins S.pin (fun i=>(S.bounds i).2)
    (fun e=>S.rod _ (List.mem_ofFn.mpr ⟨e,rfl⟩))

end DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
