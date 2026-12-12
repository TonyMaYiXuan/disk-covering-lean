module

public import DiskCovering.N30.Lower.B16.OneDeep.Checks

@[expose] public section

namespace DiskCovering.N30.Lower.B16.OneDeep
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.TenDisk
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators Classical
noncomputable section

theorem weighted_mass {n : ℕ} (u : ℝ) (C : Fin n→Point) (g : Fin n→ℕ) (ps : List Probe)
    (received : ∀ p∈ps,2≤∑ i,if sqDist (p.point u) (C i)≤10000^2 then g i else 0) :
    2*mass ps≤∑ i,g i*score u (C i) ps := by
  induction ps with
  | nil => simp [score,mass]
  | cons p ps ih =>
    have tail:=ih (fun j hj=>received j (List.mem_cons_of_mem _ hj))
    have now:=Nat.mul_le_mul_right p.weight (received p List.mem_cons_self)
    rw [Finset.sum_mul] at now
    have per (i : Fin n) : (if sqDist (p.point u) (C i)≤10000^2 then g i else 0)*p.weight=
        g i * (if sqDist (p.point u) (C i)≤10000^2 then p.weight else 0) := by
      split <;> simp_all
    simp only [per] at now
    simpa only [mass,List.map_cons,List.sum_cons,score,Nat.mul_add,Finset.sum_add_distrib]
      using Nat.add_le_add now tail

private theorem grouped {n : ℕ} (g : Fin n→Fin 3) (f : Fin 3→ℕ) :
    (∑ i,f (g i))=(Finset.univ.filter (g ·=0)).card*f 0+
      (Finset.univ.filter (g ·=1)).card*f 1+(Finset.univ.filter (g ·=2)).card*f 2 := by
  have eq:=Finset.sum_fiberwise_of_maps_to' (s:=Finset.univ) (t:=Finset.univ) (g:=g)
    (fun _ _=>Finset.mem_univ _) f
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Fin.sum_univ_three,add_assoc] using eq.symm

def kind {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {Q : Finset (Fin D.m)}
    (P : Data D.center Q) (i : Fin D.B) : Fin 3 := ⟨share D P i,(min_le_left _ _).trans_lt (by decide : 2<3)⟩

theorem overdraw {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hb : D.B=16) {Q : Finset (Fin D.m)} (P : Data D.center Q) (size : P.size≤13)
    (F : Profile) (C : Fin D.B→Point) (u : ℝ)
    (received : 2*mass F.inner.rows ≤ ∑ i,share D P i*score u (C i) F.inner.rows)
    (charged : ∀i : Fin D.B,((share D P i*score u (C i) F.inner.rows:ℕ):ℝ)+
        F.rate*D.halfArc i≤(fees F.free F.one F.two (kind D P i):ℕ)) : False := by
  let g:=kind D P
  let k (j : Fin 3):=(Finset.univ.filter (g ·=j)).card
  have cardinal : k 0+k 1+k 2=16 := by
    simpa [k,hb] using (grouped g (fun _=>1)).symm
  have freq : (∑ i,share D P i)=k 1+2*k 2 := by
    simpa [g,kind,k,Nat.mul_comm] using grouped g Fin.val
  have bound:=shares_le D P
  rw [freq] at bound
  have ab : k 1+2*k 2≤13:=bound.trans size
  have htot:=F.total ⟨k 1,by omega⟩ ⟨k 2,by omega⟩ ab
  have rem : 16-k 1-k 2=k 0 := by omega
  change ((16-k 1-k 2)*F.free+k 1*F.one+k 2*F.two)*10000000<
    2*mass F.inner.rows*10000000+F.rate*31415926 at htot
  rw [rem] at htot
  have group : (∑ i,fees F.free F.one F.two (kind D P i))=k 0*F.free+k 1*F.one+k 2*F.two := by
    simpa [g,k,fees] using grouped g (fees F.free F.one F.two)
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>charged i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,D.halfArc_sum,←Nat.cast_sum,←Nat.cast_sum,group] at paid
  have massr : ((2*mass F.inner.rows:ℕ):ℝ)≤((∑ i,share D P i*score u (C i) F.inner.rows:ℕ):ℝ) := by
    exact_mod_cast received
  have strict : (k 0*F.free+k 1*F.one+k 2*F.two:ℕ)* (10000000:ℝ) <
      (2*mass F.inner.rows:ℕ)* (10000000:ℝ)+(F.rate:ℝ)*31415926 := by exact_mod_cast htot
  have pi:=mul_le_mul_of_nonneg_left (show (3.1415926:ℝ)≤Real.pi by linarith only [Real.pi_gt_d20])
    (Nat.cast_nonneg F.rate)
  linarith only [paid,massr,strict,pi]

end
end DiskCovering.N30.Lower.B16.OneDeep
