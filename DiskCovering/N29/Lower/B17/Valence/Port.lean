module

public import DiskCovering.N29.Lower.B17.Valence.Edge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate
open DiskCovering.N29.Lower.B17.B17Unit22 (tri)
open Geometry.Basic (length length_nonneg)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Fan.B17Unit22.FanSample Fan.B17Unit22.FanProduct Fan.B17Unit22.FanLedger Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter Fan.B17Unit22.FanArcs Fan.B17Unit22.FanOrdinary Fan.B17Unit22.FanFine Exact.Interval Exact.Interval.ScalarTrigInterval Fan.B17Unit22.FanPort

def Pack.half (t : Pack) (i : Fin 256) (a : Fin 32) : Int :=
  let w := record i a
  if blank (fullShell i) (Fan.B17Unit22.FanPort.owners a) then 0 else if w%2=1 then (Fan.B17Unit22.FanPort.half i a:Int)+⌈-t.delta*piBounds.hi*unit*phaseB w⌉
  else (Fan.B17Unit22.FanPort.half i a:Int)+⌈|t.delta| *piBounds.hi*unit⌉

def Pack.portOK (t : Pack) := (List.finRange 256).all fun i=>(List.finRange 32).all fun a=>
  let w:=record i a
  if blank (fullShell i) (Fan.B17Unit22.FanPort.owners a) || (w%2!=1) then true else
    guardAt t.k (fullShell i) (Fan.B17Unit22.FanPort.owners a) (phaseA w) (phaseB w) ((t.half i a:ℚ)/unit)

theorem endpoint (t : Pack) (hk : 0≤t.k) (book : t.portOK=true) (i : Fin 256) (a : Fin 32) {s u g : ℝ}
    (sc : s≤441631/100000) (sp : 0≤s) (up : 0≤u) (hs : Contains (fullShell i) s)
    (hu : Contains (Fan.B17Unit22.FanPort.owners a) u) (phys : DomainFor (t.k:ℝ) s u g) : (unit:ℝ)*|g|≤(t.half i a:ℝ) := by
  obtain ⟨x,b,v,ar,br,vr,xx,yy,rod,eq⟩ := phys.values
  let g0 := s*u*Real.sin x/2-(eta:ℝ)*b-((price:ℝ)-(eta:ℝ))*x
  have old : EndpointDomain s u g0 := ⟨x,b,v,ar,br,vr,xx,yy,rod,rfl⟩
  by_cases blank0 : blank (fullShell i) (Fan.B17Unit22.FanPort.owners a)=true
  · exact (blank_impossible blank0 sc sp up hs hu old).elim
  by_cases special : record i a%2=1
  · have row := List.all_eq_true.mp (List.all_eq_true.mp book i (List.mem_finRange i)) a (List.mem_finRange a)
    have use := sharp_guard_for t.k hk (by simpa [blank0,special] using row) hs hu phys
    have bound : |g|≤(t.half i a:ℝ)/(unit:ℝ) := by simpa using use
    simpa [mul_comm] using (le_div_iff₀ (by norm_num [unit] : (0:ℝ)<unit)).mp bound
  have base := endpoint_price i a sc sp up hs hu old
  have eq' : |g|=|g0+(t.delta:ℝ)*b| := by rw [eq];congr 1;dsimp only [g0,Pack.k];push_cast;ring
  have tri := abs_add_le g0 ((t.delta:ℝ)*b)
  rw [abs_mul,abs_of_nonneg br.1] at tri
  have MAX := mul_le_mul_of_nonneg_left (br.2.trans pi_contains.2) (abs_nonneg (t.delta:ℝ))
  have ceil : |(t.delta:ℝ)| *(piBounds.hi:ℝ)*unit≤(⌈|t.delta| *piBounds.hi*unit⌉:ℝ) := by
    exact_mod_cast Int.le_ceil (|t.delta| *piBounds.hi*unit)
  rw [eq',Pack.half];simp only [blank0,Bool.false_eq_true,ite_false,special,Int.cast_add,Int.cast_natCast]
  norm_num [unit] at base ceil ⊢
  linarith only [base,MAX,ceil,tri]

def Pack.port (t : Pack) : Matrix 31 := Vector.ofFn fun a=>Vector.ofFn fun b=>meet fun i : Fin 256=> -(t.half i a+t.half i b)

theorem two_ends {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {time : TurnBox 17} {w : List Int} (good : outerRows w=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d time)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) (s : Step) (sm : portTrace w s=true)
    (t : Pack) (hk : 0≤t.k) (book : t.portOK=true) (a b : Fin 32)
    (left : Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.first).val)) a)
    (right : Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.last).val)) b) :
    (value t.port a b:ℝ)≤(unit:ℝ)*segmentFor (t.k:ℝ) w (scaled d label) s := by
  let p := scaled d label
  let σ := length (p (17+s.shell))
  obtain ⟨range,g,h,eq,A,B⟩ := priced_domains_of_word (t.k:ℝ) good L freq coarse cap order H real s sm
  have lo : (shellGrid 256 0:ℝ)≤σ := by
    have lower := range.1
    change (3609/800:ℝ)-3≤σ at lower
    norm_num [shellGrid,grid,unit]
    linarith only [lower]
  have hi : σ≤(shellGrid 256 (255+1):ℝ) := range.2.trans (by norm_num [shellGrid,grid,unit] : (441631/100000:ℝ)≤shellGrid 256 (255+1))
  obtain ⟨i,l,u⟩ := Fan.B17Unit22.FanProduct.bin (fun k=>(shellGrid 256 k:ℝ)) σ (n:=255) lo hi
  have sites : ∀ j∈[s.first,s.last],j<17 ∧ ∃ k : Fin 39,j∈fs w k.val ∧ 17+s.shell∈fs w k.val :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp sm).2
  simp only [owner,Nat.mod_eq_of_lt (sites s.first (by simp)).1,Nat.mod_eq_of_lt (sites s.last (by simp)).1] at left right
  have P := endpoint t hk book i a range.2 (length_nonneg _) (length_nonneg _) ⟨l,u⟩ left A
  have Q := endpoint t hk book i b range.2 (length_nonneg _) (length_nonneg _) ⟨l,u⟩ right B
  have z : value t.port a b≤ -(t.half i a+t.half i b) := by
    simpa only [Pack.port,value,Exact.Certificate.FiniteTable.vector_get_ofFn] using
      (meet_le (fun k : Fin 256=> -(t.half k a+t.half k b)) i)
  have R : (value t.port a b:ℝ)≤ -((t.half i a:ℝ)+(t.half i b:ℝ)) := by exact_mod_cast z
  rw [eq]
  have pos : 0≤(unit:ℝ) := by norm_num [unit]
  linarith only [P,Q,R,mul_le_mul_of_nonneg_left (le_abs_self g) pos,mul_le_mul_of_nonneg_left (neg_le_abs h) pos]
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate
