module

public import DiskCovering.N26.Lower.B14.Blocks
public import DiskCovering.N26.Lower.Residual.WindowWords
meta import DiskCovering.N26.Lower.B14.Blocks
meta import DiskCovering.N26.Lower.Residual.WindowWords

@[expose] public section

namespace DiskCovering.N26.Lower.B14.Residual
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Residual.WindowWords

def windows : List Job := [
  ⟨⟨[3],.window⟩,32,Block000.code,Block000.checked,Block000.physicalFaces,Block000.matches_faces⟩,
  ⟨⟨[2, 2, 2],.window⟩,39,Block001.code,Block001.checked,Block001.physicalFaces,Block001.matches_faces⟩,
  ⟨⟨[2, 2, 1, 2, 2],.window⟩,46,Block002.code,Block002.checked,Block002.physicalFaces,Block002.matches_faces⟩,
  ⟨⟨[1, 2, 2, 0, 1, 2],.window⟩,47,Block003.code,Block003.checked,Block003.physicalFaces,Block003.matches_faces⟩,
  ⟨⟨[1, 2, 2, 0, 2, 2],.window⟩,48,Block004.code,Block004.checked,Block004.physicalFaces,Block004.matches_faces⟩,
  ⟨⟨[1, 2, 2, 1, 0, 2],.window⟩,47,Block005.code,Block005.checked,Block005.physicalFaces,Block005.matches_faces⟩,
  ⟨⟨[1, 2, 2, 1, 2, 1, 2],.window⟩,52,Block006.code,Block006.checked,Block006.physicalFaces,Block006.matches_faces⟩,
  ⟨⟨[1, 2, 2, 1, 2, 0, 2],.window⟩,51,Block007.code,Block007.checked,Block007.physicalFaces,Block007.matches_faces⟩,
  ⟨⟨[1, 2, 2, 1, 1, 1, 2],.window⟩,51,Block008.code,Block008.checked,Block008.physicalFaces,Block008.matches_faces⟩,
  ⟨⟨[2, 1, 1, 2, 0, 2, 2],.window⟩,51,Block009.code,Block009.checked,Block009.physicalFaces,Block009.matches_faces⟩,
  ⟨⟨[2, 2, 1, 1, 2, 2],.window⟩,49,Block010.code,Block010.checked,Block010.physicalFaces,Block010.matches_faces⟩,
  ⟨⟨[2, 1, 1, 2, 1, 2, 2],.window⟩,52,Block011.code,Block011.checked,Block011.physicalFaces,Block011.matches_faces⟩,
  ⟨⟨[0, 2, 2, 1, 2, 0, 2],.window⟩,50,Block012.code,Block012.checked,Block012.physicalFaces,Block012.matches_faces⟩,
  ⟨⟨[2, 1, 1, 2, 2, 1, 2],.window⟩,52,Block013.code,Block013.checked,Block013.physicalFaces,Block013.matches_faces⟩,
  ⟨⟨[2, 1, 2, 2, 1, 2],.window⟩,49,Block014.code,Block014.checked,Block014.physicalFaces,Block014.matches_faces⟩,
  ⟨⟨[2, 0, 2, 2, 1, 1, 2],.window⟩,51,Block015.code,Block015.checked,Block015.physicalFaces,Block015.matches_faces⟩,
  ⟨⟨[2, 1, 1, 1, 1, 2, 2],.window⟩,51,Block016.code,Block016.checked,Block016.physicalFaces,Block016.matches_faces⟩,
  ⟨⟨[0, 2, 2, 1, 2, 1, 2, 1],.window⟩,54,Block017.code,Block017.checked,Block017.physicalFaces,Block017.matches_faces⟩,
  ⟨⟨[0, 2, 2, 1, 1, 1, 2],.window⟩,50,Block018.code,Block018.checked,Block018.physicalFaces,Block018.matches_faces⟩,
  ⟨⟨[2, 1, 1, 2, 1, 1, 2, 2],.window⟩,55,Block019.code,Block019.checked,Block019.physicalFaces,Block019.matches_faces⟩,
  ⟨⟨[2, 1, 2, 1, 2, 0, 2, 2],.window⟩,55,Block020.code,Block020.checked,Block020.physicalFaces,Block020.matches_faces⟩,
  ⟨⟨[2, 1, 2, 1, 0, 2, 2],.window⟩,51,Block021.code,Block021.checked,Block021.physicalFaces,Block021.matches_faces⟩,
  ⟨⟨[1, 2, 1, 1, 0, 2, 1, 2],.window⟩,53,Block022.code,Block022.checked,Block022.physicalFaces,Block022.matches_faces⟩,
  ⟨⟨[2, 0, 2, 2, 1, 2, 1, 2],.window⟩,55,Block023.code,Block023.checked,Block023.physicalFaces,Block023.matches_faces⟩,
  ⟨⟨[1, 2, 1, 2, 1, 1, 2, 2],.window⟩,55,Block024.code,Block024.checked,Block024.physicalFaces,Block024.matches_faces⟩,
  ⟨⟨[1, 1, 0, 2, 2, 1, 2, 1],.window⟩,53,Block025.code,Block025.checked,Block025.physicalFaces,Block025.matches_faces⟩,
  ⟨⟨[1, 2, 1, 1, 2, 1, 0, 2],.window⟩,53,Block026.code,Block026.checked,Block026.physicalFaces,Block026.matches_faces⟩,
  ⟨⟨[1, 2, 1, 0, 1, 2, 1, 2],.window⟩,53,Block027.code,Block027.checked,Block027.physicalFaces,Block027.matches_faces⟩,
  ⟨⟨[1, 1, 1, 2, 1, 2, 2, 1],.window⟩,54,Block028.code,Block028.checked,Block028.physicalFaces,Block028.matches_faces⟩,
  ⟨⟨[2, 1, 0, 2, 1, 2, 1, 2],.window⟩,54,Block029.code,Block029.checked,Block029.physicalFaces,Block029.matches_faces⟩,
  ⟨⟨[2, 0, 1, 2, 1, 2, 1, 2],.window⟩,54,Block030.code,Block030.checked,Block030.physicalFaces,Block030.matches_faces⟩,
  ⟨⟨[2, 1, 1, 2, 2, 1, 1, 2],.window⟩,55,Block031.code,Block031.checked,Block031.physicalFaces,Block031.matches_faces⟩,
  ⟨⟨[2, 0, 2, 1, 1, 1, 2, 1, 2],.window⟩,57,Block032.code,Block032.checked,Block032.physicalFaces,Block032.matches_faces⟩,
  ⟨⟨[2, 1, 1, 1, 1, 1, 2, 1, 2],.window⟩,57,Block033.code,Block033.checked,Block033.physicalFaces,Block033.matches_faces⟩,
  ⟨⟨[2, 1, 0, 2, 1, 2, 2],.window⟩,51,Block034.code,Block034.checked,Block034.physicalFaces,Block034.matches_faces⟩,
  ⟨⟨[2, 1, 1, 1, 0, 2, 1, 2],.window⟩,53,Block035.code,Block035.checked,Block035.physicalFaces,Block035.matches_faces⟩,
  ⟨⟨[1, 2, 1, 1, 2, 0, 1, 2],.window⟩,53,Block036.code,Block036.checked,Block036.physicalFaces,Block036.matches_faces⟩,
  ⟨⟨[2, 1, 1, 1, 1, 1, 1, 2],.window⟩,53,Block037.code,Block037.checked,Block037.physicalFaces,Block037.matches_faces⟩,
  ⟨⟨[2, 0, 2, 1, 2, 0, 2, 2],.window⟩,54,Block038.code,Block038.checked,Block038.physicalFaces,Block038.matches_faces⟩,
  ⟨⟨[1, 2, 1, 2, 1, 1, 1, 2, 1, 2],.window⟩,61,Block039.code,Block039.checked,Block039.physicalFaces,Block039.matches_faces⟩,
  ⟨⟨[2, 0, 2, 2, 0, 2, 2],.window⟩,51,Block040.code,Block040.checked,Block040.physicalFaces,Block040.matches_faces⟩,
  ⟨⟨[2, 0, 0, 2, 1, 2, 1, 2],.window⟩,53,Block041.code,Block041.checked,Block041.physicalFaces,Block041.matches_faces⟩,
  ⟨⟨[2, 1, 1, 0, 2, 1, 1, 2],.window⟩,53,Block042.code,Block042.checked,Block042.physicalFaces,Block042.matches_faces⟩,
  ⟨⟨[2, 1, 1, 0, 1, 2, 1, 2],.window⟩,53,Block043.code,Block043.checked,Block043.physicalFaces,Block043.matches_faces⟩,
  ⟨⟨[2, 0, 2, 0, 2, 1, 1, 2],.window⟩,53,Block044.code,Block044.checked,Block044.physicalFaces,Block044.matches_faces⟩,
  ⟨⟨[2, 0, 2, 1, 1, 1, 1, 2],.window⟩,53,Block045.code,Block045.checked,Block045.physicalFaces,Block045.matches_faces⟩,
  ⟨⟨[2, 0, 2, 1, 1, 2, 0, 2],.window⟩,53,Block046.code,Block046.checked,Block046.physicalFaces,Block046.matches_faces⟩,
  ⟨⟨[1, 1, 1, 1, 2, 1, 2, 0, 2],.window⟩,56,Block047.code,Block047.checked,Block047.physicalFaces,Block047.matches_faces⟩,
  ⟨⟨[1, 1, 1, 2, 1, 1, 1, 1, 2],.window⟩,56,Block048.code,Block048.checked,Block048.physicalFaces,Block048.matches_faces⟩,
  ⟨⟨[2, 1, 2, 0, 2, 0, 2, 1, 2],.window⟩,57,Block049.code,Block049.checked,Block049.physicalFaces,Block049.matches_faces⟩,
  ⟨⟨[2, 1, 1, 1, 2, 0, 2, 1, 2],.window⟩,57,Block050.code,Block050.checked,Block050.physicalFaces,Block050.matches_faces⟩,
  ⟨⟨[2, 0, 2, 1, 2, 1, 1, 1, 2],.window⟩,57,Block051.code,Block051.checked,Block051.physicalFaces,Block051.matches_faces⟩,
  ⟨⟨[2, 1, 1, 2, 0, 2, 1, 1, 2],.window⟩,57,Block052.code,Block052.checked,Block052.physicalFaces,Block052.matches_faces⟩,
  ⟨⟨[2, 0, 2, 1, 2, 0, 2, 1, 2],.window⟩,57,Block053.code,Block053.checked,Block053.physicalFaces,Block053.matches_faces⟩,
  ⟨⟨[1, 1, 2, 1, 1, 2, 1, 2, 1, 2],.ring⟩,62,Block054.code,Block054.checked,Block054.physicalFaces,Block054.matches_faces⟩,
  ⟨⟨[1, 1, 2, 1, 2, 1, 1, 2, 1, 2],.ring⟩,62,Block055.code,Block055.checked,Block055.physicalFaces,Block055.matches_faces⟩,
  ⟨⟨[1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2],.ring⟩,64,Block056.code,Block056.checked,Block056.physicalFaces,Block056.matches_faces⟩,
  ⟨⟨[1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2],.ring⟩,64,Block057.code,Block057.checked,Block057.physicalFaces,Block057.matches_faces⟩,
  ⟨⟨[0, 2, 1, 2, 1, 2, 1, 2, 1, 2],(.inward 6)⟩,64,Block063.code,Block063.checked,Block063.physicalFaces,Block063.matches_faces⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked9_0 :
    (words 8 14).all (fun tail => windows.any (hits (0::tail)))=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked9_1 :
    (words 8 13).all (fun tail => windows.any (hits (1::tail)))=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked9_2 :
    (words 8 12).all (fun tail => windows.any (hits (2::tail)))=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked10_0 :
    (words 9 14).all (fun tail => windows.any (hits (0::tail)))=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked10_1 :
    (words 9 13).all (fun tail => windows.any (hits (1::tail)))=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked10_2 :
    (words 9 12).all (fun tail => windows.any (hits (2::tail)))=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked11_0 :
    (words 10 14).all (fun tail => windows.any (hits (0::tail)))=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked11_1 :
    (words 10 13).all (fun tail => windows.any (hits (1::tail)))=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked11_2 :
    (words 10 12).all (fun tail => windows.any (hits (2::tail)))=true := by native_decide

theorem all_pure (w : List ℕ) (hk : 9 ≤ w.length ∧ w.length ≤ 11)
    (total : w.sum=14) (small : ∀ a∈w,a≤2) : windows.any (hits w)=true := by
  cases w with
  | nil => simp at hk
  | cons a tail =>
    have ha : a≤2 := small a (.head _)
    have member := words_complete tail (fun b hb => small b (.tail _ hb))
    have sizes : tail.length=8 ∨ tail.length=9 ∨ tail.length=10 := by
      simp only [List.length_cons] at hk
      omega
    have bounds : a=0 ∨ a=1 ∨ a=2 := by omega
    rcases sizes with hn|hn|hn <;> rcases bounds with rfl|rfl|rfl <;>
      simp only [List.sum_cons] at total <;> rw [hn] at member
    · exact List.all_eq_true.mp checked9_0 tail (by rwa [show tail.sum=14 by omega] at member)
    · exact List.all_eq_true.mp checked9_1 tail (by rwa [show tail.sum=13 by omega] at member)
    · exact List.all_eq_true.mp checked9_2 tail (by rwa [show tail.sum=12 by omega] at member)
    · exact List.all_eq_true.mp checked10_0 tail (by rwa [show tail.sum=14 by omega] at member)
    · exact List.all_eq_true.mp checked10_1 tail (by rwa [show tail.sum=13 by omega] at member)
    · exact List.all_eq_true.mp checked10_2 tail (by rwa [show tail.sum=12 by omega] at member)
    · exact List.all_eq_true.mp checked11_0 tail (by rwa [show tail.sum=14 by omega] at member)
    · exact List.all_eq_true.mp checked11_1 tail (by rwa [show tail.sum=13 by omega] at member)
    · exact List.all_eq_true.mp checked11_2 tail (by rwa [show tail.sum=12 by omega] at member)

attribute [irreducible] windows

end DiskCovering.N26.Lower.B14.Residual
