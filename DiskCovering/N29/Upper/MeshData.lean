module

public import DiskCovering.Geometry.Rod.MeshCertificate
public import DiskCovering.N29.Root.Input
public import DiskCovering.Exact.Interval.Interval

@[expose] public section

namespace DiskCovering.N29.Upper.Mesh

open Geometry.Rod.MeshCertificate

/-! Root-box mesh search, replayed on actual interval data.
  the offline certificate generator 117368e0a7cf3f501cdbbfa808cd1a7ed980d0ee367789f963cda24b3eb2a070
  the offline certificate generator 1d4004a048ecd8b0d9ced7cb78752941cc7509160b0878347a147764fd31ddc2
  the exact certificate input 3b420092424f415f24938e41243b25d9b53e688f5e33fb6df11e20708e8c321b
  the offline certificate generator 9b02eeb40c921a62f03c45bedfaa4fc7f14acfeb3f97f858452460699a86682d
  the exact certificate input a39fed6b61a5c79fd42d06320586156767395f8f141cf850a48b71015200fda0
  Consumers: Root.face, Root.owner, MeshCertificate.run_sound. -/

def steps : List Step := [
  .flip 32 33 46 31,
  .flip 37 38 46 36,
  .flip 45 29 46 44,
  .flip 29 30 46 44,
  .flip 30 31 46 44,
  .flip 42 43 46 41,
  .flip 33 34 46 31,
  .flip 43 44 46 41,
  .flip 31 34 46 44,
  .insert 34 35 46 28,
  .flip 35 36 46 28,
  .flip 46 44 34 28,
  .flip 36 38 46 28,
  .insert 28 36 38 27,
  .flip 36 37 38 27,
  .flip 38 46 28 27,
  .insert 31 34 44 26,
  .flip 31 33 34 26,
  .flip 44 30 31 26,
  .flip 34 28 44 26,
  .insert 26 44 30 25,
  .flip 26 28 44 25,
  .flip 44 29 30 25,
  .flip 28 46 44 25,
  .insert 41 44 46 24,
  .flip 41 43 44 24,
  .insert 27 46 28 23,
  .flip 27 38 46 23,
  .flip 46 25 28 23,
  .insert 24 46 41 22,
  .flip 46 40 41 22,
  .flip 46 39 40 22,
  .flip 46 38 39 22,
  .flip 46 23 38 22,
  .insert 22 23 38 21,
  .flip 23 27 38 21,
  .flip 38 39 22 21,
  .insert 23 25 28 20,
  .flip 25 26 28 20,
  .flip 26 34 28 20,
  .flip 26 33 34 20,
  .flip 26 31 33 20,
  .insert 25 46 44 19,
  .flip 46 24 44 19,
  .flip 25 23 46 19,
  .insert 21 39 22 18,
  .flip 22 23 21 18,
  .flip 21 38 39 18,
  .flip 22 46 23 18,
  .flip 22 24 46 18,
  .flip 39 40 22 18,
  .insert 19 25 23 17,
  .flip 23 46 19 17,
  .flip 46 24 19 17,
  .flip 25 20 23 17,
  .flip 25 26 20 17,
  .insert 18 24 46 16,
  .flip 24 17 46 16,
  .flip 18 22 24 16,
  .flip 24 19 17 16,
  .insert 18 46 23 15,
  .flip 46 17 23 15,
  .flip 18 16 46 15,
  .flip 17 20 23 15,
  .flip 23 21 18 15,
  .insert 20 33 34 14,
  .flip 34 28 20 14,
  .insert 20 31 33 13,
  .flip 31 32 33 13,
  .flip 33 14 20 13,
  .flip 20 26 31 13,
  .flip 26 30 31 13,
  .insert 13 31 32 12,
  .flip 13 30 31 12,
  .flip 13 26 30 12,
  .flip 26 25 30 12,
  .insert 12 25 30 11,
  .flip 30 31 12 11,
  .flip 12 26 25 11,
  .insert 25 29 30 10,
  .flip 30 11 25 10,
  .insert 25 44 29 9,
  .flip 44 45 29 9,
  .flip 29 10 25 9,
  .flip 25 19 44 9,
  .flip 19 24 44 9,
  .insert 9 24 44 8,
  .flip 44 45 9 8,
  .flip 9 19 24 8,
  .insert 24 43 44 7,
  .flip 44 8 24 7,
  .insert 24 41 43 6,
  .flip 41 42 43 6,
  .flip 43 7 24 6,
  .flip 24 22 41 6,
  .flip 22 40 41 6,
  .insert 6 41 42 5,
  .flip 6 40 41 5,
  .flip 6 22 40 5,
  .flip 22 18 40 5,
  .insert 5 18 40 4,
  .flip 40 41 5 4,
  .flip 5 22 18 4,
  .insert 18 39 40 3,
  .flip 40 4 18 3,
  .flip 18 38 39 3,
  .flip 18 21 38 3,
  .insert 3 21 38 2,
  .flip 38 39 3 2,
  .flip 21 27 38 2,
  .flip 27 37 38 2,
  .flip 3 18 21 2,
  .insert 2 37 38 1,
  .flip 2 27 37 1,
  .flip 2 21 27 1,
  .insert 28 35 36 0,
  .flip 36 27 28 0,
  .flip 27 23 28 0
]

def terminal : Vector Face 75 := ⟨#[⟨28, 34, 35⟩, ⟨27, 36, 37⟩, ⟨21, 23, 27⟩, ⟨20, 28, 23⟩, ⟨17, 19, 25⟩, ⟨17, 25, 26⟩, ⟨17, 26, 20⟩, ⟨16, 17, 46⟩, ⟨16, 18, 22⟩, ⟨16, 22, 24⟩, ⟨16, 24, 19⟩, ⟨16, 19, 17⟩, ⟨15, 46, 17⟩, ⟨15, 18, 16⟩, ⟨15, 16, 46⟩, ⟨15, 17, 20⟩, ⟨15, 20, 23⟩, ⟨15, 23, 21⟩, ⟨15, 21, 18⟩, ⟨14, 33, 34⟩, ⟨14, 34, 28⟩, ⟨14, 28, 20⟩, ⟨13, 32, 33⟩, ⟨13, 33, 14⟩, ⟨13, 14, 20⟩, ⟨13, 20, 26⟩, ⟨12, 31, 32⟩, ⟨12, 32, 13⟩, ⟨12, 13, 26⟩, ⟨11, 30, 31⟩, ⟨11, 31, 12⟩, ⟨11, 12, 26⟩, ⟨11, 26, 25⟩, ⟨10, 29, 30⟩, ⟨10, 30, 11⟩, ⟨10, 11, 25⟩, ⟨9, 45, 29⟩, ⟨9, 29, 10⟩, ⟨9, 10, 25⟩, ⟨9, 25, 19⟩, ⟨8, 44, 45⟩, ⟨8, 45, 9⟩, ⟨8, 9, 19⟩, ⟨8, 19, 24⟩, ⟨7, 43, 44⟩, ⟨7, 44, 8⟩, ⟨7, 8, 24⟩, ⟨6, 42, 43⟩, ⟨6, 43, 7⟩, ⟨6, 7, 24⟩, ⟨6, 24, 22⟩, ⟨5, 41, 42⟩, ⟨5, 42, 6⟩, ⟨5, 6, 22⟩, ⟨4, 40, 41⟩, ⟨4, 41, 5⟩, ⟨4, 5, 22⟩, ⟨4, 22, 18⟩, ⟨3, 39, 40⟩, ⟨3, 40, 4⟩, ⟨3, 4, 18⟩, ⟨2, 38, 39⟩, ⟨2, 39, 3⟩, ⟨2, 3, 18⟩, ⟨2, 18, 21⟩, ⟨1, 37, 38⟩, ⟨1, 38, 2⟩, ⟨1, 27, 37⟩, ⟨1, 2, 21⟩, ⟨1, 21, 27⟩, ⟨0, 28, 35⟩, ⟨0, 35, 36⟩, ⟨0, 36, 27⟩, ⟨0, 27, 23⟩, ⟨0, 23, 28⟩], by decide⟩
def parent : Vector (Fin 73) 75 := ⟨#[52, 56, 38, 37, 34, 35, 36, 24, 30, 32, 33, 31, 24, 26, 24, 25, 27, 29, 28, 50, 49, 23, 48, 47, 21, 22, 46, 45, 20, 44, 43, 18, 19, 42, 41, 17, 40, 39, 15, 16, 72, 71, 13, 14, 70, 69, 12, 68, 67, 10, 11, 66, 65, 9, 64, 63, 7, 8, 62, 61, 6, 60, 59, 4, 5, 58, 57, 55, 2, 3, 51, 54, 53, 1, 0], by decide⟩


end DiskCovering.N29.Upper.Mesh
