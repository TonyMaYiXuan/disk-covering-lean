module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast
meta import DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part00

def models : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 43, 44, 45, 47, 48, 49, 50, 52, 54, 56, 59, 60, 61, 64, 67, 68, 74, 75, 76, 77, 78, 79, 80, 83, 84, 85, 86, 87, 90, 91, 92, 93, 96, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 116, 117, 118, 119, 120, 121, 122, 124, 126, 127, 128, 129, 130, 132, 134, 136, 137, 144, 145, 146, 147, 148, 149, 150, 151, 152, 154, 155, 156, 157, 158, 161, 162, 163, 165, 166, 167, 168, 170, 172, 174, 177, 178, 179, 182, 185, 186, 192, 193, 194, 195, 196, 197, 198, 201, 202, 203, 204, 205, 208, 209, 210, 211, 214, 218, 221, 222, 223, 224, 226, 227, 228, 229, 231, 233, 235, 238, 239, 240, 243, 246, 247, 253, 254, 255, 256, 258, 260, 262, 265, 266, 267, 269, 271, 273, 274, 276, 279, 281, 283, 286, 289, 293, 296, 299, 300, 306, 307, 313, 314, 320, 325, 326, 327, 328, 329, 332, 333, 334, 335, 338, 342, 345, 346, 347, 348, 351, 355, 358, 359, 360, 361, 362, 367, 370, 373, 376, 380, 382, 384, 385, 386, 387, 389, 391, 392, 393, 394, 395, 397, 399, 401, 402, 409, 410, 411, 412, 413, 414, 415, 417, 419, 421, 422, 429, 430, 431, 432, 433, 434, 436, 437, 444, 445, 449, 451, 453, 463, 464, 465, 466, 467, 468, 469, 470, 472, 473, 475, 476, 477, 478, 481, 482, 484, 485, 486, 493, 494, 496, 499, 500, 501, 504, 506, 509, 510, 511, 513, 514, 515, 517, 519, 522, 527, 531, 532, 533, 535, 538, 539, 541, 544, 547, 552, 560, 561, 562, 563, 566, 568, 572, 573, 577, 579, 581, 582, 584, 587, 590, 593, 599, 602, 604, 609, 613, 615, 616, 618, 622, 627, 629, 633, 636, 639, 647, 651, 652, 656, 659, 663]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem check : models.all (fun k =>
    if h : k < 664 then MarkedPreparedFast.closedModelFast ⟨k, h⟩ MarkedPreparedFast.buckets11 else true) = true := by
  native_decide

theorem shard (m : Fin 664) (hm : m.val ∈ models) :
    MarkedPreparedFast.modelOk m := by
  have hc := List.all_eq_true.mp check m.val hm
  simp only [m.isLt, ↓reduceDIte] at hc
  have hfin : (⟨m.val, m.isLt⟩ : Fin 664) = m := Fin.ext rfl
  rw [hfin] at hc
  exact MarkedPreparedFast.closedModelFast_sound m hc

end DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part00
