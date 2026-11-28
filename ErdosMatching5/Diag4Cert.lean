/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosMatching5.DualCertFast
public import ErdosMatching5.AllRAndRefutation

import Mathlib.Tactic

/-!
# Unconditional Pure-Kernel Proof of `D(4) = 385` (`DiagHolds 4`)

Closes `D(4): m(13, 4, 2) ≤ 385` (`C(13, 4) - C(11, 4) = 385`) **100% unconditionally** inside
the pure Lean 4 kernel (`0 sorry`, `0 native_decide`, standard 3 axioms only):

- **Case `¬ HasDisjointAvoiders 2 F` (`J(F) ≤ 1`):** `theorem_K_unshifted` gives `F.card ≤ 385`.
- **Case `HasDisjointAvoiders 2 F` (`J(F) ≥ 2`):** `not_mem_of_j2_top_tail` forbids
  `[0, 1, 10, 11]` on the `[12]`-board, and the 335-term half-integral (`scaleD = 2`) dual
  certificate `dualCertR4J2` proves `2 * F.card ≤ 769 < 770 = 2 * 385`, hence `F.card ≤ 384 < 385`.
-/

@[expose] public section

namespace ErdosMatching5.Diag4Cert

open ErdosMatching5
open ErdosMatching5.DualCertFast

/-- Exact half-integral (`scaleD = 2`) `[12]`-board dual certificate for `r = 4, J(F) ≥ 2`
(335 terms: 119 `ub`, 103 `cov`, 113 `part`; exact objective `769 / 2 = 384.5 < 385`). -/
def dualCertR4J2 : ScaledBoardCert 4 where
  scaleD := 2
  forcedOnes := []
  forcedZeros := [[0, 1, 10, 11]]
  avoidJ := 0
  ubTerms := [
    (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2),
    (8, 4), (9, 2), (10, 2), (11, 2), (12, 2), (13, 2), (14, 2), (15, 2),
    (16, 4), (17, 2), (18, 2), (19, 2), (20, 2), (21, 2), (22, 2), (23, 4),
    (24, 2), (25, 2), (26, 2), (27, 2), (28, 2), (29, 4), (30, 2), (31, 2),
    (32, 2), (33, 2), (34, 4), (35, 2), (36, 2), (37, 2), (38, 4), (39, 2),
    (40, 2), (41, 4), (42, 2), (43, 4), (45, 2), (46, 2), (47, 2), (48, 2),
    (49, 2), (50, 2), (51, 2), (52, 4), (53, 2), (54, 2), (55, 2), (56, 2),
    (57, 2), (58, 2), (59, 4), (60, 2), (61, 2), (62, 2), (63, 2), (64, 2),
    (65, 4), (66, 2), (67, 2), (68, 2), (69, 2), (70, 4), (71, 2), (72, 2),
    (73, 2), (74, 4), (75, 2), (76, 2), (77, 4), (78, 2), (79, 4), (81, 2),
    (82, 2), (83, 2), (84, 2), (85, 2), (86, 2), (87, 4), (88, 2), (89, 2),
    (90, 2), (91, 2), (92, 2), (94, 2), (174, 1), (203, 2), (287, 2), (293, 1),
    (313, 2), (369, 2), (370, 2), (372, 2), (375, 2), (376, 2), (377, 1), (380, 2),
    (381, 2), (390, 2), (392, 2), (395, 2), (396, 2), (405, 2), (425, 2), (426, 2),
    (427, 2), (430, 2), (431, 2), (440, 2), (441, 2), (460, 2), (461, 2)
  ]
  covTerms := [
    (137, 138, 1), (125, 140, 2), (126, 141, 2), (140, 141, 4), (181, 186, 1), (186, 187, 1),
    (187, 191, 2), (176, 204, 2), (204, 205, 2), (179, 207, 2), (180, 208, 4), (182, 210, 1),
    (94, 214, 2), (95, 215, 4), (188, 216, 2), (192, 220, 2), (196, 224, 1), (105, 225, 10),
    (109, 229, 2), (210, 231, 6), (113, 233, 10), (233, 234, 8), (215, 236, 2), (219, 240, 2),
    (121, 241, 2), (221, 242, 8), (123, 243, 4), (224, 245, 1), (126, 246, 4), (225, 246, 8),
    (127, 247, 5), (247, 248, 3), (131, 251, 2), (236, 251, 2), (133, 253, 8), (134, 254, 4),
    (251, 255, 2), (138, 258, 4), (139, 259, 10), (141, 261, 4), (152, 272, 6), (272, 273, 6),
    (273, 279, 2), (162, 282, 2), (281, 282, 2), (201, 285, 2), (207, 291, 2), (208, 292, 2),
    (292, 293, 1), (296, 297, 6), (297, 302, 2), (231, 315, 4), (234, 318, 4), (316, 321, 2),
    (318, 323, 2), (242, 326, 8), (307, 328, 2), (246, 330, 8), (248, 332, 5), (319, 334, 2),
    (251, 335, 4), (253, 337, 6), (337, 338, 6), (338, 342, 2), (259, 343, 8), (351, 352, 2),
    (269, 353, 4), (315, 371, 2), (318, 374, 4), (323, 379, 10), (326, 382, 12), (382, 383, 2),
    (330, 386, 4), (332, 388, 1), (335, 391, 2), (379, 394, 6), (382, 397, 8), (343, 399, 8),
    (384, 399, 2), (397, 400, 2), (397, 407, 7), (352, 408, 3), (398, 408, 2), (407, 408, 5),
    (353, 409, 2), (402, 412, 2), (393, 428, 2), (394, 429, 4), (397, 432, 2), (429, 433, 2),
    (399, 434, 8), (408, 443, 6), (434, 444, 8), (444, 450, 4), (418, 453, 2), (443, 463, 2),
    (444, 464, 2), (450, 470, 2), (453, 473, 6), (456, 476, 2), (473, 476, 2), (473, 483, 2),
    (476, 486, 2)
  ]
  partTerms := [
    (119, 209, 365, 2), (118, 279, 294, 2), (119, 182, 418, 2), (120, 190, 402, 2), (122, 263, 299, 2),
    (121, 196, 394, 2), (121, 218, 344, 2), (114, 275, 301, 2), (113, 266, 309, 2), (113, 268, 307, 2),
    (113, 271, 304, 2), (114, 170, 481, 2), (115, 185, 421, 2), (117, 224, 342, 2), (116, 198, 398, 2),
    (127, 210, 352, 5), (127, 251, 306, 2), (126, 257, 300, 2), (130, 172, 456, 2), (128, 260, 298, 2),
    (128, 250, 308, 2), (123, 269, 296, 6), (123, 187, 402, 2), (124, 222, 337, 2), (125, 268, 295, 2),
    (126, 188, 397, 4), (126, 192, 393, 4), (113, 227, 349, 2), (125, 185, 406, 2), (113, 225, 350, 2),
    (99, 179, 467, 2), (100, 179, 465, 2), (101, 271, 316, 2), (102, 262, 320, 2), (103, 178, 463, 2),
    (102, 183, 445, 2), (98, 276, 316, 2), (95, 263, 326, 2), (95, 278, 318, 2), (96, 194, 435, 2),
    (95, 248, 341, 2), (94, 197, 437, 2), (97, 194, 434, 2), (98, 173, 490, 2), (107, 265, 317, 2),
    (107, 270, 314, 2), (109, 197, 418, 2), (109, 199, 416, 2), (112, 218, 360, 2), (113, 172, 480, 2),
    (110, 227, 354, 2), (111, 267, 311, 2), (104, 252, 327, 2), (105, 177, 462, 2), (105, 180, 453, 6),
    (105, 181, 447, 2), (106, 239, 339, 2), (105, 230, 356, 2), (105, 238, 340, 2), (152, 219, 318, 4),
    (153, 165, 471, 2), (153, 166, 451, 2), (151, 212, 325, 2), (152, 176, 398, 4), (151, 211, 326, 2),
    (155, 171, 429, 2), (149, 213, 326, 2), (148, 244, 296, 2), (148, 184, 384, 2), (150, 256, 291, 2),
    (161, 167, 433, 2), (159, 251, 290, 2), (159, 245, 292, 1), (159, 182, 378, 1), (162, 201, 351, 4),
    (162, 181, 378, 1), (162, 174, 397, 1), (157, 202, 346, 2), (156, 232, 302, 2), (157, 206, 336, 2),
    (158, 210, 323, 2), (93, 281, 319, 4), (137, 187, 388, 1), (137, 239, 307, 2), (136, 190, 385, 2),
    (138, 236, 310, 2), (138, 272, 288, 2), (138, 223, 322, 2), (138, 196, 377, 1), (133, 179, 415, 2),
    (132, 242, 309, 2), (133, 207, 359, 2), (133, 195, 383, 2), (131, 222, 331, 2), (131, 248, 305, 2),
    (134, 226, 324, 2), (135, 189, 388, 2), (133, 248, 303, 2), (133, 277, 289, 2), (134, 168, 456, 2),
    (134, 193, 384, 2), (134, 204, 362, 2), (139, 217, 327, 2), (139, 221, 323, 10), (145, 199, 373, 2),
    (143, 169, 442, 2), (143, 175, 410, 2), (147, 207, 343, 2), (146, 213, 329, 2), (142, 277, 286, 2),
    (140, 235, 311, 2), (140, 237, 306, 2), (141, 186, 387, 2)
  ]
  pairTerms := []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Pure-kernel `rfl` verification of `dualCertR4J2` proving `F.card ≤ 384`. -/
theorem checkDualCertR4J2 : checkScaledBoardCert 4 384 dualCertR4J2 = true := rfl

/-- Any shifted `4`-uniform `NoThreeMatching` family on `Fin 13` with `HasDisjointAvoiders 2 F`
satisfies `F.card ≤ 384 < 385`. -/
theorem card_le_384_of_j2_r4 (F : Finset (Finset (Fin 13)))
    (hSh : IsShifted F) (hU : IsUniform 4 F) (hN : NoThreeMatching F)
    (hJ2 : HasDisjointAvoiders 2 F) :
    F.card ≤ 384 := by
  refine card_le_of_scaledBoardCert (r := 4) (T := 384) dualCertR4J2 checkDualCertR4J2 F hSh hU hN
    (fun h => by simp [dualCertR4J2] at h) ?_ ?_
  · intro fo hfo; simp [dualCertR4J2] at hfo
  · intro fz hfz s hs hle
    simp only [dualCertR4J2, List.mem_singleton] at hfz
    subst hfz
    have htail : [0, 1] ++ (List.range (4 - 2)).map (fun k => 2 * 4 + 2 + k) = [0, 1, 10, 11] := by
      decide
    exact not_mem_of_j2_top_tail (r := 4) (by decide) hSh hU hN hJ2 hs (htail.symm ▸ hle)

/-- **Unconditional `D(4) = 385` (`DiagHolds 4`):**
Every `4`-uniform `NoThreeMatching` family on `Fin 13` (shifted or unshifted) has at most
`385 = C(13, 4) - C(11, 4)` edges. -/
theorem diagHolds_4_unconditional : DiagHolds 4 := by
  intro G hU hN
  have h385 : Nat.choose (3 * 4 + 1) 4 - Nat.choose (3 * 4 - 1) 4 = 385 := by decide
  rw [h385]
  rcases exists_shifted_same_card G hU hN with ⟨F, hSh, hUF, hNF, hcard⟩
  rw [← hcard]
  by_cases hJ2 : HasDisjointAvoiders 2 F
  · have hle := card_le_384_of_j2_r4 F hSh hUF hNF hJ2
    omega
  · let p : Fin 13 := ⟨0, by decide⟩
    let q : Fin 13 := ⟨1, by decide⟩
    have hpq : p ≠ q := by decide
    have hK := theorem_K_unshifted (r := 4) (by decide) F hUF hNF p q hpq (by
      intro E₁ hE₁ E₂ hE₂ hp1 hq1 hp2 hq2 hd
      apply hJ2
      refine ⟨E₁, hE₁, E₂, hE₂, hd, ?_, ?_⟩
      · intro x hx
        have h0 : x.val ≠ 0 := fun h => hp1 ((Fin.ext (show x.val = p.val from h)) ▸ hx)
        have h1 : x.val ≠ 1 := fun h => hq1 ((Fin.ext (show x.val = q.val from h)) ▸ hx)
        omega
      · intro x hx
        have h0 : x.val ≠ 0 := fun h => hp2 ((Fin.ext (show x.val = p.val from h)) ▸ hx)
        have h1 : x.val ≠ 1 := fun h => hq2 ((Fin.ext (show x.val = q.val from h)) ▸ hx)
        omega)
    rw [starTwoFamily_card (by decide)] at hK
    have hstar : Nat.choose (3 * 4 + 1) 4 - Nat.choose (3 * 4 + 1 - 2) 4 = 385 := by decide
    rw [hstar] at hK
    exact hK

/-- Unconditional Erdős Matching Conjecture (`s = 2`) for `1 ≤ r ≤ 4` and ALL `n ≥ 3r - 1`. -/
theorem erdos_1020_s2_r_le_4_unconditional {r n : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4)
    (hn : 3 * r - 1 ≤ n)
    (F : Finset (Finset (Fin n))) (hU : IsUniform r F) (hN : NoThreeMatching F) :
    F.card ≤ max (Nat.choose (3 * r - 1) r) (Nat.choose n r - Nat.choose (n - 2) r) := by
  refine diagonal_implies_all_n (K := 4) ?_ r hr1 hr4 n hn F hU hN
  intro j hj1 hj4
  interval_cases j
  · exact diagHolds_1
  · exact diagHolds_2
  · exact diagHolds_3
  · exact diagHolds_4_unconditional

end ErdosMatching5.Diag4Cert
