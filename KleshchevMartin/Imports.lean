/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Diagrams.CLQ.BubbleSlidesAll
import Categorification.Diagrams.CLQ.BubbleSlidesQGap
import Categorification.Diagrams.KL3.SymmetryOmega
import Categorification.KLR.Crystal.CrystalOps
import Categorification.KLR.Cor319
import Categorification.KLR.CyclotomicAction.VacuumBubble
import Categorification.TwoRep.RouqFakeBubbles

/-!
# Bubble calculus and crystal operators from categorification-lean

For `lem:bubble` and `lem:truncation`, we import the infinite Grassmannian relation, bubble
slides and symmetry `ω̃` of Khovanov–Lauda III (arXiv:0807.3250v1, Props. 3.3–3.4 and (3.43)).
The case `i ≠ j` in all degrees is `CLQ.slidesQ`. The bubbles, including fake ones, act on a
Rouquier family via `RouqFamily.bubbleHom` and `bubble_cwL`. Their values on the empty block
are given by `globalLoc_cw_app_of_vacuum`.

For `thm:crystal`, we import the crystal operators on KLR modules and the calculation
`End(S) = k` for simple modules (Khovanov–Lauda I, arXiv:0803.4121v2, §3.2 and Cor. 3.19).
-/
