/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Crystal.H1
import KleshchevMartin.Crystal.H2
import KleshchevMartin.Crystal.Strings
import KleshchevMartin.Crystal.H4
import KleshchevMartin.Crystal.TwoColour
import KleshchevMartin.Crystal.Serre
import KleshchevMartin.Crystal.Words
import KleshchevMartin.Theorem.Choice
import KleshchevMartin.Crystal.HeadSupport
import KleshchevMartin.Crystal.Heads
import KleshchevMartin.Crystal.DividedSeries
import KleshchevMartin.Theorem.NeighbourProof
import KleshchevMartin.Crystal.EFMultiplicity
import KleshchevMartin.Bubbles.NewDots
import KleshchevMartin.AffineA
import KleshchevMartin.Basic
import KleshchevMartin.Bubbles.Central
import KleshchevMartin.Theorem.SelfExtension
import KleshchevMartin.Theorem.SplittingAPI
import KleshchevMartin.Imports
import KleshchevMartin.Bubbles.BubbleAction
import KleshchevMartin.Bubbles.Vacuum
import KleshchevMartin.Bubbles.DotSeries
import KleshchevMartin.Bubbles.BubbleBase
import KleshchevMartin.Bubbles.LastStrand
import KleshchevMartin.Bubbles.ActionEval
import KleshchevMartin.Bubbles.SlideAction
import KleshchevMartin.Bubbles.CycSlides
import KleshchevMartin.Bubbles.Truncation
import KleshchevMartin.Bubbles.BlockElt
import KleshchevMartin.Bubbles.NilHecke
import KleshchevMartin.Theorem.GradedComparison
import KleshchevMartin.Theorem.Graded
import KleshchevMartin.Crystal.Defect
import KleshchevMartin.Crystal.DividedPowers
import KleshchevMartin.Crystal.Basic
import KleshchevMartin.Crystal.DefectBound
import KleshchevMartin.Crystal.DividedAdjunction
import KleshchevMartin.Bubbles.BlockSlides
import KleshchevMartin.Bubbles.DotFactor
import KleshchevMartin.Bubbles.Bubble
import KleshchevMartin.NonVacuity
import KleshchevMartin.Crystal.WeakSl2
import KleshchevMartin.Crystal.Properties
import KleshchevMartin.Theorem.SplittingSupport
import KleshchevMartin.Theorem.Induction
import KleshchevMartin.Theorem.Presentation
import KleshchevMartin.Theorem.Neighbour
import KleshchevMartin.Crystal.KLBridge
import KleshchevMartin.Theorem.Splitting
import KleshchevMartin.Theorem.SplittingInputs
import KleshchevMartin.Theorem.Conditional
import KleshchevMartin.Theorem.GradedConditional
import KleshchevMartin.MainTheorem
import KleshchevMartin.Converse

/-!
# Kleshchev–Martin in KLR form

Root module.  It imports every module under `KleshchevMartin/`, so that
`scripts/AxiomAudit.lean` sees them all.
-/
