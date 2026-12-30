/-
Copyright (c) 2026 Christoph Gackstatter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christoph Gackstatter
-/
module

public import DiamondRigidity.Ricci
public import DiamondRigidity.Null
public import DiamondRigidity.Weyl
public import DiamondRigidity.Screen

/-!
# Solution: algebraic core of diamond-volume rigidity

This module provides, with proofs, every definition and theorem that `Challenge.lean`
states, under the same names and with the same types. The definitions are in
`DiamondRigidity/Defs.lean`, the Ricci step in
`DiamondRigidity/Ricci.lean`, restriction to the null cone in
`DiamondRigidity/Null.lean`, the null lemma in
`DiamondRigidity/Weyl.lean`, and screen vanishing in
`DiamondRigidity/Screen.lean`.

`scripts/compare_challenge.py` checks that the two modules agree and lists the axioms used.
-/
