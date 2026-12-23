import CycleWitness

/- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   The rotation formulation from Open Math Agents, OEIS A394083. The dart type now aliases the frozen Lean4Human arc type.
   https://github.com/lefttosolve2/open-math-agents/pull/180002
   Licensed under the Apache License, Version 2.0, provided in the repository LICENSE. -/

namespace OMA.S_oeis_a394083

abbrev Dart (n : ℕ) := cycleCoArc n

def reverseDart {n : ℕ} (d : Dart n) : Dart n :=
  ⟨(d.val.2, d.val.1), d.property.1.symm, d.property.2.2, d.property.2.1⟩

def reversal (n : ℕ) : Equiv.Perm (Dart n) where
  toFun := reverseDart
  invFun := reverseDart
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The outgoing darts at each vertex form one cycle of the rotation. -/
def IsRotation {n : ℕ} (r : Equiv.Perm (Dart n)) : Prop :=
  (∀ d, (r d).val.1 = d.val.1) ∧
  ∀ d e, d.val.1 = e.val.1 → r.SameCycle d e

/-- The cycles of rotation composed with reversal are the faces. -/
noncomputable def faces {n : ℕ} (r : Equiv.Perm (Dart n)) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (r * reversal n)))

/-- Euler's equation for a cellular orientable embedding of the
cycle complement, which is connected in the stated range. -/
def HasEmbeddingGenus (n g : ℕ) : Prop :=
  ∃ r : Equiv.Perm (Dart n), IsRotation r ∧
    (2 : ℤ) - 2 * (g : ℤ) =
      (n : ℤ) - ((n * (n - 3) / 2 : ℕ) : ℤ) + (faces r : ℤ)

end OMA.S_oeis_a394083
