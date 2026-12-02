module

public import Mathlib

/-!
# Ackelsberg and Richter, Question 16.9: the answer is no

Ackelsberg and Richter (arXiv:2604.12864, Question 16.9) ask whether every set `B` of positive
integers with upper density `1` is a `d`-essential component, i.e. `d(A + B) > d(A)` (lower density
on the left) for every `A` whose density exists and lies in `(0, 1)`. The answer is no. The
definitions are those of formal-conjectures (`FormalConjecturesForMathlib/Data/Set/Density.lean`)
and the statement is the one proposed in `FormalConjectures/Arxiv/2604.12864.lean` (PR #8236).
-/

@[expose] public section

open Filter

open scoped Topology Pointwise

namespace Set

/-- The proportion of elements of `{x ∈ A | x < b}` that lie in `S`. -/
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- The upper density of `S` (relative to `A`). -/
noncomputable def upperDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.limsup fun (b : β) ↦ S.partialDensity A b

/-- The lower density of `S` (relative to `A`). -/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

/-- `S` has density `α` (relative to `A`). -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Arxiv.«2604.12864»

/-- `B` is a `d`-essential component: `d(A + B) > d(A)` (lower density on the left) for every `A`
avoiding `0` whose density exists and lies in `(0, 1)`. -/
def IsDEssentialComponent (B : Set ℕ) : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → ∀ α ∈ Set.Ioo (0 : ℝ) 1, A.HasDensity α →
    α < (A + B).lowerDensity

end Arxiv.«2604.12864»

namespace Arxiv.«2604.12864»

/-- Question 16.9 has a negative answer. -/
theorem isDEssentialComponent_of_upperDensity_eq_one :
    ¬ ∀ B : Set ℕ, 0 ∉ B → B.upperDensity = 1 → IsDEssentialComponent B := by
  sorry

end Arxiv.«2604.12864»
