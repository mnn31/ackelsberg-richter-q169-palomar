module

public import Mathlib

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

theorem Set.partialDensity_le_one {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : S.partialDensity A b ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact mod_cast Set.ncard_le_ncard <| Set.inter_subset_inter_left _ Set.inter_subset_right

@[simp]
theorem Nat.ncard_Iio (b : ℕ) : (Set.Iio b).ncard = b := by
  rw [← Finset.coe_Iio, Set.ncard_coe_finset]
  exact Nat.card_Iio _
