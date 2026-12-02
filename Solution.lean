module

public import AcRiQ169

@[expose] public section

open scoped Pointwise

namespace Arxiv.«2604.12864»

theorem isDEssentialComponent_of_upperDensity_eq_one :
    ¬ ∀ B : Set ℕ, 0 ∉ B → B.upperDensity = 1 → IsDEssentialComponent B :=
  ErdosLean.AcRiQuestion169.isDEssentialComponent_of_upperDensity_eq_one

end Arxiv.«2604.12864»
