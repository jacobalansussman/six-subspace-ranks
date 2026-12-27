module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace SixRanks
variable {𝕜 W : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]

/-- Dimension as an integer, so differences are ordinary signed differences. -/
noncomputable def dim (A : Submodule 𝕜 W) : ℤ := Module.finrank 𝕜 A

/-- Dimension of the image of A modulo B. -/
noncomputable def gain (A B : Submodule 𝕜 W) : ℤ := dim A - dim (A ⊓ B)


/-- The shared pairing inequality. E and F are arbitrary triples of labelled
subspaces. The dimensions are doubled to avoid fractions. The two maxima
encode four inequalities and the ambient dimension terms cancel. -/
theorem shared_pairing (E₁ E₂ E₃ F₁ F₂ F₃ : Submodule 𝕜 W) :
    let H := (E₁ ⊔ E₂ ⊔ E₃) ⊓ (F₁ ⊔ F₂ ⊔ F₃)
    let A := E₁ ⊓ H
    let B := E₂ ⊓ H
    let C := E₃ ⊓ H
    let P := (E₁ ⊔ E₂) ⊓ H
    let S := (F₂ ⊔ F₃) ⊓ H
    let T := (F₁ ⊔ F₃) ⊓ H
    let Z := (F₁ ⊔ F₂) ⊓ H
    let V := F₃ ⊓ H
    let M := gain V ((E₁ ⊔ E₃) ⊓ H) + gain V ((E₂ ⊔ E₃) ⊓ H)
    let L := gain (F₂ ⊓ H) P + gain (F₁ ⊓ H) P
    let R := gain A S + gain A T + gain B S + gain B T
    2*(M + L + dim (A ⊔ B) - dim (S ⊓ T)) +
    max (2*(dim A + dim B))
      (dim A + dim B + dim (A ⊔ C) + dim (B ⊔ C) - 2*(gain C S + gain C T)) +
    max (2*(-dim S - dim T))
      (-dim S - dim T - dim (S ⊓ Z) - dim (T ⊓ Z) - 2*(gain A Z + gain B Z))
    ≤ 2*(R + gain V P) := by
  sorry

/-- Four linear bounds in the observed ranks, using the lower estimates for
the two-index dimensions. All meets used for the numerical terms are
intersections of sums of labels, possibly after tracing on H. -/
theorem observed_bounds (E₁ E₂ E₃ F₁ F₂ F₃ : Submodule 𝕜 W) :
    let F := F₁ ⊔ F₂ ⊔ F₃
    let H := (E₁ ⊔ E₂ ⊔ E₃) ⊓ F
    let A := E₁ ⊓ H
    let B := E₂ ⊓ H
    let C := E₃ ⊓ H
    let P := (E₁ ⊔ E₂) ⊓ H
    let S := (F₂ ⊔ F₃) ⊓ H
    let T := (F₁ ⊔ F₃) ⊓ H
    let Z := (F₁ ⊔ F₂) ⊓ H
    let V := F₃ ⊓ H
    let M := gain V ((E₁ ⊔ E₃) ⊓ H) + gain V ((E₂ ⊔ E₃) ⊓ H)
    let L := gain (F₂ ⊓ H) P + gain (F₁ ⊓ H) P
    let R := gain A S + gain A T + gain B S + gain B T
    let a₁₂ := dim A + dim B - dim (E₁ ⊓ E₂)
    let a₁₃ := dim A + dim C - dim (E₁ ⊓ E₃)
    let a₂₃ := dim B + dim C - dim (E₂ ⊓ E₃)
    let c₁₂ := 2 * dim H - dim S - dim T - dim F
    let c₁₃ := 2 * dim H - dim S - dim Z - dim F
    let c₂₃ := 2 * dim H - dim T - dim Z - dim F
    2*(M + L + a₁₂ + c₁₂) +
    max (2*(dim A + dim B)) (dim A + dim B + a₁₃ + a₂₃ - 2*(gain C S + gain C T)) +
    max (2*(-dim S - dim T)) (-dim S - dim T + c₁₃ + c₂₃ - 2*(gain A Z + gain B Z))
    ≤ 2*(R + gain V P) := by
  sorry

end SixRanks
