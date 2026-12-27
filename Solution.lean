module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace SixRanks
variable {𝕜 W : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]

/-- Dimension as an integer, so differences are ordinary signed differences. -/
noncomputable def dim (A : Submodule 𝕜 W) : ℤ := Module.finrank 𝕜 A

/-- Dimension of the image of A modulo B. -/
noncomputable def gain (A B : Submodule 𝕜 W) : ℤ := dim A - dim (A ⊓ B)

private theorem mono {A B : Submodule 𝕜 W} (h : A ≤ B) : dim A ≤ dim B := by
  unfold dim
  exact Int.ofNat_le.mpr (Submodule.finrank_mono h)

private theorem valuation (A B : Submodule 𝕜 W) :
    dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  unfold dim
  omega

private theorem gs (A B : Submodule 𝕜 W) : gain A B = dim (A ⊔ B) - dim B := by
  have := valuation A B
  unfold gain
  omega

private theorem gm {A B C D : Submodule 𝕜 W} (h : A ≤ B) (k : D ≤ C) :
    gain A C ≤ gain B D := by
  have h1 := mono (sup_le_sup h (le_refl C))
  have h2 := mono (inf_le_inf (le_refl B) k)
  apply le_trans (b := gain B C)
  · rw [gs, gs]
    omega
  · unfold gain
    omega

private theorem subleft (A B X : Submodule 𝕜 W) :
    gain (A ⊔ B) X ≤ gain A X + gain B X := by
  have h := valuation (A ⊔ X) (B ⊔ X)
  have k := mono (le_inf (show X ≤ A ⊔ X from le_sup_right) (show X ≤ B ⊔ X from le_sup_right))
  have e : (A ⊔ X) ⊔ (B ⊔ X) = (A ⊔ B) ⊔ X := by rw [sup_sup_sup_comm, sup_idem]
  rw [e] at h
  rw [gs, gs, gs]
  omega

private theorem subright (A S T : Submodule 𝕜 W) :
    gain A (S ⊓ T) ≤ gain A S + gain A T := by
  have h := valuation (A ⊓ S) (A ⊓ T)
  have k := mono (sup_le (show A ⊓ S ≤ A from inf_le_left) (show A ⊓ T ≤ A from inf_le_left))
  have e : (A ⊓ S) ⊓ (A ⊓ T) = A ⊓ (S ⊓ T) := by rw [inf_inf_inf_comm, inf_idem]
  rw [e] at h
  unfold gain
  omega

private theorem four (A B S T : Submodule 𝕜 W) :
    gain A S + gain A T + gain B S + gain B T ≥
      gain A (S ⊓ T) + gain B (S ⊓ T) + (gain (A ⊔ B) S + gain (A ⊔ B) T) -
      gain (A ⊔ B) (S ⊓ T) := by
  let R (X : Submodule 𝕜 W) := (X ⊓ S) ⊔ (X ⊓ T)
  have eqn (X : Submodule 𝕜 W) :
      gain X S + gain X T - gain X (S ⊓ T) = dim X - dim (R X) := by
    have h := valuation (X ⊓ S) (X ⊓ T)
    have e : (X ⊓ S) ⊓ (X ⊓ T) = X ⊓ (S ⊓ T) := by rw [inf_inf_inf_comm, inf_idem]
    rw [e] at h
    unfold R gain
    omega
  have sub (X : Submodule 𝕜 W) : R X ≤ X := sup_le inf_le_left inf_le_left
  have map {X Y : Submodule 𝕜 W} (h : X ≤ Y) : R X ≤ R Y :=
    sup_le_sup (inf_le_inf h le_rfl) (inf_le_inf h le_rfl)
  have a := mono (inf_le_inf (sub A) (sub B))
  have b := mono (sup_le (map (show A ≤ A ⊔ B from le_sup_left)) (map (show B ≤ A ⊔ B from le_sup_right)))
  have c := valuation (R A) (R B)
  have d := valuation A B
  have e := eqn A
  have f := eqn B
  have g := eqn (A ⊔ B)
  omega

private theorem cross {A H V Q : Submodule 𝕜 W} (a : A ≤ H) (v : V ≤ Q) :
    dim (V ⊓ H) - dim (V ⊓ A) ≤ dim (H ⊓ Q) - dim (A ⊓ Q) := by
  have s := mono (sup_le (inf_le_inf v (le_refl H))
    (show Q ⊓ A ≤ Q ⊓ H from inf_le_inf le_rfl a))
  have t := mono (show (V ⊓ H) ⊓ (Q ⊓ A) ≤ V ⊓ A from
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  have h := valuation (V ⊓ H) (Q ⊓ A)
  rw [inf_comm H Q, inf_comm A Q]
  omega

private theorem link {H L V Q : Submodule 𝕜 W} (a : H ≤ L) (v : V ≤ Q) :
    dim V - dim L + dim H - dim Q - gain V L ≤
    gain H Q - dim (L ⊔ Q) + dim (V ⊓ H) := by
  have e := cross a v
  have t := valuation L Q
  unfold gain
  omega

private theorem ybound {A H V Q D : Submodule 𝕜 W} (a : A ≤ H) (v : V ≤ Q) (z : A ≤ D) :
    dim (V ⊓ H) + gain H Q ≤ dim V - gain V D + dim H - dim A + gain A Q := by
  have e := cross a v
  have t := mono (inf_le_inf (le_refl V) z)
  unfold gain
  omega

private theorem xbound {S L H Q G : Submodule 𝕜 W} (a : H ≤ L) (v : Q ≤ S) (z : G ≤ S) :
    -dim (L ⊔ Q) + gain H Q ≤ -dim L - gain G L - dim Q + dim S + gain H S := by
  have j : G ⊔ L ≤ (L ⊔ Q) ⊔ (H ⊔ S) :=
    sup_le (z.trans (le_sup_right.trans le_sup_right)) (le_sup_left.trans le_sup_left)
  have m : H ⊔ Q ≤ (L ⊔ Q) ⊓ (H ⊔ S) :=
    le_inf (sup_le_sup a le_rfl) (sup_le_sup le_rfl v)
  have h := valuation (L ⊔ Q) (H ⊔ S)
  have e := mono j
  have f := mono m
  rw [gs, gs, gs]
  omega

private theorem rowbound {V D A C S T : Submodule 𝕜 W} (v : V ≤ S ⊓ T) (w : A ⊔ C ≤ D) :
    gain V D ≤ dim (S ⊓ T) - dim (A ⊔ C) + gain A (S ⊓ T) + gain C S + gain C T := by
  have h := gm v w
  have k := subleft A C (S ⊓ T)
  have l := subright C S T
  rw [gs (S ⊓ T) (A ⊔ C), sup_comm] at h
  rw [gs (A ⊔ C)] at k
  omega

private theorem colbound {G L A B S Z : Submodule 𝕜 W} (v : G ≤ S ⊓ Z) (w : A ⊔ B ≤ L) :
    gain G L ≤ dim (S ⊓ Z) - dim (A ⊔ B) + gain (A ⊔ B) S + gain A Z + gain B Z := by
  have h := gm v w
  have k := subleft A B Z
  have l := subright (A ⊔ B) S Z
  rw [gs (S ⊓ Z) (A ⊔ B), sup_comm] at h
  rw [gs (A ⊔ B)] at l
  omega

private theorem eliminate (R N b e p v a z q L M x y ao co da dc : ℤ)
    (hr : R ≥ b + e - N)
    (hs : v - p + a - z - q ≤ N + x + y)
    (hx : x ≤ -p - q) (hy : y ≤ v - q)
    (he : 2 * (x + N) ≤ -2*p - L - 2*z - co + e)
    (hb : 2 * (y + N) ≤ 2*v - M + 2*a - ao + b)
    (hl : L + 2*a + dc - co ≤ e)
    (hm : M - 2*z + da - ao ≤ b) :
    2*(M+L+a-z) + max (2*ao) da + max (2*co) dc ≤ 2*(R+q) := by
  simp only [max_def]
  split_ifs <;> omega

private theorem joint (A B C P S T Z V D E I J : Submodule 𝕜 W)
    (ab : A ⊔ B ≤ P) (ac : A ⊔ C ≤ D) (bc : B ⊔ C ≤ E)
    (st : V ≤ S ⊓ T) (sz : I ≤ S ⊓ Z) (tz : J ≤ T ⊓ Z) :
    2*(gain V D + gain V E + (gain I P + gain J P) + dim (A ⊔ B) - dim (S ⊓ T)) +
    max (2*(dim A + dim B))
      (dim A + dim B + dim (A ⊔ C) + dim (B ⊔ C) - 2*(gain C S + gain C T)) +
    max (2*(-dim S - dim T))
      (-dim S - dim T - dim (S ⊓ Z) - dim (T ⊓ Z) - 2*(gain A Z + gain B Z))
    ≤ 2*(gain A S + gain A T + gain B S + gain B T + gain V P) := by
  have hx : -dim (P ⊔ (S ⊓ T)) ≤ -dim P - gain V P := by
    have t := mono (sup_le_sup st (le_refl P))
    rw [gs, sup_comm P]
    omega
  have hy : dim (V ⊓ (A ⊔ B)) ≤ dim V - gain V P := by
    have t := mono (inf_le_inf (le_refl V) ab)
    unfold gain
    omega
  apply eliminate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (four A B S T) (link ab st) hx hy
  · have h1 := xbound ab (show S ⊓ T ≤ S from inf_le_left) (sz.trans inf_le_left)
    have h2 := xbound ab (show S ⊓ T ≤ T from inf_le_right) (tz.trans inf_le_left)
    omega
  · have h1 := ybound (show A ≤ A ⊔ B from le_sup_left) st (le_sup_left.trans ac)
    have h2 := ybound (show B ≤ A ⊔ B from le_sup_right) st (le_sup_left.trans bc)
    omega
  · have h1 := colbound sz ab
    have h2 := colbound tz ab
    omega
  · have h1 := rowbound st ac
    have h2 := rowbound st bc
    omega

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
  dsimp only
  apply joint
  · exact sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)
  · exact sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)
  · exact sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)
  · exact le_inf (inf_le_inf le_sup_right le_rfl) (inf_le_inf le_sup_right le_rfl)
  · exact le_inf (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)
  · exact le_inf (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_left le_rfl)

private theorem lowA (H D E : Submodule 𝕜 W) :
    dim (D ⊓ H) + dim (E ⊓ H) - dim (D ⊓ E) ≤ dim ((D ⊓ H) ⊔ (E ⊓ H)) := by
  have h := mono (inf_le_inf (show D ⊓ H ≤ D from inf_le_left) (show E ⊓ H ≤ E from inf_le_left))
  have j := valuation (D ⊓ H) (E ⊓ H)
  omega

private theorem lowC {H F : Submodule 𝕜 W} (U V : Submodule 𝕜 W) (h : H ≤ F) (g : U ⊔ V = F) :
    2 * dim H - dim (U ⊓ H) - dim (V ⊓ H) - dim F ≤ -dim ((U ⊓ H) ⊓ (V ⊓ H)) := by
  have e := mono (inf_le_inf (show U ⊓ H ≤ U from inf_le_left) (show V ⊓ H ≤ V from inf_le_left))
  have f := valuation U V
  rw [g] at f
  have hu : U ≤ F := le_sup_left.trans g.le
  have hv : V ≤ F := le_sup_right.trans g.le
  have a := mono (sup_le hu h)
  have b := mono (sup_le hv h)
  have c := valuation U H
  have d := valuation V H
  omega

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
  let F := F₁ ⊔ F₂ ⊔ F₃
  let H := (E₁ ⊔ E₂ ⊔ E₃) ⊓ F
  have h : H ≤ F := inf_le_right
  have a := lowA H E₁ E₂
  have b := lowA H E₁ E₃
  have c := lowA H E₂ E₃
  have d := lowC (F₂ ⊔ F₃) (F₁ ⊔ F₃) h (by
    rw [sup_sup_sup_comm, sup_idem, sup_comm F₂ F₁])
  have e := lowC (F₂ ⊔ F₃) (F₁ ⊔ F₂) h (by
    change _ = (F₁ ⊔ F₂) ⊔ F₃
    rw [sup_comm, ← sup_assoc, sup_assoc F₁ F₂ F₂, sup_idem])
  have f := lowC (F₁ ⊔ F₃) (F₁ ⊔ F₂) h (by
    change _ = (F₁ ⊔ F₂) ⊔ F₃
    rw [sup_comm, ← sup_assoc, sup_right_comm F₁ F₂ F₁, sup_idem])
  dsimp only [H, F] at a b c d e f
  dsimp only
  apply le_trans _ (shared_pairing E₁ E₂ E₃ F₁ F₂ F₃)
  apply add_le_add
  · apply add_le_add
    · omega
    · apply max_le_max le_rfl
      omega
  · apply max_le_max le_rfl
    omega

end SixRanks
