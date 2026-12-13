import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The total of the compression model with the events of `game3`

The arithmetic of a proof in the compression model that bounds the events of `game3` one by one
(`BonsaiProof/Compression/EventAssembly.lean`). Write `t = q / 2^160`.

A compression query is charged for the value that its answer can hit (a target) and for the
hidden input that it can be. `T` is `2^-160` times the weighted count of the targets in
`game3`, and `a` that of the classes with hidden inputs, the chains and the FORS leaves. One
query has at most the weight 2 in both together, so `T + a ≤ 2 t`, and `a ≤ t`. The hidden
inputs are bounded by `Y`, a count in an ideal game, which moves to `game3` at the price of
`Y` times the cost and of a rest `r ≤ s' t`, the exhausted searches in the count of the hidden
chain values: `Y ≤ a + r + t Y`. The rest `R ≤ s t` holds the covered digests, which are
charged to the budget, and the small terms. The sum `T + Y + R` is at most `c t` wherever
`c t ≤ 1`, if `1 + s' + (2 + s + s')(c − 1) ≤ c (c − 1)`.

- `total_real_rest`: the inequality over `ℝ`.
- `total_le_rest`: **the total in `ℝ≥0∞`**, for a constant `c > 1` and rests `s` and `s'` with
  `1 + s' + (2 + s + s')(c − 1) ≤ c (c − 1)`.
- `fits_custody_rest`, `fits_regular_rest`: the condition holds for `c = 11/4` with
  `s = 1/8 + 1/512`, and for `c = 45/16` with `s = 1/4 + 1/512`, both with `s' = 1/8192`.
- `inv_two_pow_add`, `two_pow_mul_inv`, `inv_two_pow_le`, `natCast_mul_inv_le`,
  `le_of_mul_inv_le`: powers of two in `ℝ≥0∞`, for the numbers of the assembly.
-/

open ENNReal NNReal

namespace BonsaiProof.Numerics.IcmEvents

/-! ## A rest in the bound of the hidden inputs -/

/-- The total over `ℝ`, with a rest `r` in the bound of the hidden inputs. -/
theorem total_real_rest {c s s' t T a Y R r : ℝ} (hc1 : 1 < c) (hs' : 0 ≤ s')
    (hcs : 1 + s' + (2 + s + s') * (c - 1) ≤ c * (c - 1)) (ht0 : 0 ≤ t) (ht : c * t ≤ 1)
    (hT : T + a ≤ 2 * t) (ha : a ≤ t) (hY0 : 0 ≤ Y) (hYa : Y ≤ a + r + t * Y)
    (hr : r ≤ s' * t) (hR : R ≤ s * t) : T + Y + R ≤ c * t := by
  have hc0 : 0 < c - 1 := sub_pos.2 hc1
  -- `Y (c − 1) ≤ 1 + s'`.
  have h1 : Y * (c - 1) ≤ 1 + s' := by
    have h2 : Y * (1 - t) ≤ (1 + s') * t := by linarith
    have h3 : c * (Y * (1 - t)) ≤ c * ((1 + s') * t) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith [mul_nonneg hY0 (sub_nonneg.2 ht), mul_le_mul_of_nonneg_left ht
      (show 0 ≤ 1 + s' by linarith)]
  -- `t Y ≤ (c − 2 − s − s') t`.
  have h4 : t * Y ≤ (c - 2 - s - s') * t := by
    refine le_of_mul_le_mul_right ?_ hc0
    have h5 : t * (Y * (c - 1)) ≤ t * (1 + s') := mul_le_mul_of_nonneg_left h1 ht0
    have h6 : t * (1 + s') ≤ t * ((c - 2 - s - s') * (c - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) ht0
    calc t * Y * (c - 1) = t * (Y * (c - 1)) := by ring
      _ ≤ t * ((c - 2 - s - s') * (c - 1)) := h5.trans h6
      _ = (c - 2 - s - s') * t * (c - 1) := by ring
  linarith

/-- **The total with a rest in the bound of the hidden inputs.** Wherever `c t ≤ 1`: with
`T + a ≤ 2 t`, `a ≤ t`, the bound `Y ≤ a + r + t Y` of the hidden inputs with a rest
`r ≤ s' t`, and a rest `R ≤ s t` of the sum, the sum `T + Y + R` is at most `c t`, for `c > 1`
with `1 + s' + (2 + s + s') (c − 1) ≤ c (c − 1)`. -/
theorem total_le_rest {c s s' : ℝ≥0} (hc1 : 1 < c)
    (hcs : (1 : ℝ) + s' + (2 + s + s') * (c - 1) ≤ c * (c - 1)) {t T a Y R r : ℝ≥0∞}
    (hY : Y ≠ ⊤) (ht : c * t ≤ 1) (hT : T + a ≤ 2 * t) (ha : a ≤ t) (hYa : Y ≤ a + r + t * Y)
    (hr : r ≤ s' * t) (hR : R ≤ s * t) : T + Y + R ≤ c * t := by
  have ht' : t ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top (by exact_mod_cast (zero_lt_one.trans hc1).ne')] at ht
    exact absurd ht (by simp)
  have ha' : a ≠ ⊤ := ne_top_of_le_ne_top ht' ha
  have hT' : T ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num) ht') (le_self_add.trans hT)
  have hR' : R ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ht') hR
  have hr' : r ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ht') hr
  lift t to ℝ≥0 using ht'
  lift a to ℝ≥0 using ha'
  lift T to ℝ≥0 using hT'
  lift R to ℝ≥0 using hR'
  lift r to ℝ≥0 using hr'
  lift Y to ℝ≥0 using hY
  norm_cast at ht hT ha hYa hr hR ⊢
  rw [← NNReal.coe_le_coe] at ht hT ha hYa hr hR ⊢
  push_cast at ht hT ha hYa hr hR ⊢
  exact total_real_rest (by exact_mod_cast hc1) s'.coe_nonneg hcs t.coe_nonneg ht hT ha
    Y.coe_nonneg hYa hr hR

/-- `c = 11/4` holds the rest `s = 1/8 + 1/512` and the rest `s' = 1/8192` of the hidden inputs:
the covered digests of a custody key at `1/8`, two small terms at `1/1024` each, and the
exhausted searches in the count of the hidden chain values. The left side is
`154747/32768 ≈ 4.7225`, the right side `77/16 = 4.8125`. -/
theorem fits_custody_rest :
    (1 : ℝ) + ((1 / 8192 : ℝ≥0) : ℝ) +
        (2 + ((1 / 8 + 1 / 512 : ℝ≥0) : ℝ) + ((1 / 8192 : ℝ≥0) : ℝ)) *
          (((11 / 4 : ℝ≥0) : ℝ) - 1) ≤
      ((11 / 4 : ℝ≥0) : ℝ) * (((11 / 4 : ℝ≥0) : ℝ) - 1) := by
  push_cast
  norm_num

/-- `c = 45/16` holds the rest `s = 1/4 + 1/512` and the rest `s' = 1/8192` of the hidden
inputs: the covered digests of a regular key at `1/4`, and the rest as for custody keys. The
left side is `666109/131072 ≈ 5.0820`, the right side `1305/256 ≈ 5.0977`. -/
theorem fits_regular_rest :
    (1 : ℝ) + ((1 / 8192 : ℝ≥0) : ℝ) +
        (2 + ((1 / 4 + 1 / 512 : ℝ≥0) : ℝ) + ((1 / 8192 : ℝ≥0) : ℝ)) *
          (((45 / 16 : ℝ≥0) : ℝ) - 1) ≤
      ((45 / 16 : ℝ≥0) : ℝ) * (((45 / 16 : ℝ≥0) : ℝ) - 1) := by
  push_cast
  norm_num

/-! ## Powers of two -/

/-- `2^-(a+b) = 2^-a · 2^-b`. -/
theorem inv_two_pow_add (a b : ℕ) : (1 : ℝ≥0∞) / 2 ^ (a + b) = 1 / 2 ^ a * (1 / 2 ^ b) := by
  rw [pow_add, one_div, one_div, one_div,
    ENNReal.mul_inv (.inl (by positivity)) (.inl (by simp))]

/-- `2^a · 2^-(a+b) = 2^-b`. -/
theorem two_pow_mul_inv (a b : ℕ) : (2 : ℝ≥0∞) ^ a * (1 / 2 ^ (a + b)) = 1 / 2 ^ b := by
  rw [inv_two_pow_add, ← mul_assoc, one_div, ENNReal.mul_inv_cancel (by positivity) (by simp),
    one_mul]

/-- `2^-b ≤ 2^-a` for `a ≤ b`. -/
theorem inv_two_pow_le {a b : ℕ} (h : a ≤ b) : (1 : ℝ≥0∞) / 2 ^ b ≤ 1 / 2 ^ a :=
  ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two h) 1

/-- `n · 2^-k ≤ 2^-m` for a natural number `n` with `n · 2^m ≤ 2^k`. -/
theorem natCast_mul_inv_le {n k m : ℕ} (h : n * 2 ^ m ≤ 2 ^ k) :
    (n : ℝ≥0∞) * (1 / 2 ^ k) ≤ 1 / 2 ^ m := by
  rw [mul_one_div]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp))]
  exact_mod_cast h

/-- `q · 2^-(j+d) ≤ 2^-j` gives `q ≤ 2^d`, for a natural number `q`. -/
theorem le_of_mul_inv_le {q j d : ℕ} (h : (q : ℝ≥0∞) * (1 / 2 ^ (j + d)) ≤ 1 / 2 ^ j) :
    q ≤ 2 ^ d := by
  rw [inv_two_pow_add, mul_left_comm] at h
  have h0 : (1 : ℝ≥0∞) / 2 ^ j ≠ 0 := by simp
  have hT : (1 : ℝ≥0∞) / 2 ^ j ≠ ⊤ := by simp
  have h1 : (q : ℝ≥0∞) * (1 / 2 ^ d) ≤ 1 :=
    (ENNReal.mul_le_mul_iff_right h0 hT).1 (h.trans_eq (mul_one _).symm)
  rw [mul_one_div, ENNReal.div_le_iff (by positivity) (by simp), one_mul] at h1
  exact_mod_cast h1

end BonsaiProof.Numerics.IcmEvents
