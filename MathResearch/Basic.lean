/-
Copyright (c) 2026 Nguyen Ngoc Kiet, Nguyen Quang Quy, Pham Ba Duc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nguyen Ngoc Kiet, Nguyen Quang Quy, Pham Ba Duc
-/
import Mathlib.Tactic

/-!
# Hình thức hóa Thuật toán Phân rã và Cơ chế Bit Gợi ý (`Basic`)

Mô-đun này cài đặt trên `ℤ` các nguyên thủy chuẩn FIPS 204 từ Mục 3.2
gồm `modsSymZ`, `decomposeParamZ`, `makeHintParamZ`, `useHintParamZ`, và chứng minh hoàn chỉnh
năm kết quả nền tảng hoàn toàn từ các tiên đề chuẩn của Lean 4:
1. `useHintParamZ_uniqueness` (`lem:hint-uniqueness`): Tính duy nhất của bit gợi ý.
2. `useHintParamZ_distance_bound` (`lem:usehint-distance-bound`): Cận khoảng cách `≤ γ₂` khi
   `h = false` và `≤ 2γ₂ + 1` khi `h = true` (nền tảng của `lem:dilisim-stmsis-extract` và `thm:dilithium-sefcma`).
3. `makeHintParamZ_correct` & `makeHintParamZ_correct_mod` (`lem:makehint-usehint-correctness`):
   Tính đúng đắn khôi phục phần bit cao qua cả miền trong lẫn miền cuốn biên `q - 1 ↔ 0`
   (cho cả đại diện nguyên `|z| ≤ γ₂` lẫn lớp đồng dư bất kỳ thỏa `|modsSymZ z q| ≤ γ₂`).
4. `highBitsParamZ_invariance` & `highBitsParamZ_invariance_mod` (`lem:highbits-invariance`):
   Tính bất biến của phần bit cao khi cộng nhiễu nhỏ `‖s‖_∞ ≤ β` dưới điều kiện `|LowBits_q(r, 2γ₂)| < γ₂ - β`.
5. `makeHintParamZ_exact_iff` & `bdl24_exceed_gamma2_witness` (`prop:bdl24-exact-hint`):
   Điều kiện cần và đủ để khôi phục chính xác phần bit cao bằng bit gợi ý cho mọi `r, z ∈ ℤ`.
-/

namespace MathResearch.Dilithium

/-- Phép lấy thặng dư đối xứng `r mod± M` theo quy ước chuẩn FIPS 204:
    trả về đại diện trong `(-M/2, M/2]` khi `M` chẵn và `[-(M-1)/2, (M-1)/2]` khi `M` lẻ. -/
def modsSymZ (r M : ℤ) : ℤ :=
  let rem := r % M
  if M / 2 < rem then rem - M else rem

/-- Thủ tục `Decompose_q(r, 2γ₂)` chuẩn FIPS 204 cho `q = 2 * γ₂ * m + 1` và `α = 2 * γ₂`,
    gộp miền cuốn biên `r_plus - r_0 = q - 1` về ngăn `r_1 = 0`. -/
def decomposeParamZ (γ₂ m r : ℤ) : ℤ × ℤ :=
  let q := 2 * γ₂ * m + 1
  let α := 2 * γ₂
  let rplus := r % q
  let r0 := modsSymZ rplus α
  if rplus - r0 = q - 1 then (0, r0 - 1) else ((rplus - r0) / α, r0)

/-- Thủ tục `MakeHint_q(z, r, 2γ₂)` trả về `true` (`1`) khi phần bit cao thay đổi. -/
def makeHintParamZ (γ₂ m z r : ℤ) : Bool :=
  decide ((decomposeParamZ γ₂ m (r + z)).1 ≠ (decomposeParamZ γ₂ m r).1)

/-- Thủ tục `UseHint_q(h, r, 2γ₂)` khôi phục phần bit cao theo mô-đun `m = (q - 1) / (2γ₂)`. -/
def useHintParamZ (γ₂ m : ℤ) (h : Bool) (r : ℤ) : ℤ :=
  let p := decomposeParamZ γ₂ m r
  if !h then p.1
  else if 0 < p.2 then (p.1 + 1) % m
  else (p.1 - 1) % m

/-- Bổ đề phụ: nếu `1 ≤ q` và `|q * k| < q` trên `ℤ` thì `k = 0`. -/
lemma int_eq_zero_of_abs_mul_lt {q k : ℤ} (hq : 1 ≤ q)
    (h1 : -q < q * k) (h2 : q * k < q) : k = 0 := by
  by_contra hk
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hle : k ≤ -1 := by omega
    have hm : q * k ≤ q * (-1) := mul_le_mul_of_nonneg_left hle (by omega)
    linarith
  · have hge : 1 ≤ k := by omega
    have hm : q * 1 ≤ q * k := mul_le_mul_of_nonneg_left hge (by omega)
    linarith

/-- Bổ đề phụ: `(-1) % m = m - 1` với mọi `2 ≤ m` trên `ℤ`. -/
lemma neg_one_emod_of_ge_two {m : ℤ} (hm : 2 ≤ m) : (-1 : ℤ) % m = m - 1 := by
  have h1 : (-1 : ℤ) = (m - 1) + m * (-1) := by ring
  rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Đặc tả đại số của `modsSymZ` cho cả mô-đun chẵn `2γ₂` lẫn mô-đun lẻ `2K + 1`. -/
lemma modsSymZ_spec (r M : ℤ) (hM : 1 ≤ M) :
    M ∣ (r - modsSymZ r M) ∧
    (M % 2 = 0 → -(M / 2) < modsSymZ r M ∧ modsSymZ r M ≤ M / 2) ∧
    (M % 2 = 1 → -(M / 2) ≤ modsSymZ r M ∧ modsSymZ r M ≤ M / 2) := by
  have hrem0 : 0 ≤ r % M := Int.emod_nonneg r (by omega)
  have hrem1 : r % M < M := Int.emod_lt_of_pos r (by omega)
  have hdiv := Int.emod_add_mul_ediv r M
  unfold modsSymZ
  dsimp only
  split_ifs with h
  · refine ⟨⟨r / M + 1, by linarith⟩, ?_, ?_⟩ <;> intro hpar <;> omega
  · refine ⟨⟨r / M, by linarith⟩, ?_, ?_⟩ <;> intro hpar <;> omega

/-- Tính duy nhất của thặng dư đối xứng modulo `q = 2γ₂m + 1` trên đoạn `[-γ₂m, γ₂m]`. -/
lemma modsSymZ_q_eq (γ₂ m x δ : ℤ) (hγ : 1 ≤ γ₂) (hm : 1 ≤ m)
    (hdvd : (2 * γ₂ * m + 1) ∣ (x - δ)) (hlo : -(γ₂ * m) ≤ δ) (hhi : δ ≤ γ₂ * m) :
    modsSymZ x (2 * γ₂ * m + 1) = δ := by
  have hgm : 1 ≤ γ₂ * m := by
    have := mul_le_mul hγ hm (by omega) (by omega)
    linarith
  have hq : 1 ≤ 2 * γ₂ * m + 1 := by linarith
  have hspec := modsSymZ_spec x (2 * γ₂ * m + 1) hq
  have h2gm : 2 * γ₂ * m + 1 = 2 * (γ₂ * m) + 1 := by ring
  have hpar : (2 * γ₂ * m + 1) % 2 = 1 := by rw [h2gm]; omega
  have hdiv2 : (2 * γ₂ * m + 1) / 2 = γ₂ * m := by rw [h2gm]; omega
  have hb := hspec.2.2 hpar
  rw [hdiv2] at hb
  rcases hspec.1 with ⟨k1, hk1⟩
  rcases hdvd with ⟨k2, hk2⟩
  have hdiff : modsSymZ x (2 * γ₂ * m + 1) - δ = (2 * γ₂ * m + 1) * (k2 - k1) := by linarith
  have hk0 : k2 - k1 = 0 :=
    int_eq_zero_of_abs_mul_lt hq (by linarith) (by linarith)
  rw [hk0, mul_zero] at hdiff
  linarith

/-- Đặc tả đầy đủ của `decomposeParamZ`: `(r₁, r₀)` nằm trong `[0, m-1] × [-γ₂, γ₂]`,
    giá trị biên `-γ₂` chỉ xuất hiện tại `r₁ = 0`, và `r ≡ 2γ₂ r₁ + r₀ (mod q)`. -/
lemma decomposeParamZ_spec (γ₂ m r : ℤ) (hγ : 1 ≤ γ₂) (hm : 2 ≤ m) :
    0 ≤ (decomposeParamZ γ₂ m r).1 ∧ (decomposeParamZ γ₂ m r).1 < m ∧
    -γ₂ ≤ (decomposeParamZ γ₂ m r).2 ∧ (decomposeParamZ γ₂ m r).2 ≤ γ₂ ∧
    ((decomposeParamZ γ₂ m r).2 = -γ₂ → (decomposeParamZ γ₂ m r).1 = 0) ∧
    (2 * γ₂ * m + 1) ∣
      (r - (2 * γ₂ * (decomposeParamZ γ₂ m r).1 + (decomposeParamZ γ₂ m r).2)) := by
  have hgm : 2 ≤ γ₂ * m := by
    have := mul_le_mul hγ hm (by omega) (by omega)
    linarith
  have hq_pos : 0 < 2 * γ₂ * m + 1 := by linarith
  have hrp0 : 0 ≤ r % (2 * γ₂ * m + 1) := Int.emod_nonneg r (by linarith)
  have hrp1 : r % (2 * γ₂ * m + 1) < 2 * γ₂ * m + 1 := Int.emod_lt_of_pos r hq_pos
  have hrdiv := Int.emod_add_mul_ediv r (2 * γ₂ * m + 1)
  have hα : 1 ≤ 2 * γ₂ := by omega
  have hs := modsSymZ_spec (r % (2 * γ₂ * m + 1)) (2 * γ₂) hα
  have hα_even : (2 * γ₂) % 2 = 0 := by omega
  have hα_half : (2 * γ₂) / 2 = γ₂ := by omega
  have hs_bd := hs.2.1 hα_even
  rw [hα_half] at hs_bd
  rcases hs.1 with ⟨k, hk⟩
  unfold decomposeParamZ
  dsimp only
  split_ifs with hwrap
  · refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    · intro _; rfl
    · refine ⟨r / (2 * γ₂ * m + 1) + 1, ?_⟩
      linarith
  · have hkm_le : k ≤ m := by
      by_contra hgt
      have hge : m + 1 ≤ k := by omega
      have hmul : (2 * γ₂) * (m + 1) ≤ (2 * γ₂) * k :=
        mul_le_mul_of_nonneg_left hge (by omega)
      linarith
    have hk_ne_m : k ≠ m := by
      intro hkm
      apply hwrap
      rw [hk, hkm]
      ring
    have hk_lt_m : k < m := lt_of_le_of_ne hkm_le hk_ne_m
    have hk_nonneg : 0 ≤ k := by
      by_contra hlt
      have hle : k ≤ -1 := by omega
      have hmul : (2 * γ₂) * k ≤ (2 * γ₂) * (-1) :=
        mul_le_mul_of_nonneg_left hle (by omega)
      linarith
    have hquot : (r % (2 * γ₂ * m + 1) - modsSymZ (r % (2 * γ₂ * m + 1)) (2 * γ₂)) /
        (2 * γ₂) = k := by
      rw [hk, mul_comm (2 * γ₂) k, Int.mul_ediv_cancel k (by omega)]
    rw [hquot]
    refine ⟨hk_nonneg, hk_lt_m, by omega, by omega, ?_, ?_⟩
    · intro hmin
      omega
    · refine ⟨r / (2 * γ₂ * m + 1), ?_⟩
      linarith

/-- Tính duy nhất của cặp phân rã `(u₁, u₀)` thỏa mãn đặc tả `Decompose_q`. -/
lemma decomposeParamZ_unique {γ₂ m x u1 u0 : ℤ} (hγ : 1 ≤ γ₂) (hm : 2 ≤ m)
    (hu1_lo : 0 ≤ u1) (hu1_hi : u1 < m)
    (hu0_lo : -γ₂ ≤ u0) (hu0_hi : u0 ≤ γ₂)
    (hu_edge : u0 = -γ₂ → u1 = 0)
    (hdvd : (2 * γ₂ * m + 1) ∣ (x - (2 * γ₂ * u1 + u0))) :
    decomposeParamZ γ₂ m x = (u1, u0) := by
  have hgm : 2 ≤ γ₂ * m := by
    have := mul_le_mul hγ hm (by omega) (by omega)
    linarith
  have hq : 1 ≤ 2 * γ₂ * m + 1 := by linarith
  have hsp := decomposeParamZ_spec γ₂ m x hγ hm
  rcases hp : decomposeParamZ γ₂ m x with ⟨v1, v0⟩
  rw [hp] at hsp
  dsimp only at hsp
  rcases hsp with ⟨hv1_lo, hv1_hi, hv0_lo, hv0_hi, hv_edge, hvdvd⟩
  rcases hdvd with ⟨k1, hk1⟩
  rcases hvdvd with ⟨k2, hk2⟩
  have hu_min : -γ₂ ≤ 2 * γ₂ * u1 + u0 := by
    have : 0 ≤ (2 * γ₂) * u1 := mul_nonneg (by omega) hu1_lo
    linarith
  have hu_max : 2 * γ₂ * u1 + u0 ≤ 2 * γ₂ * m - γ₂ := by
    have : (2 * γ₂) * u1 ≤ (2 * γ₂) * (m - 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  have hv_min : -γ₂ ≤ 2 * γ₂ * v1 + v0 := by
    have : 0 ≤ (2 * γ₂) * v1 := mul_nonneg (by omega) hv1_lo
    linarith
  have hv_max : 2 * γ₂ * v1 + v0 ≤ 2 * γ₂ * m - γ₂ := by
    have : (2 * γ₂) * v1 ≤ (2 * γ₂) * (m - 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  have hdiff : (2 * γ₂ * v1 + v0) - (2 * γ₂ * u1 + u0) = (2 * γ₂ * m + 1) * (k1 - k2) := by
    linarith
  have hk0 : k1 - k2 = 0 :=
    int_eq_zero_of_abs_mul_lt hq (by linarith) (by linarith)
  rw [hk0, mul_zero] at hdiff
  have heq_lin : 2 * γ₂ * v1 + v0 = 2 * γ₂ * u1 + u0 := by linarith
  have hv1_eq : v1 = u1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hu1_pos : 1 ≤ u1 := by omega
      have hu0_strict : -γ₂ + 1 ≤ u0 := by
        by_contra hc
        have : u0 = -γ₂ := by omega
        have := hu_edge this
        omega
      have hmul : (2 * γ₂) * 1 ≤ (2 * γ₂) * (u1 - v1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
    · have hv1_pos : 1 ≤ v1 := by omega
      have hv0_strict : -γ₂ + 1 ≤ v0 := by
        by_contra hc
        have : v0 = -γ₂ := by omega
        have := hv_edge this
        omega
      have hmul : (2 * γ₂) * 1 ≤ (2 * γ₂) * (v1 - u1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
  have hv0_eq : v0 = u0 := by
    rw [hv1_eq] at heq_lin
    linarith
  exact Prod.ext hv1_eq hv0_eq

/-- Hình thức hóa Bổ đề `lem:hint-uniqueness` (`Supporting_Algorithms.tex`):
    Với `γ₂ ≥ 1, m ≥ 2`, ánh xạ `h ↦ UseHint_q(h, r, 2γ₂)` là đơn ánh theo `h`. -/
theorem useHintParamZ_uniqueness (γ₂ m r : ℤ) (h h' : Bool)
    (hγ : 1 ≤ γ₂) (hm : 2 ≤ m)
    (heq : useHintParamZ γ₂ m h r = useHintParamZ γ₂ m h' r) : h = h' := by
  have hsp := decomposeParamZ_spec γ₂ m r hγ hm
  rcases hp : decomposeParamZ γ₂ m r with ⟨r1, r0⟩
  rw [hp] at hsp
  dsimp only at hsp
  rcases hsp with ⟨hr1_lo, hr1_hi, _, _, _, _⟩
  have hplus_ne : (r1 + 1) % m ≠ r1 := by
    by_cases htop : r1 + 1 = m
    · rw [htop, Int.emod_self]
      omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  have hminus_ne : (r1 - 1) % m ≠ r1 := by
    by_cases hbot : r1 = 0
    · rw [hbot, zero_sub, neg_one_emod_of_ge_two hm]
      omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  cases h <;> cases h'
  · rfl
  · exfalso
    unfold useHintParamZ at heq
    rw [hp] at heq
    simp only [Bool.not_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at heq
    split_ifs at heq with hr0
    · exact hplus_ne heq.symm
    · exact hminus_ne heq.symm
  · exfalso
    unfold useHintParamZ at heq
    rw [hp] at heq
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at heq
    split_ifs at heq with hr0
    · exact hplus_ne heq
    · exact hminus_ne heq
  · rfl

/-- Hình thức hóa Bổ đề `lem:usehint-distance-bound` (`Supporting_Algorithms.tex`):
    Khoảng cách đối xứng modulo `q = 2γ₂m + 1` từ `r` đến `2γ₂ · UseHint_q(h, r, 2γ₂)`
    bị chặn bởi `γ₂` khi `h = false` và bởi `2γ₂ + 1` khi `h = true`. -/
theorem useHintParamZ_distance_bound (γ₂ m r : ℤ) (h : Bool)
    (hγ : 1 ≤ γ₂) (hm : 2 ≤ m) :
    let q := 2 * γ₂ * m + 1
    let v1 := useHintParamZ γ₂ m h r
    let dist := |modsSymZ (r - 2 * γ₂ * v1) q|
    (h = false → dist ≤ γ₂) ∧ (h = true → dist ≤ 2 * γ₂ + 1) := by
  have hgm : 2 * γ₂ ≤ γ₂ * m := by
    have := mul_le_mul_of_nonneg_left hm (by omega : 0 ≤ γ₂)
    linarith
  have hsp := decomposeParamZ_spec γ₂ m r hγ hm
  rcases hp : decomposeParamZ γ₂ m r with ⟨r1, r0⟩
  rw [hp] at hsp
  dsimp only at hsp
  rcases hsp with ⟨hr1_lo, hr1_hi, hr0_lo, hr0_hi, _, hdvd⟩
  rcases hdvd with ⟨k, hk⟩
  refine ⟨?_, ?_⟩
  · intro hh
    subst hh
    have hv1 : useHintParamZ γ₂ m false r = r1 := by
      unfold useHintParamZ
      rw [hp]
      simp
    rw [hv1]
    have hmod : modsSymZ (r - 2 * γ₂ * r1) (2 * γ₂ * m + 1) = r0 :=
      modsSymZ_q_eq γ₂ m (r - 2 * γ₂ * r1) r0 hγ (by omega) ⟨k, by linarith⟩
        (by linarith) (by linarith)
    rw [hmod]
    exact abs_le.mpr ⟨hr0_lo, hr0_hi⟩
  · intro hh
    subst hh
    by_cases hm2 : m = 2
    · subst hm2
      have hms := modsSymZ_spec (r - 2 * γ₂ * useHintParamZ γ₂ 2 true r) (2 * γ₂ * 2 + 1)
        (by omega)
      have hb := hms.2.2 (by omega)
      have hdiv : (2 * γ₂ * 2 + 1) / 2 = 2 * γ₂ := by omega
      rw [hdiv] at hb
      exact abs_le.mpr ⟨by omega, by omega⟩
    · have hm3 : 3 ≤ m := by omega
      have hgm3 : 2 * γ₂ + 1 ≤ γ₂ * m := by
        have : γ₂ * 3 ≤ γ₂ * m := mul_le_mul_of_nonneg_left hm3 (by omega)
        linarith
      have hv_def : useHintParamZ γ₂ m true r =
          (if 0 < r0 then (r1 + 1) % m else (r1 - 1) % m) := by
        unfold useHintParamZ
        rw [hp]
        simp
      rw [hv_def]
      split_ifs with hr0_pos
      · by_cases htop : r1 + 1 = m
        · rw [htop, Int.emod_self, mul_zero, sub_zero]
          have hr1_eq : r1 = m - 1 := by omega
          have hmod : modsSymZ r (2 * γ₂ * m + 1) = r0 - 2 * γ₂ - 1 :=
            modsSymZ_q_eq γ₂ m r (r0 - 2 * γ₂ - 1) hγ (by omega)
              ⟨k + 1, by rw [hr1_eq] at hk; linarith⟩ (by linarith) (by linarith)
          rw [hmod]
          exact abs_le.mpr ⟨by omega, by omega⟩
        · rw [Int.emod_eq_of_lt (by omega) (by omega)]
          have hmod : modsSymZ (r - 2 * γ₂ * (r1 + 1)) (2 * γ₂ * m + 1) = r0 - 2 * γ₂ :=
            modsSymZ_q_eq γ₂ m (r - 2 * γ₂ * (r1 + 1)) (r0 - 2 * γ₂) hγ (by omega)
              ⟨k, by linarith⟩ (by linarith) (by linarith)
          rw [hmod]
          exact abs_le.mpr ⟨by omega, by omega⟩
      · by_cases hbot : r1 = 0
        · rw [hbot, zero_sub, neg_one_emod_of_ge_two hm]
          have hmod : modsSymZ (r - 2 * γ₂ * (m - 1)) (2 * γ₂ * m + 1) = r0 + 2 * γ₂ + 1 :=
            modsSymZ_q_eq γ₂ m (r - 2 * γ₂ * (m - 1)) (r0 + 2 * γ₂ + 1) hγ (by omega)
              ⟨k - 1, by rw [hbot] at hk; linarith⟩ (by linarith) (by linarith)
          rw [hmod]
          exact abs_le.mpr ⟨by omega, by omega⟩
        · rw [Int.emod_eq_of_lt (by omega) (by omega)]
          have hmod : modsSymZ (r - 2 * γ₂ * (r1 - 1)) (2 * γ₂ * m + 1) = r0 + 2 * γ₂ :=
            modsSymZ_q_eq γ₂ m (r - 2 * γ₂ * (r1 - 1)) (r0 + 2 * γ₂) hγ (by omega)
              ⟨k, by linarith⟩ (by linarith) (by linarith)
          rw [hmod]
          exact abs_le.mpr ⟨by omega, by omega⟩

/-- Hình thức hóa Bổ đề `lem:makehint-usehint-correctness` (`Supporting_Algorithms.tex`):
    Với mọi `|z| ≤ γ₂`, `UseHint_q(MakeHint_q(z, r, 2γ₂), r, 2γ₂) = HighBits_q(r + z, 2γ₂)`. -/
theorem makeHintParamZ_correct (γ₂ m z r : ℤ)
    (hγ : 1 ≤ γ₂) (hm : 2 ≤ m) (hz : |z| ≤ γ₂) :
    useHintParamZ γ₂ m (makeHintParamZ γ₂ m z r) r =
      (decomposeParamZ γ₂ m (r + z)).1 := by
  have hz_bd := abs_le.mp hz
  have hsp := decomposeParamZ_spec γ₂ m r hγ hm
  rcases hp : decomposeParamZ γ₂ m r with ⟨r1, r0⟩
  rw [hp] at hsp
  dsimp only at hsp
  rcases hsp with ⟨hr1_lo, hr1_hi, hr0_lo, hr0_hi, hr_edge, hdvd⟩
  rcases hdvd with ⟨k, hk⟩
  have hv1_cases :
      (0 < r0 → (decomposeParamZ γ₂ m (r + z)).1 = r1 ∨
        (decomposeParamZ γ₂ m (r + z)).1 = (r1 + 1) % m) ∧
      (r0 ≤ 0 → (decomposeParamZ γ₂ m (r + z)).1 = r1 ∨
        (decomposeParamZ γ₂ m (r + z)).1 = (r1 - 1) % m) := by
    refine ⟨?_, ?_⟩
    · intro hr0_pos
      by_cases hsum : r0 + z ≤ γ₂
      · left
        have heq := decomposeParamZ_unique (x := r + z) (u1 := r1) (u0 := r0 + z)
          hγ hm hr1_lo hr1_hi (by omega) hsum (by omega) ⟨k, by linarith⟩
        rw [heq]
      · right
        by_cases htop : r1 + 1 = m
        · rw [htop, Int.emod_self]
          have hr1_eq : r1 = m - 1 := by omega
          have heq := decomposeParamZ_unique (x := r + z) (u1 := 0)
            (u0 := r0 + z - 2 * γ₂ - 1) hγ hm (by omega) (by omega)
            (by omega) (by omega) (fun _ => rfl) ⟨k + 1, by rw [hr1_eq] at hk; linarith⟩
          rw [heq]
        · rw [Int.emod_eq_of_lt (by omega) (by omega)]
          have heq := decomposeParamZ_unique (x := r + z) (u1 := r1 + 1)
            (u0 := r0 + z - 2 * γ₂) hγ hm (by omega) (by omega)
            (by omega) (by omega) (by omega) ⟨k, by linarith⟩
          rw [heq]
    · intro hr0_nonpos
      by_cases hstay : -γ₂ < r0 + z ∨ (r1 = 0 ∧ r0 + z = -γ₂)
      · left
        have hedge' : r0 + z = -γ₂ → r1 = 0 := by
          intro hmin
          rcases hstay with hgt | ⟨h0, _⟩
          · omega
          · exact h0
        have hlo' : -γ₂ ≤ r0 + z := by
          rcases hstay with hgt | ⟨_, heq⟩ <;> omega
        have heq := decomposeParamZ_unique (x := r + z) (u1 := r1) (u0 := r0 + z)
          hγ hm hr1_lo hr1_hi hlo' (by omega) hedge' ⟨k, by linarith⟩
        rw [heq]
      · right
        by_cases hbot : r1 = 0
        · rw [hbot, zero_sub, neg_one_emod_of_ge_two hm]
          have heq := decomposeParamZ_unique (x := r + z) (u1 := m - 1)
            (u0 := r0 + z + 2 * γ₂ + 1) hγ hm (by omega) (by omega)
            (by omega) (by omega) (by omega) ⟨k - 1, by rw [hbot] at hk; linarith⟩
          rw [heq]
        · rw [Int.emod_eq_of_lt (by omega) (by omega)]
          have hr0_gt : -γ₂ < r0 := by
            by_contra hc
            have : r0 = -γ₂ := by omega
            exact hbot (hr_edge this)
          have heq := decomposeParamZ_unique (x := r + z) (u1 := r1 - 1)
            (u0 := r0 + z + 2 * γ₂) hγ hm (by omega) (by omega)
            (by omega) (by omega) (by omega) ⟨k, by linarith⟩
          rw [heq]
  unfold makeHintParamZ useHintParamZ
  rw [hp]
  dsimp only
  by_cases hne : (decomposeParamZ γ₂ m (r + z)).1 = r1
  · simp [hne]
  · simp only [ne_eq, hne, not_false_eq_true, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs with hr0_pos
    · rcases hv1_cases.1 hr0_pos with h1 | h2
      · exact absurd h1 hne
      · exact h2.symm
    · rcases hv1_cases.2 (by omega) with h1 | h2
      · exact absurd h1 hne
      · exact h2.symm

/-- Tính bất biến theo lớp đồng dư modulo `q = 2γ₂m + 1` của `decomposeParamZ`. -/
lemma decomposeParamZ_congr_mod {γ₂ m x y : ℤ}
    (h : x % (2 * γ₂ * m + 1) = y % (2 * γ₂ * m + 1)) :
    decomposeParamZ γ₂ m x = decomposeParamZ γ₂ m y := by
  unfold decomposeParamZ
  dsimp only
  rw [h]

/-- Dạng đồng dư modulo `q = 2γ₂m + 1` của Bổ đề `lem:makehint-usehint-correctness` (Mục 3.2):
    với mọi `r, z ∈ ℤ` thỏa mãn
    `‖z‖_∞ = |modsSymZ z q| ≤ γ₂`, `UseHint_q(MakeHint_q(z, r, 2γ₂), r, 2γ₂) = HighBits_q(r + z, 2γ₂)`. -/
theorem makeHintParamZ_correct_mod (γ₂ m z r : ℤ)
    (hγ : 1 ≤ γ₂) (hm : 2 ≤ m)
    (hz : |modsSymZ z (2 * γ₂ * m + 1)| ≤ γ₂) :
    useHintParamZ γ₂ m (makeHintParamZ γ₂ m z r) r =
      (decomposeParamZ γ₂ m (r + z)).1 := by
  set q := 2 * γ₂ * m + 1
  set z' := modsSymZ z q
  have hgm : 2 ≤ γ₂ * m := by
    have := mul_le_mul hγ hm (by omega) (by omega)
    linarith
  have hq : 1 ≤ q := by dsimp [q]; linarith
  rcases (modsSymZ_spec z q hq).1 with ⟨k, hk⟩
  have hmod : (r + z) % q = (r + z') % q := by
    have hrz : r + z = (r + z') + q * k := by dsimp [z']; linarith
    rw [hrz, Int.add_mul_emod_self_left]
  have hdec : decomposeParamZ γ₂ m (r + z) = decomposeParamZ γ₂ m (r + z') :=
    decomposeParamZ_congr_mod hmod
  have hhint : makeHintParamZ γ₂ m z r = makeHintParamZ γ₂ m z' r := by
    unfold makeHintParamZ
    rw [hdec]
  rw [hhint, hdec]
  exact makeHintParamZ_correct γ₂ m z' r hγ hm hz

/-- Hình thức hóa Bổ đề `lem:highbits-invariance` (Mục 3.2):
    Khi `|s| ≤ β` và `|LowBits_q(r, 2γ₂)| < γ₂ - β`, phép cộng `r + s` bảo toàn phần bit cao
    `HighBits_q(r + s, 2γ₂) = HighBits_q(r, 2γ₂)`. -/
theorem highBitsParamZ_invariance (γ₂ m r s β : ℤ)
    (hγ : 1 ≤ γ₂) (hm : 2 ≤ m)
    (hs : |s| ≤ β) (hr0 : |(decomposeParamZ γ₂ m r).2| < γ₂ - β) :
    (decomposeParamZ γ₂ m (r + s)).1 = (decomposeParamZ γ₂ m r).1 := by
  have hs_bd := abs_le.mp hs
  have hr0_bd := abs_lt.mp hr0
  have hsp := decomposeParamZ_spec γ₂ m r hγ hm
  rcases hp : decomposeParamZ γ₂ m r with ⟨r1, r0⟩
  rw [hp] at hsp hr0_bd
  dsimp only at hsp hr0_bd ⊢
  rcases hsp with ⟨hr1_lo, hr1_hi, _, _, _, ⟨k, hk⟩⟩
  have heq := decomposeParamZ_unique (x := r + s) (u1 := r1) (u0 := r0 + s)
    hγ hm hr1_lo hr1_hi (by omega) (by omega) (by omega) ⟨k, by linarith⟩
  rw [heq]

/-- Dạng đồng dư modulo `q = 2γ₂m + 1` của Bổ đề `lem:highbits-invariance`:
    Nếu `‖s‖_∞ = |modsSymZ s q| ≤ β` và `|LowBits_q(r, 2γ₂)| < γ₂ - β` thì
    `HighBits_q(r + s, 2γ₂) = HighBits_q(r, 2γ₂)`. -/
theorem highBitsParamZ_invariance_mod (γ₂ m r s β : ℤ)
    (hγ : 1 ≤ γ₂) (hm : 2 ≤ m)
    (hs : |modsSymZ s (2 * γ₂ * m + 1)| ≤ β)
    (hr0 : |(decomposeParamZ γ₂ m r).2| < γ₂ - β) :
    (decomposeParamZ γ₂ m (r + s)).1 = (decomposeParamZ γ₂ m r).1 := by
  have hgm : 2 ≤ γ₂ * m := by
    have := mul_le_mul hγ hm (by omega) (by omega)
    linarith
  have hs_bd := abs_le.mp hs
  have hr0_bd := abs_lt.mp hr0
  have hsp := decomposeParamZ_spec γ₂ m r hγ hm
  have hms := (modsSymZ_spec s (2 * γ₂ * m + 1) (by linarith)).1
  rcases hp : decomposeParamZ γ₂ m r with ⟨r1, r0⟩
  rw [hp] at hsp hr0_bd
  dsimp only at hsp hr0_bd ⊢
  rcases hsp with ⟨hr1_lo, hr1_hi, _, _, _, ⟨k1, hk1⟩⟩
  rcases hms with ⟨k2, hk2⟩
  have heq := decomposeParamZ_unique (x := r + s) (u1 := r1)
    (u0 := r0 + modsSymZ s (2 * γ₂ * m + 1))
    hγ hm hr1_lo hr1_hi (by omega) (by omega) (by omega) ⟨k1 + k2, by linarith⟩
  rw [heq]

/-- Hình thức hóa Mệnh đề `prop:bdl24-exact-hint` (Mục 3.2):
    Điều kiện cần và đủ để `UseHint_q(MakeHint_q(z, r, 2γ₂), r, 2γ₂) = HighBits_q(r + z, 2γ₂)`
    với mọi `r, z ∈ ℤ`, cùng tính phân biệt hai ngăn lân cận `(r₁ + 1) % m ≠ (r₁ - 1) % m` khi `m ≥ 3`. -/
theorem makeHintParamZ_exact_iff (γ₂ m z r : ℤ) :
    let p := decomposeParamZ γ₂ m r
    let v1 := (decomposeParamZ γ₂ m (r + z)).1
    (useHintParamZ γ₂ m (makeHintParamZ γ₂ m z r) r = v1 ↔
      if 0 < p.2 then (v1 = p.1 ∨ v1 = (p.1 + 1) % m)
      else (v1 = p.1 ∨ v1 = (p.1 - 1) % m)) ∧
    (1 ≤ γ₂ → 3 ≤ m → (p.1 + 1) % m ≠ (p.1 - 1) % m) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold makeHintParamZ useHintParamZ
    rcases hp : decomposeParamZ γ₂ m r with ⟨r1, r0⟩
    dsimp only
    by_cases hv : (decomposeParamZ γ₂ m (r + z)).1 = r1
    · simp [hv]
    · simp only [ne_eq, hv, not_false_eq_true, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, false_or]
      split_ifs with hr0 <;> exact eq_comm
  · intro hγ hm3
    have hsp := decomposeParamZ_spec γ₂ m r hγ (by omega)
    rcases hp : decomposeParamZ γ₂ m r with ⟨r1, r0⟩
    rw [hp] at hsp
    dsimp only at hsp ⊢
    rcases hsp with ⟨hr1_lo, hr1_hi, _, _, _, _⟩
    by_cases h0 : r1 = 0
    · rw [h0, zero_add, zero_sub, Int.emod_eq_of_lt (by omega) (by omega),
          neg_one_emod_of_ge_two (by omega)]
      omega
    · by_cases htop : r1 + 1 = m
      · rw [htop, Int.emod_self, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      · rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
        omega

/-- Chứng nhân cụ thể của Mệnh đề `prop:bdl24-exact-hint` trên `Z_29` (`γ₂ = 2, m = 7, α = 4`):
    tại `r = 10, z = 3 > γ₂ = 2`, gợi ý vẫn khôi phục chính xác phần bit cao `v₁ = 3`. -/
theorem bdl24_exceed_gamma2_witness :
    2 * 2 * 7 + 1 = 29 ∧ (2 : ℤ) < |(3 : ℤ)| ∧
    useHintParamZ 2 7 (makeHintParamZ 2 7 3 10) 10 = (decomposeParamZ 2 7 (10 + 3)).1 := by
  decide

end MathResearch.Dilithium
