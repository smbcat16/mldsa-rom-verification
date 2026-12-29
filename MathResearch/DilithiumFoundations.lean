/-
Copyright (c) 2026 Nguyen Ngoc Kiet, Nguyen Quang Quy, Pham Ba Duc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nguyen Ngoc Kiet, Nguyen Quang Quy, Pham Ba Duc
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import MathResearch.Basic

/-!
# Nền tảng Hình thức hóa Toán học cho ML-DSA / Dilithium (`DilithiumFoundations`)

Mô-đun cơ sở chứng minh hoàn chỉnh bằng máy (Lean 4 + Mathlib4) các bổ đề số học,
đồng nhất thức Montgomery--Solinas (`lem:montgomery-qinv-identity`), định lý nguyên tố Lucas
trên `ZMod q` cho toàn bộ 11 mô-đun đại diện trong Bảng `tab:solinas-ntt-census` (bao gồm
`q₂₃ = 8380417`), cận chuẩn tích vô hướng, các bổ đề tổ hợp phụ trợ và căn nguyên thủy bậc `1024`
phục vụ `NTT_512`.
-/

namespace MathResearch.Dilithium

/-! ## 1. Mô-đun `q₂₃` và Nghịch đảo Montgomery (`lem:montgomery-qinv-identity`) -/

/-- Mô-đun nguyên tố chuẩn của ML-DSA (FIPS 204): `q = 2^23 - 2^13 + 1 = 8380417`. -/
def q23 : ℕ := 8380417

/-- Đẳng thức biểu diễn Solinas `q₂₃ = 2^23 - 2^13 + 1` và phân tích `q₂₃ - 1`. -/
theorem q23_solinas_form :
    q23 = 2 ^ 23 - 2 ^ 13 + 1 ∧ q23 - 1 = 2 ^ 13 * 3 * 11 * 31 := by
  unfold q23
  norm_num

/-- Kiểm chứng hằng số nghịch đảo Montgomery 32-bit `58728449` và căn `ζ = 1753`. -/
theorem q23_montgomery_and_zeta512 :
    (q23 * 58728449) % (2 ^ 32) = 1 ∧ (1753 ^ 256) % q23 = q23 - 1 := by
  unfold q23
  decide

/-- Hình thức hóa Bổ đề `lem:montgomery-qinv-identity` (Mục 8.1, dạng ước):
    Nếu `2^16 ∣ (q - 1)` thì `2^32 ∣ (1 - q * (2 - q))`. -/
theorem montgomery_qinv_two_sub_q (q : ℤ) (hq : (2 ^ 16 : ℤ) ∣ (q - 1)) :
    (2 ^ 32 : ℤ) ∣ (1 - q * (2 - q)) := by
  rcases hq with ⟨m, hm⟩
  refine ⟨m ^ 2, ?_⟩
  have hsq : 1 - q * (2 - q) = (q - 1) ^ 2 := by ring
  rw [hsq, hm]
  ring

/-- Hình thức hóa Bổ đề `lem:montgomery-qinv-identity` (dạng đồng dư trên `ℤ`):
    Nếu `2^16 ∣ (q - 1)` trên `ℤ` thì `(q * (2 - q)) % (2^32) = 1`. -/
theorem montgomery_qinv_mod_two_pow_32 (q : ℤ) (hq : (2 ^ 16 : ℤ) ∣ (q - 1)) :
    (q * (2 - q)) % (2 ^ 32 : ℤ) = 1 := by
  rcases hq with ⟨m, hm⟩
  have hid : q * (2 - q) = 1 + (2 ^ 32 : ℤ) * (-(m ^ 2)) := by
    have hq_eq : q = 1 + (2 ^ 16 : ℤ) * m := by linarith
    rw [hq_eq]
    ring
  rw [hid, Int.add_mul_emod_self_left]
  norm_num

/-- Kiểm chứng số học cụ thể cho Ví dụ `ex:lucas-solinas-verify` trên `q₂₆ = 67043329`:
    `67043329 * (-67043327) = -4494807829315583` và đồng dư `1 (mod 2^32)`. -/
theorem q26_montgomery_product :
    (67043329 : ℤ) * (-67043327) = -4494807829315583 ∧
    ((67043329 : ℤ) * (-67043327)) % (2 ^ 32 : ℤ) = 1 := by
  norm_num

/-! ## 2. Định lý Nguyên tố Lucas và Chứng nhận 11 Số Nguyên tố Solinas--Crandall (`tab:solinas-ntt-census`) -/

/-- Bổ đề phụ: nếu số nguyên tố `p` chia hết tích `ps.prod` của danh sách toàn các số nguyên tố
    thì `p ∈ ps`. -/
lemma prime_mem_of_dvd_list_prod {p : ℕ} (hp : Nat.Prime p) :
    ∀ {ps : List ℕ}, (∀ x ∈ ps, Nat.Prime x) → p ∣ ps.prod → p ∈ ps
  | [], _, hdvd => by
    rw [List.prod_nil] at hdvd
    exact absurd (Nat.le_of_dvd (by norm_num) hdvd) (not_le_of_gt hp.one_lt)
  | x :: xs, hps, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with hx | hxs
    · have hx_prime : Nat.Prime x := hps x List.mem_cons_self
      rcases (Nat.dvd_prime hx_prime).mp hx with hp1 | hpx
      · exact absurd hp1 hp.ne_one
      · exact List.mem_cons.mpr (Or.inl hpx)
    · have hps_tail : ∀ y ∈ xs, Nat.Prime y :=
        fun y hy => hps y (List.mem_cons_of_mem x hy)
      exact List.mem_cons.mpr (Or.inr (prime_mem_of_dvd_list_prod hp hps_tail hxs))

/-- Định lý nguyên tố Lucas (Tiêu chuẩn nguyên tố Lucas tại Mục 8.1
    và Ví dụ `ex:lucas-solinas-verify`):
    Nếu tồn tại `g ∈ ZMod q` thỏa `g^(q-1) = 1` và `g^((q-1)/p) ≠ 1` với mọi ước nguyên tố `p`
    của `q - 1`, thì `q` là số nguyên tố. -/
theorem lucas_primality (q : ℕ) (hq : 2 ≤ q) (g : ZMod q) (ps : List ℕ)
    (hpow : g ^ (q - 1) = 1)
    (hall : ∀ p ∈ ps, g ^ ((q - 1) / p) ≠ 1)
    (hdvd_imp : ∀ p : ℕ, Nat.Prime p → p ∣ (q - 1) → p ∈ ps) :
    Nat.Prime q := by
  have : NeZero q := ⟨by omega⟩
  have hdvd_ord : orderOf g ∣ (q - 1) := orderOf_dvd_of_pow_eq_one hpow
  have hord_pos : 0 < orderOf g :=
    Nat.pos_of_dvd_of_pos hdvd_ord (by omega)
  have hord_le : orderOf g ≤ q - 1 :=
    Nat.le_of_dvd (by omega) hdvd_ord
  have hord_eq : orderOf g = q - 1 := by
    by_contra hne
    rcases hdvd_ord with ⟨k, hk⟩
    have hk_ge_two : 2 ≤ k := by
      by_cases hk0 : k = 0
      · rw [hk0, mul_zero] at hk
        omega
      · by_cases hk1 : k = 1
        · rw [hk1, mul_one] at hk
          exact absurd hk.symm hne
        · omega
    set p := Nat.minFac k
    have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
    rcases Nat.minFac_dvd k with ⟨m, hm⟩
    have hqm : q - 1 = p * (orderOf g * m) := by
      rw [hk, hm]
      ring
    have hp_dvd : p ∣ (q - 1) := ⟨orderOf g * m, hqm⟩
    have hdiv_p : (q - 1) / p = orderOf g * m := by
      rw [hqm, Nat.mul_div_cancel_left _ hp_prime.pos]
    have hg_one : g ^ ((q - 1) / p) = 1 := by
      rw [hdiv_p, pow_mul, pow_orderOf_eq_one, one_pow]
    exact hall p (hdvd_imp p hp_prime hp_dvd) hg_one
  have hsub21 : q - 2 + 1 = q - 1 := by omega
  let u : (ZMod q)ˣ :=
    { val := g
      inv := g ^ (q - 2)
      val_inv := by rw [← pow_succ', hsub21, hpow]
      inv_val := by rw [← pow_succ, hsub21, hpow] }
  have hu_ord : orderOf u = q - 1 := by
    rw [← orderOf_units (y := u)]
    exact hord_eq
  have hcard_le : q - 1 ≤ Nat.totient q := by
    calc
      q - 1 = orderOf u := hu_ord.symm
      _ ≤ Fintype.card (ZMod q)ˣ := orderOf_le_card_univ
      _ = Nat.totient q := ZMod.card_units_eq_totient q
  have htot_lt : Nat.totient q < q := Nat.totient_lt q (by omega)
  have htot_eq : Nat.totient q = q - 1 := by omega
  exact (Nat.totient_eq_iff_prime (by omega)).mp htot_eq

/-- Dạng chứng nhận hữu hạn của Định lý Lucas: kiểm tra `(q - 1) ∣ ps.prod ^ e` cùng danh sách
    ước nguyên tố `ps` và phần tử sinh `g : ZMod q`. -/
lemma lucas_primality_cert (q : ℕ) (hq : 2 ≤ q) (g : ZMod q) (ps : List ℕ) (e : ℕ)
    (hps_prime : ∀ x ∈ ps, Nat.Prime x)
    (hdvd_prod : (q - 1) ∣ ps.prod ^ e)
    (hpow : g ^ (q - 1) = 1)
    (hall : ∀ p ∈ ps, g ^ ((q - 1) / p) ≠ 1) :
    Nat.Prime q := by
  refine lucas_primality q hq g ps hpow hall ?_
  intro p hp hp_dvd
  have hdvd_pow : p ∣ ps.prod ^ e := dvd_trans hp_dvd hdvd_prod
  exact prime_mem_of_dvd_list_prod hp hps_prime (hp.dvd_of_dvd_pow hdvd_pow)

/-- Chứng minh chính thức tính nguyên tố của mô-đun chuẩn FIPS 204 `q₂₃ = 8380417`. -/
theorem q23_prime : Nat.Prime q23 := by
  unfold q23
  refine lucas_primality_cert 8380417 (by norm_num) (10 : ZMod 8380417) [2, 3, 11, 31] 13
    ?_ (by decide) (by decide) (by decide)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

/-- Chứng minh bằng máy tính nguyên tố của toàn bộ 11 mô-đun đại diện trong Bảng `tab:solinas-ntt-census` (Mục 8.1). -/
theorem solinas11_all_prime :
    Nat.Prime 1769473 ∧
    Nat.Prime 4188161 ∧
    Nat.Prime 8380417 ∧
    Nat.Prime 8257537 ∧
    Nat.Prime 8383489 ∧
    Nat.Prime 16760833 ∧
    Nat.Prime 28311553 ∧
    Nat.Prime 33550337 ∧
    Nat.Prime 67043329 ∧
    Nat.Prime 132120577 ∧
    Nat.Prime 268369921 := by
  refine ⟨?_, ?_, q23_prime, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine lucas_primality_cert 1769473 (by norm_num) (5 : ZMod 1769473) [2, 3] 16
      ?_ (by decide) (by decide) (by decide)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  · refine lucas_primality_cert 4188161 (by norm_num) (3 : ZMod 4188161) [2, 5, 409] 11
      ?_ (by decide) (by decide) (by decide)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · refine lucas_primality_cert 8257537 (by norm_num) (5 : ZMod 8257537) [2, 3, 7] 17
      ?_ (by decide) (by decide) (by decide)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · refine lucas_primality_cert 8383489 (by norm_num) (17 : ZMod 8383489) [2, 3, 2729] 10
      ?_ (by decide) (by decide) (by decide)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · refine lucas_primality_cert 16760833 (by norm_num) (7 : ZMod 16760833) [2, 3, 11, 31] 14
      ?_ (by decide) (by decide) (by decide)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · refine lucas_primality_cert 28311553 (by norm_num) (5 : ZMod 28311553) [2, 3] 20
      ?_ (by decide) (by decide) (by decide)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  · refine lucas_primality_cert 33550337 (by norm_num) (3 : ZMod 33550337) [2, 8191] 12
      ?_ (by decide) (by decide) (by decide)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  · refine lucas_primality_cert 67043329 (by norm_num) (7 : ZMod 67043329) [2, 3, 11, 31] 16
      ?_ (by decide) (by decide) (by decide)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · refine lucas_primality_cert 132120577 (by norm_num) (5 : ZMod 132120577) [2, 3, 7] 21
      ?_ (by decide) (by decide) (by decide)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · refine lucas_primality_cert 268369921 (by norm_num) (23 : ZMod 268369921)
      [2, 3, 5, 7, 13] 16 ?_ (by decide) (by decide) (by decide)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-! ## 3. Cận Chuẩn Tích Vô Hướng và Các Bổ đề Tổ hợp Nhị thức Phụ trợ -/

/-- Cận chuẩn tích vô hướng trên phần tử bí mật bị chặn `|s i| ≤ η`:
    `|∑ c_i * s_i| ≤ (∑ |c_i|) * η` (cơ sở của Định lý `thm:product-small-polynomials`, Mục 2.2). -/
theorem weighted_sum_abs_le_l1_mul_eta {n : ℕ} (c s : Fin n → ℤ) (η : ℤ)
    (hs : ∀ i, |s i| ≤ η) :
    |∑ i, c i * s i| ≤ (∑ i, |c i|) * η := by
  calc
    |∑ i, c i * s i| ≤ ∑ i, |c i * s i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |s i| := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact abs_mul (c i) (s i)
    _ ≤ ∑ i, |c i| * η := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact mul_le_mul_of_nonneg_left (hs i) (abs_nonneg (c i))
    _ = (∑ i, |c i|) * η := (Finset.sum_mul Finset.univ (fun i => |c i|) η).symm

/-- Biểu thức tổ hợp phụ trợ `2^(τ₁ + τ₂) * C(n, τ₁) * C(n - τ₁, τ₂)` trên bậc `n`
    (khi `τ₂ = 0` thu về lực lượng tập thử thách tam phân chuẩn `|B_{τ₁}| = 2^{τ₁} C(n, τ₁)`). -/
def bilevelCard (n τ₁ τ₂ : ℕ) : ℕ :=
  2 ^ (τ₁ + τ₂) * Nat.choose n τ₁ * Nat.choose (n - τ₁) τ₂

set_option exponentiation.threshold 1024 in
/-- Bổ đề tổ hợp phụ trợ kiểm chứng mốc `2^512 < bilevelCard 256 98 43` tại `98 + 2 * 43 = 184`. -/
theorem bilevel_l1_min_184_witness : 2 ^ 512 < bilevelCard 256 98 43 := by
  unfold bilevelCard
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num : 98 ≤ 256)]
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num : 43 ≤ 256 - 98)]
  norm_num [Nat.factorial]

/-- Đẳng thức hoán vị hệ số đa thức `C(n, t₁) * C(n - t₁, t₂) = C(n, t₂) * C(n - t₂, t₁)`. -/
lemma choose_mul_swap (n t1 t2 : ℕ) :
    Nat.choose n t1 * Nat.choose (n - t1) t2 =
      Nat.choose n t2 * Nat.choose (n - t2) t1 := by
  have h1 := Nat.choose_mul (n := n) (k := t1 + t2) (s := t1) (by omega)
  have h2 := Nat.choose_mul (n := n) (k := t1 + t2) (s := t2) (by omega)
  have hs1 : t1 + t2 - t1 = t2 := by omega
  have hs2 : t1 + t2 - t2 = t1 := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have hsymm : (t1 + t2).choose t2 = (t1 + t2).choose t1 := by
    have := Nat.choose_symm (by omega : t1 ≤ t1 + t2)
    rwa [hs1] at this
  rw [hsymm] at h2
  linarith

/-- Biểu diễn giai thừa khử phép chia của `bilevelCard`: với `t₁ + t₂ ≤ n`,
    `bilevelCard n t₁ t₂ * (t₁! * t₂! * (n - t₁ - t₂)!) = 2^(t₁ + t₂) * n!`. -/
lemma bilevelCard_mul_fact (n t1 t2 : ℕ) (h : t1 + t2 ≤ n) :
    bilevelCard n t1 t2 * (t1.factorial * t2.factorial * (n - t1 - t2).factorial) =
      2 ^ (t1 + t2) * n.factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : t1 ≤ n)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : t2 ≤ n - t1)
  unfold bilevelCard
  calc
    2 ^ (t1 + t2) * n.choose t1 * (n - t1).choose t2 *
        (t1.factorial * t2.factorial * (n - t1 - t2).factorial)
      = 2 ^ (t1 + t2) * n.choose t1 * t1.factorial *
          ((n - t1).choose t2 * t2.factorial * (n - t1 - t2).factorial) := by ring
    _ = 2 ^ (t1 + t2) * n.choose t1 * t1.factorial * (n - t1).factorial := by rw [h2]
    _ = 2 ^ (t1 + t2) * (n.choose t1 * t1.factorial * (n - t1).factorial) := by ring
    _ = 2 ^ (t1 + t2) * n.factorial := by rw [h1]

/-- Tính đơn điệu từng bước của `a ↦ 2^a * C(m, a)` trước và sau đỉnh đơn mốt. -/
lemma two_pow_choose_step (m a : ℕ) :
    (2 ^ (a + 1) * Nat.choose m (a + 1)) * (a + 1) =
      (2 ^ a * Nat.choose m a) * (2 * (m - a)) := by
  calc
    (2 ^ (a + 1) * Nat.choose m (a + 1)) * (a + 1)
      = 2 ^ (a + 1) * (Nat.choose m (a + 1) * (a + 1)) := by ring
    _ = 2 ^ (a + 1) * (Nat.choose m a * (m - a)) := by rw [Nat.choose_succ_right_eq]
    _ = (2 ^ a * Nat.choose m a) * (2 * (m - a)) := by ring

/-- Cận trên đơn mốt theo `t₁` cho `2^t₁ * C(m, t₁)` trên đoạn `[0, B]` tại đỉnh
    `p = min B ((2 * m + 2) / 3)`. -/
lemma two_pow_choose_le_peak (m B t1 : ℕ) (ht1 : t1 ≤ B) :
    2 ^ t1 * Nat.choose m t1 ≤
      2 ^ (min B ((2 * m + 2) / 3)) * Nat.choose m (min B ((2 * m + 2) / 3)) := by
  set p := min B ((2 * m + 2) / 3) with hp_def
  by_cases hle : t1 ≤ p
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hd_le_peak : t1 + d ≤ (2 * m + 2) / 3 := by
      rw [← hd]
      exact Nat.min_le_right _ _
    rw [hd]
    clear ht1 hle hd
    induction d with
    | zero => simp
    | succ k ih =>
      have hk_le : t1 + k + 1 ≤ (2 * m + 2) / 3 := le_trans (by omega) hd_le_peak
      have hstep_cond : (t1 + k) + 1 ≤ 2 * (m - (t1 + k)) := by omega
      have hstep := two_pow_choose_step m (t1 + k)
      have hmul : (2 ^ (t1 + k) * m.choose (t1 + k)) * ((t1 + k) + 1) ≤
          (2 ^ (t1 + k + 1) * m.choose (t1 + k + 1)) * ((t1 + k) + 1) := by
        rw [hstep]
        exact Nat.mul_le_mul_left _ hstep_cond
      have hnext := Nat.le_of_mul_le_mul_right hmul (by omega)
      exact le_trans (ih (le_trans (by omega) hk_le)) hnext
  · have hgt : p < t1 := by omega
    have hp_eq : p = (2 * m + 2) / 3 := by
      have : ¬ (B ≤ (2 * m + 2) / 3) := by
        intro hB
        have : p = B := Nat.min_eq_left hB
        omega
      exact Nat.min_eq_right (by omega)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ t1)
    rw [hd]
    clear ht1 hle hgt hd
    induction d with
    | zero => simp
    | succ k ih =>
      have hstep_cond : 2 * (m - (p + k)) ≤ (p + k) + 1 := by omega
      have hstep := two_pow_choose_step m (p + k)
      have hmul : (2 ^ (p + k + 1) * m.choose (p + k + 1)) * ((p + k) + 1) ≤
          (2 ^ (p + k) * m.choose (p + k)) * ((p + k) + 1) := by
        rw [hstep]
        exact Nat.mul_le_mul_left _ hstep_cond
      have hnext := Nat.le_of_mul_le_mul_right hmul (by omega)
      exact le_trans hnext ih

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
/-- Kiểm chứng vét cạn bằng máy cả 92 đỉnh đơn mốt `t₂ ∈ {0, …, 91}` của `L₁ ≤ 183`. -/
lemma bilevel_peak92_lt_two_pow_512 :
    (List.range 92).all (fun t2 =>
      let p := min (183 - 2 * t2) ((514 - 2 * t2) / 3)
      decide (2 ^ (p + t2) * Nat.factorial 256 <
        2 ^ 512 * (p.factorial * t2.factorial * (256 - p - t2).factorial))) = true := by
  decide

/-- Bổ đề tổ hợp phụ trợ trên `n = 256`: mọi cặp `(t1, t2)` có `t1 + 2 * t2 ≤ 183` đều thỏa mãn
    `bilevelCard 256 t1 t2 < 2^512` (đặc biệt tại `t2 = 0` kéo theo `2^t1 * C(256, t1) < 2^512` cho `t1 ≤ 183`). -/
theorem bilevel_l1_le_183_lt_two_pow_512 (t1 t2 : ℕ)
    (_ht_sum : t1 + t2 ≤ 256) (hl1 : t1 + 2 * t2 ≤ 183) :
    bilevelCard 256 t1 t2 < 2 ^ 512 := by
  have ht2_mem : t2 ∈ List.range 92 := List.mem_range.mpr (by omega)
  set B := 183 - 2 * t2
  set m := 256 - t2
  set p := min B ((2 * m + 2) / 3)
  have hp_eq : p = min (183 - 2 * t2) ((514 - 2 * t2) / 3) := by
    have hm2 : 2 * m + 2 = 514 - 2 * t2 := by omega
    dsimp only [p, B]
    rw [hm2]
  have ht1_le_B : t1 ≤ B := by omega
  have hp_sum : p + t2 ≤ 256 := by
    have : p ≤ B := Nat.min_le_left _ _
    omega
  have hle_peak : bilevelCard 256 t1 t2 ≤ bilevelCard 256 p t2 := by
    have hmono := two_pow_choose_le_peak m B t1 ht1_le_B
    have hf1 : bilevelCard 256 t1 t2 = 2 ^ t2 * Nat.choose 256 t2 * (2 ^ t1 * m.choose t1) := by
      unfold bilevelCard
      have hsw := choose_mul_swap 256 t1 t2
      calc
        2 ^ (t1 + t2) * (256 : ℕ).choose t1 * (256 - t1).choose t2
          = 2 ^ t2 * 2 ^ t1 * ((256 : ℕ).choose t1 * (256 - t1).choose t2) := by ring
        _ = 2 ^ t2 * 2 ^ t1 * ((256 : ℕ).choose t2 * m.choose t1) := by rw [hsw]
        _ = 2 ^ t2 * (256 : ℕ).choose t2 * (2 ^ t1 * m.choose t1) := by ring
    have hf2 : bilevelCard 256 p t2 = 2 ^ t2 * Nat.choose 256 t2 * (2 ^ p * m.choose p) := by
      unfold bilevelCard
      have hsw := choose_mul_swap 256 p t2
      calc
        2 ^ (p + t2) * (256 : ℕ).choose p * (256 - p).choose t2
          = 2 ^ t2 * 2 ^ p * ((256 : ℕ).choose p * (256 - p).choose t2) := by ring
        _ = 2 ^ t2 * 2 ^ p * ((256 : ℕ).choose t2 * m.choose p) := by rw [hsw]
        _ = 2 ^ t2 * (256 : ℕ).choose t2 * (2 ^ p * m.choose p) := by ring
    rw [hf1, hf2]
    exact Nat.mul_le_mul_left _ hmono
  have hpeak_all := List.all_eq_true.mp bilevel_peak92_lt_two_pow_512 t2 ht2_mem
  rw [← hp_eq] at hpeak_all
  have hpeak_fact : 2 ^ (p + t2) * Nat.factorial 256 <
      2 ^ 512 * (p.factorial * t2.factorial * (256 - p - t2).factorial) :=
    of_decide_eq_true hpeak_all
  have hprod_eq := bilevelCard_mul_fact 256 p t2 hp_sum
  rw [← hprod_eq] at hpeak_fact
  have hden_pos : 0 < p.factorial * t2.factorial * (256 - p - t2).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hpeak_lt : bilevelCard 256 p t2 < 2 ^ 512 :=
    lt_of_mul_lt_mul_right hpeak_fact (Nat.zero_le _)
  exact lt_of_le_of_lt hle_peak hpeak_lt

/-! ## 4. Căn Nguyên Thủy Bậc `1024` Trên `ZMod q23` Cho Biến Đổi `NTT_512` Chín Tầng -/

/-- Điều kiện chia hết bậc `2n = 1024` trên mô-đun chuẩn `q = 8,380,417`: `1024 ∣ (q23 - 1)`. -/
theorem q23_sub_one_dvd_1024 : 1024 ∣ (q23 - 1) := by
  unfold q23
  norm_num

/-- Hằng số `ζ₁₀₂₄ = 2,217,225` là căn bậc hai chính xác của hằng số chuẩn FIPS 204
    `ζ₅₁₂ = 1753` trong `ZMod 8380417`, dùng cho tầng cánh bướm thứ 9 ghép hai lõi `NTT_256`. -/
theorem zeta1024_sq_eq_zeta512 : ((2217225 : ZMod q23) ^ 2) = (1753 : ZMod q23) := by
  decide

/-- `ζ₁₀₂₄^512 ≡ -1 (mod 8,380,417)`, bảo đảm `X^512 + 1` chẻ thành 512 nhân tử bậc nhất. -/
theorem zeta1024_pow_512 : ((2217225 : ZMod q23) ^ 512) = (-1 : ZMod q23) := by
  decide

end MathResearch.Dilithium
