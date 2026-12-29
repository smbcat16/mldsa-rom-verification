/-
Copyright (c) 2026 Nguyen Ngoc Kiet, Nguyen Quang Quy, Pham Ba Duc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nguyen Ngoc Kiet, Nguyen Quang Quy, Pham Ba Duc
-/
import Mathlib.Tactic
import MathResearch.DilithiumFoundations

/-!
# Hình thức hóa Cấu trúc Hỗ trợ `ROM-M5` (`n = 512`) và Bộ Tham số Tam phân Chuẩn `ROM-M2/M3/M5`

Mô-đun tự chứa này (chỉ nhập `MathResearch.DilithiumFoundations`) chứng minh bằng máy các tính chất đại số,
số học bit và tổ hợp phục vụ triển khai đầy đủ bộ tham số chuẩn tam phân `ROM-M2`, `ROM-M3` và `ROM-M5`:
1. Tính đồng nhất kích thước thớ `2^(8 b_idx - m)` khi che `m = log₂ n` bit thấp trong `SampleInBall_{n, τ}`
   (loại bỏ hoàn toàn độ lệch mô-đun trước vòng lặp lấy mẫu từ chối `j ≤ i`);
2. Đồng nhất thức quy nạp Fisher–Yates tổng quát cho tập tam phân `B_τ` với mọi `1 ≤ τ ≤ n`,
   và chứng minh máy `|B₁₂₀(512)| = 2^120 · C(512, 120) > 2^512`;
3. Đẳng thức đảo bit `brv_9(2j) = brv_8(j)`, `brv_9(2j + 1) = 256 + brv_8(j)` (`j < 256`) và cánh bướm
   ghép chẵn–lẻ Cooley–Tukey / Gentleman–Sande cho `NTT_512` qua `2 × NTT_256` trên vành giao hoán tổng quát
   (`ntt512_outer_butterfly_inv_ring`), trường hữu hạn `ZMod q` (`q > 2` nguyên tố) và `ZMod q23`
   (`prop:ntt512-dual256-equivalence`);
4. Tính song ánh giải mã luồng bit `m`-bit (`m = 9` cho `n = 512`) của `HintBitPack_{n, k, ω}` /
   `HintBitUnpack_{n, k, ω}` phục vụ tính không thể giả mạo mạnh `sEF-CMA`;
5. Phép chia Barrett 32-bit không rẽ nhánh cho `Decompose_q` trên toàn bộ `0 ≤ r < 8,380,417` với cả 5 ước số
   `m ∈ {44, 16, 11, 8, 6}` (không tràn thanh ghi có dấu `int32_t`);
6. Kiểm chứng toàn vẹn không cắt cụt `ℕ` (bao gồm cả các bất đẳng thức nguyên không cắt cụt cho entropy
   thử thách `2^(2λ) ≤ 2^τ · C(n, τ) ≤ 2^(8 c_bytes)`) cho cả 3 cấu hình `ROM-M2/M3/M5` ở chế độ 1 tiên tri
   (`7,245 / 10,882 / 14,680` B) và chế độ 2 tiên tri hạt giống (`7,264 / 10,909 / 14,715` B).
-/

namespace MathResearch.RomM5Support

open MathResearch.Dilithium

/-! ## 1. Lấy mẫu Đều `SampleInBall_{n, τ}` Tổng quát và Entropy Tam phân Trên `n = 512` -/

/-- Phép chia có dư `u = q * 2^m + j` tạo song ánh giữa `{0, …, 2^w - 1}` và tích `{0, …, 2^(w-m) - 1} × {0, …, 2^m - 1}`:
    với mọi `m ≤ w`, `q < 2^(w - m)` và `j < 2^m`, từ ghép `q * 2^m + j` nhỏ hơn `2^w` và che `m` bit thấp thu lại đúng `j`. -/
theorem mask_low_bits_bijection (m w q j : ℕ)
    (hmw : m ≤ w) (hq : q < 2 ^ (w - m)) (hj : j < 2 ^ m) :
    q * 2 ^ m + j < 2 ^ w ∧
    (q * 2 ^ m + j) % 2 ^ m = j ∧
    (q * 2 ^ m + j) / 2 ^ m = q := by
  have hpow_pos : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
  have hmul_pow : 2 ^ (w - m) * 2 ^ m = 2 ^ w := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hmw]
  have hlt : q * 2 ^ m + j < 2 ^ w := by
    have hq_le : q + 1 ≤ 2 ^ (w - m) := by omega
    calc
      q * 2 ^ m + j < q * 2 ^ m + 2 ^ m := by omega
      _ = (q + 1) * 2 ^ m := by ring
      _ ≤ 2 ^ (w - m) * 2 ^ m := Nat.mul_le_mul_right _ hq_le
      _ = 2 ^ w := hmul_pow
  refine ⟨hlt, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hj, zero_add]

/-- Đặc biệt cho `ROM-M5` (`n = 512 = 2^9`, rút `2` byte = `16` bit rồi che `9` bit thấp):
    mọi chỉ số `j ∈ {0, …, 511}` có đúng `2^(16 - 9) = 128` tiền ảnh trong `{0, …, 65535}`. -/
theorem rom_m5_mask9_preimage_count : 2 ^ (16 - 9) = 128 ∧ 128 * 512 = 65536 := by
  norm_num

/-- Đồng nhất thức quy nạp Fisher–Yates của `SampleInBall_{n, τ}` cho tập tam phân `B_τ` với mọi `1 ≤ k ≤ i + 1`:
    `k · 2^k · C(i + 1, k) = 2(i + 1) · 2^(k - 1) · C(i, k - 1)`. -/
theorem sample_in_ball_ternary_step (i k : ℕ) (hk : 1 ≤ k) :
    k * (2 ^ k * Nat.choose (i + 1) k) =
      2 * (i + 1) * (2 ^ (k - 1) * Nat.choose i (k - 1)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  have hch : (k' + 1) * Nat.choose (i + 1) (k' + 1) = (i + 1) * Nat.choose i k' := by
    have h := Nat.choose_mul (n := i + 1) (k := k' + 1) (s := 1) (by omega)
    simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
    linarith
  calc
    (k' + 1) * (2 ^ (k' + 1) * Nat.choose (i + 1) (k' + 1))
      = 2 ^ (k' + 1) * ((k' + 1) * Nat.choose (i + 1) (k' + 1)) := by ring
    _ = 2 ^ (k' + 1) * ((i + 1) * Nat.choose i k') := by rw [hch]
    _ = 2 * (i + 1) * (2 ^ k' * Nat.choose i k') := by
        rw [pow_succ]
        ring

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
/-- Trên vành bậc `n = 512`, tập thử thách tam phân chuẩn `B₁₂₀` của `ROM-M5` có lực lượng vượt mốc `2^512`
    (`h_ch(120) ≈ 517.62 > 512` bit), khắc phục trần `3^256 < 2^512` trên `n = 256` mà không cần hệ số `±2`. -/
theorem rom_m5_ternary_entropy_gt_two_pow_512 :
    2 ^ 512 < 2 ^ 120 * Nat.choose 512 120 := by
  decide

/-! ## 2. Đẳng thức Ghép Cánh bướm Chẵn–Lẻ `NTT_512` Qua Hai Lõi `NTT_256` -/

/-- Bản tổng quát trên vành giao hoán bất kỳ `[CommRing R]` của tầng cánh bướm ngoài thứ 9 nối hai đầu ra
    `NTT_256` (`prop:ntt512-dual256-equivalence`): với mọi phần tử nghịch đảo `inv2 * 2 = 1` và `ζ * inv_ζ = 1`,
    từ `f0 = u + ζ * v` và `f1 = u - ζ * v`, phép biến đổi Gentleman–Sande khôi phục chính xác `u` và `v`. -/
theorem ntt512_outer_butterfly_inv_ring {R : Type*} [CommRing R]
    (u v ζ inv_ζ inv2 : R) (h2 : inv2 * (2 : R) = 1) (hζ : ζ * inv_ζ = 1) :
    let f0 := u + ζ * v
    let f1 := u - ζ * v
    inv2 * (f0 + f1) = u ∧ inv2 * inv_ζ * (f0 - f1) = v := by
  intro f0 f1
  refine ⟨?_, ?_⟩
  · calc
      inv2 * (f0 + f1) = (inv2 * (2 : R)) * u := by dsimp [f0, f1]; ring
      _ = 1 * u := by rw [h2]
      _ = u := one_mul u
  · calc
      inv2 * inv_ζ * (f0 - f1) = (inv2 * (2 : R)) * (ζ * inv_ζ) * v := by dsimp [f0, f1]; ring
      _ = 1 * 1 * v := by rw [h2, hζ]
      _ = v := by ring

/-- Hệ quả trên trường hữu hạn `ZMod q` cho mọi số nguyên tố lẻ `q > 2` (đặc biệt mọi `q ≡ 1 (mod 1024)`
    trong Mệnh đề `prop:ntt512-dual256-equivalence`). -/
theorem ntt512_outer_butterfly_inv_zmod {q : ℕ} [Fact (Nat.Prime q)] (hq : 2 < q)
    (u v ω : ZMod q) (hω : ω ≠ 0) :
    let f0 := u + ω * v
    let f1 := u - ω * v
    (2 : ZMod q)⁻¹ * (f0 + f1) = u ∧ (2 : ZMod q)⁻¹ * ω⁻¹ * (f0 - f1) = v := by
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  exact ntt512_outer_butterfly_inv_ring u v ω ω⁻¹ (2 : ZMod q)⁻¹
    (inv_mul_cancel₀ h2_ne) (mul_inv_cancel₀ hω)

/-- Nghịch đảo nhân của `2` trong trường `ZMod q23` (`q23 = 8,380,417`) là `(q23 + 1)/2 = 4,190,209`. -/
lemma two_mul_inv2_q23 : (2 : ZMod q23) * (4190209 : ZMod q23) = 1 := by
  decide

/-- Tính khả nghịch chính xác của tầng cánh bướm thứ 9 nối hai đầu ra `NTT_256` (`u_hat`, `v_hat`)
    trên trường `ZMod q23` (`q23 = 8,380,417`), suy ra trực tiếp từ `ntt512_outer_butterfly_inv_ring`. -/
theorem ntt512_outer_butterfly_inv (u v ω : ZMod q23) (hω : ω ≠ 0) :
    let f0 := u + ω * v
    let f1 := u - ω * v
    let inv2 : ZMod q23 := (4190209 : ZMod q23)
    inv2 * (f0 + f1) = u ∧ inv2 * ω⁻¹ * (f0 - f1) = v := by
  have : Fact (Nat.Prime q23) := ⟨q23_prime⟩
  have h2 : (4190209 : ZMod q23) * (2 : ZMod q23) = 1 := by
    rw [mul_comm]
    exact two_mul_inv2_q23
  exact ntt512_outer_butterfly_inv_ring u v ω ω⁻¹ (4190209 : ZMod q23) h2 (mul_inv_cancel₀ hω)

/-! ## 3. Tính Đơn Ánh Khôi Phục Luồng Bit `m`-Bit Của `HintBitPack_{n, k, ω}` -/

/-- Hàm đóng gói luồng số nguyên `m`-bit theo thứ tự bit thấp trước:
    `packWords m [x₀, x₁, …] = x₀ + 2^m · packWords m [x₁, …]`. -/
def packWords (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 2 ^ m * packWords m xs

/-- Mọi danh sách các chỉ số `m`-bit (`∀ x ∈ xs, x < 2^m`) được đóng gói thành một số nguyên duy nhất
    nhỏ hơn `2^(m * xs.length)` (không tràn sang các bit đệm phía sau). -/
theorem packWords_lt (m : ℕ) :
    ∀ (xs : List ℕ), (∀ x ∈ xs, x < 2 ^ m) → packWords m xs < 2 ^ (m * xs.length)
  | [], _ => by simp [packWords]
  | x :: xs, hxs => by
      have hx : x < 2 ^ m := hxs x List.mem_cons_self
      have htail : packWords m xs < 2 ^ (m * xs.length) :=
        packWords_lt m xs (fun y hy => hxs y (List.mem_cons_of_mem x hy))
      have hle : packWords m xs + 1 ≤ 2 ^ (m * xs.length) := by omega
      simp only [packWords, List.length_cons]
      calc
        x + 2 ^ m * packWords m xs
          < 2 ^ m + 2 ^ m * packWords m xs := by omega
        _ = 2 ^ m * (packWords m xs + 1) := by ring
        _ ≤ 2 ^ m * 2 ^ (m * xs.length) := Nat.mul_le_mul_left _ hle
        _ = 2 ^ (m + m * xs.length) := by rw [← Nat.pow_add]
        _ = 2 ^ (m * (xs.length + 1)) := by ring

/-- Tính đơn ánh của phép đóng gói luồng `m`-bit (`HintBitPack` / `HintBitUnpack` phục vụ `sEF-CMA`):
    Hai mảng chỉ số cùng độ dài `ω` có mọi phần tử `< 2^m` sinh cùng luồng bit khi và chỉ khi chúng đồng nhất từng phần tử. -/
theorem packWords_injective (m : ℕ) :
    ∀ (xs ys : List ℕ),
      xs.length = ys.length →
      (∀ x ∈ xs, x < 2 ^ m) →
      (∀ y ∈ ys, y < 2 ^ m) →
      packWords m xs = packWords m ys →
      xs = ys
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hxs, hys, heq => by
      have hpow_pos : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
      have hx : x < 2 ^ m := hxs x List.mem_cons_self
      have hy : y < 2 ^ m := hys y List.mem_cons_self
      simp only [packWords] at heq
      have hmod : (x + 2 ^ m * packWords m xs) % 2 ^ m = (y + 2 ^ m * packWords m ys) % 2 ^ m :=
        congrArg (· % 2 ^ m) heq
      rw [mul_comm (2 ^ m), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,
          mul_comm (2 ^ m), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at hmod
      have hdiv : (x + 2 ^ m * packWords m xs) / 2 ^ m = (y + 2 ^ m * packWords m ys) / 2 ^ m :=
        congrArg (· / 2 ^ m) heq
      rw [mul_comm (2 ^ m), Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hx, zero_add,
          mul_comm (2 ^ m), Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hy, zero_add] at hdiv
      have htail := packWords_injective m xs ys (Nat.succ.inj hlen)
        (fun u hu => hxs u (List.mem_cons_of_mem x hu))
        (fun v hv => hys v (List.mem_cons_of_mem y hv))
        hdiv
      rw [hmod, htail]

/-- Kiểm tra kích thước đóng gói gợi ý chính xác của `ROM-M5` (`n = 512, log₂ n = 9, ω = 96, k = 11`):
    `96 × 9 = 864 = 108 × 8` bit (vừa khít `108` byte, `0` bit đệm dư) cộng `11` byte con trỏ = `119` byte. -/
theorem rom_m5_hint_bytes_exact :
    (96 * 9 + 7) / 8 = 108 ∧ (96 * 9) % 8 = 0 ∧ 108 + 11 = 119 := by
  norm_num

/-! ## 4. Kiểm chứng Máy Toàn vẹn Ràng buộc `(C1)-(C7)` và Entropy Thử thách Cho `ROM-M2 / ROM-M3 / ROM-M5` -/

/-- Vị từ kiểm tra toàn vẹn không cắt cụt `ℕ` cho bộ tham số tam phân tổng quát `n = 2^m` (`m ∈ {8, 9}`),
    kiểm tra đồng thời các ràng buộc đúng đắn, bất đẳng thức nguyên không cắt cụt cho entropy thử thách
    `2^(2λ) ≤ 2^τ · C(n, τ) ≤ 2^(8 c_bytes)` và kích thước chữ ký mô hình 1 tiên tri (`expSig1`) lẫn 2 tiên tri (`expSig2`). -/
def validRomMSuiteSafe
    (mLogN q q_bits lam k l eta tau ug1 g2 d om cb1 cb2 muB expPk expSig1 expSig2 : ℕ) : Bool :=
  let n := 2 ^ mLogN
  let beta := tau * eta
  let g1 := 2 ^ ug1
  let ct0 := tau * 2 ^ (d - 1)
  let twoZeta := max (2 * (g1 - beta)) (2 * (2 * g2 + 1 + ct0))
  let chCard := 2 ^ tau * Nat.choose n tau
  let pkB := 32 + (n * k * (q_bits - d)) / 8
  let hintB := (om * mLogN + 7) / 8 + k
  let zB := (n * l * (1 + ug1)) / 8
  let sig1B := zB + hintB + cb1
  let sig2B := zB + hintB + cb2
  decide (
    8 ≤ mLogN ∧ mLogN ≤ 9 ∧
    2 ≤ q_bits ∧ 2 ^ (q_bits - 1) < q ∧ q < 2 ^ q_bits ∧
    5 ≤ q ∧ (q - 1) % (2 * n) = 0 ∧
    1 ≤ l ∧ l ≤ k ∧ 1 ≤ eta ∧
    1 ≤ d ∧ d < q_bits ∧
    q - 1 + 2 ^ (d - 1) ≤ 2 ^ q_bits ∧
    1 ≤ tau ∧ 3 * tau ≤ 2 * n ∧
    2 ^ (2 * lam) ≤ chCard ∧
    1 ≤ g2 ∧ (q - 1) % (2 * g2) = 0 ∧ 4 * g2 < q ∧
    1 ≤ ug1 ∧ 2 * g1 < q ∧
    beta < g1 ∧ beta < g2 ∧ ct0 < g2 ∧
    2 * twoZeta < q - 1 ∧
    8 ≤ om ∧ om ≤ n * k ∧ om ≤ 255 ∧ om % 8 = 0 ∧
    32 ≤ cb1 ∧ chCard ≤ 2 ^ (8 * cb1) ∧ (cb1 ≤ 32 ∨ 2 ^ (8 * (cb1 - 1)) < chCard) ∧
    cb2 % 4 = 0 ∧ 3 * lam + 32 ≤ 8 * cb2 ∧ chCard ≤ 2 ^ (8 * cb2) ∧ 4 * lam ≤ 8 * muB ∧
    (n * k * (q_bits - d)) % 8 = 0 ∧
    (n * l * (1 + ug1)) % 8 = 0 ∧
    pkB = expPk ∧
    sig1B = expSig1 ∧
    sig2B = expSig2
  )

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
/-- Xác nhận bằng máy cả 3 cấu hình `ROM-M2` (`n = 256, τ = 61`), `ROM-M3` (`n = 256, τ = 136`) và
    `ROM-M5` (`n = 512, τ = 120, ω = 96`) thỏa mãn toàn bộ ràng buộc đúng đắn, bất đẳng thức nguyên không cắt cụt
    cho lực lượng không gian thử thách `2^(2λ) ≤ |B_τ| ≤ 2^(8 c_bytes)`, đóng gói không tràn bit và kích thước byte
    ở cả mô hình 1 tiên tri (`7,245 / 10,882 / 14,680` B) lẫn 2 tiên tri (`7,264 / 10,909 / 14,715` B). -/
theorem all_rom_m_suites_valid :
    validRomMSuiteSafe 8 q23 23 128 12 5 2  61 19 261888 13 128 33  52  64 3872 3373 3392 = true ∧
    validRomMSuiteSafe 8 q23 23 192 17 7 1 136 20 523776 12  96 49  76  96 6016 4866 4893 = true ∧
    validRomMSuiteSafe 9 q23 23 256 11 5 1 120 20 523776 12  96 65 100 128 7776 6904 6939 = true := by
  decide

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
/-- Ngưỡng trọng số thử thách tam phân tối thiểu đạt `h_ch(τ) ≥ 384` bit trên `n = 256` (`τ ≥ 133`)
    và đạt `h_ch(τ) ≥ 512` bit trên `n = 512` (`τ ≥ 118`) phục vụ Mệnh đề khóa tỷ lệ mô-đun Mục 8.1. -/
theorem ternary_entropy_thresholds_m3_m5 :
    2 ^ 132 * Nat.choose 256 132 < 2 ^ 384 ∧
    2 ^ 384 < 2 ^ 133 * Nat.choose 256 133 ∧
    2 ^ 117 * Nat.choose 512 117 < 2 ^ 512 ∧
    2 ^ 512 < 2 ^ 118 * Nat.choose 512 118 := by
  decide

/-- Cận trên tỷ số cân bằng hạng bất đối xứng `ρ(k, l) ≤ 55/256` khi `k / l ≥ 11 / 5` (`5k ≥ 11l`),
    bao hàm đồng thời `ROM-M2` (`12/5`), `ROM-M3` (`17/7`) và `ROM-M5` (`11/5`) ở Mục 8.2. -/
theorem filtration_rho_bound_11_5 (k l : ℕ) (hkl : 11 * l ≤ 5 * k) :
    256 * k * l ≤ 55 * (k + l) ^ 2 := by
  nlinarith

/-! ## 5. Đẳng thức Đảo Bit `brv_9 / brv_8` và Phép Chia Barrett 32-bit Cho 5 Ước Số `m ∈ {44, 16, 11, 8, 6}` -/

/-- Phép đảo thứ tự `s` bit thấp nhất: `bitRev s (∑_{t<s} b_t 2^t) = ∑_{t<s} b_t 2^(s - 1 - t)`. -/
def bitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, x => (x % 2) * 2 ^ s + bitRev s (x / 2)

/-- Sự đồng nhất giữa `bitRev` đệ quy và tổng tường minh `∑_{t=0}^{s-1} b_t 2^{s - 1 - t}`
    trong chứng minh Định lý `thm:negacyclic-ntt`. -/
theorem bitRev_eq_sum : ∀ (s x : ℕ),
    bitRev s x = ∑ t ∈ Finset.range s, ((x / 2 ^ t) % 2) * 2 ^ (s - 1 - t)
  | 0, _ => by simp [bitRev]
  | s + 1, x => by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, Nat.add_sub_cancel, bitRev, bitRev_eq_sum s (x / 2)]
      rw [add_comm]
      refine congrArg (· + (x % 2) * 2 ^ s) (Finset.sum_congr rfl ?_)
      intro t ht
      have ht_lt : t < s := Finset.mem_range.mp ht
      have hdiv : x / 2 / 2 ^ t = x / 2 ^ (t + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      have hsub : s - 1 - t = s - (t + 1) := by omega
      rw [hdiv, hsub]

/-- Đẳng thức đảo bit tổng quát cho chỉ số chẵn `2j` và lẻ `2j + 1` ở mọi độ rộng `s + 1` bit. -/
theorem bitRev_succ_even_odd (s j : ℕ) :
    bitRev (s + 1) (2 * j) = bitRev s j ∧
    bitRev (s + 1) (2 * j + 1) = 2 ^ s + bitRev s j := by
  simp only [bitRev]
  have he0 : (2 * j) % 2 = 0 := by omega
  have he1 : (2 * j) / 2 = j := by omega
  have ho0 : (2 * j + 1) % 2 = 1 := by omega
  have ho1 : (2 * j + 1) / 2 = j := by omega
  rw [he0, he1, ho0, ho1]
  omega

/-- Hình thức hóa đẳng thức đảo bit `brv_9(2j) = brv_8(j)` và `brv_9(2j + 1) = 256 + brv_8(j)`
    với mọi `j < 256` trong chứng minh Mệnh đề `prop:ntt512-dual256-equivalence`. -/
theorem bitRev9_even_odd (j : ℕ) (_hj : j < 256) :
    bitRev 9 (2 * j) = bitRev 8 j ∧
    bitRev 9 (2 * j + 1) = 256 + bitRev 8 j := by
  have h := bitRev_succ_even_odd 8 j
  norm_num at h ⊢
  exact h

/-- Phép phân rã Barrett hằng thời gian trên số nguyên có dấu 32-bit
    (Mục 3.3, Nhận xét `rem:d-phase-transition-and-nrep-models`):
    `a₁ = (r + 127) >> 7`, `q₁ = (a₁ * M + 2^(s - 1)) >> s`, cuốn biên `q₁ = m ↦ 0`
    và tính phần thấp đối xứng quanh `0`. -/
def barrettDecomposeZ (γ₂ m M : ℤ) (s : ℕ) (r : ℤ) : ℤ × ℤ :=
  let q := 2 * γ₂ * m + 1
  let a1 := (r + 127) / 128
  let q1 := (a1 * M + (2 : ℤ) ^ (s - 1)) / ((2 : ℤ) ^ s)
  let r1 := if q1 = m then 0 else q1
  let u0 := r - 2 * γ₂ * r1
  let r0 := if (q - 1) / 2 < u0 then u0 - q else u0
  (r1, r0)

/-- Định lý tổng quát chứng minh tính đúng đắn chính xác của phép chia Barrett 32-bit cho `Decompose_q`:
    Với mọi `γ₂ = 128 g` (`g ≥ 1`), `m ≥ 2`, `s ≥ 1` và nhân tử `M` thỏa mãn
    `1 ≤ Δ := 2^(s - 1) - g M` và `(2m - 1) Δ ≤ M`, trên toàn bộ miền `0 ≤ r < q = 2γ₂m + 1`,
    tử số Barrett bị chặn bởi `2 g m M + 2^(s - 1)` và kết quả trùng khít với `decomposeParamZ`. -/
theorem barrettDecomposeZ_eq_decomposeParamZ (g m M : ℤ) (s : ℕ) (r : ℤ)
    (hg : 1 ≤ g) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (hΔ_pos : 1 ≤ (2 : ℤ) ^ (s - 1) - g * M)
    (hΔ_bound : (2 * m - 1) * ((2 : ℤ) ^ (s - 1) - g * M) ≤ M)
    (hr_lo : 0 ≤ r) (hr_hi : r < 2 * (128 * g) * m + 1) :
    0 ≤ ((r + 127) / 128) * M + (2 : ℤ) ^ (s - 1) ∧
    ((r + 127) / 128) * M + (2 : ℤ) ^ (s - 1) ≤ 2 * g * m * M + (2 : ℤ) ^ (s - 1) ∧
    barrettDecomposeZ (128 * g) m M s r = decomposeParamZ (128 * g) m r := by
  set Δ := (2 : ℤ) ^ (s - 1) - g * M
  set h2 : ℤ := (2 : ℤ) ^ (s - 1)
  have hh2_pos : 1 ≤ h2 := by
    dsimp [h2]
    exact one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  have hpow_s : (2 : ℤ) ^ s = 2 * h2 := by
    have hs_eq : s = (s - 1) + 1 := by omega
    rw [hs_eq, pow_succ']
  have hM_pos : 1 ≤ M := by
    have : 3 ≤ 2 * m - 1 := by omega
    have : 3 * 1 ≤ (2 * m - 1) * Δ := mul_le_mul this hΔ_pos (by omega) (by omega)
    omega
  set a1 := (r + 127) / 128
  have ha1_div : (r + 127) % 128 + 128 * a1 = r + 127 := Int.emod_add_mul_ediv (r + 127) 128
  have hu_lo : 0 ≤ (r + 127) % 128 := Int.emod_nonneg _ (by omega)
  have hu_hi : (r + 127) % 128 < 128 := Int.emod_lt_of_pos _ (by omega)
  have ha1_lo : 0 ≤ a1 := by omega
  have ha1_hi : a1 ≤ 2 * g * m := by
    by_contra hgt
    have hge : 2 * g * m + 1 ≤ a1 := by omega
    have hmul : 128 * (2 * g * m + 1) ≤ 128 * a1 :=
      mul_le_mul_of_nonneg_left hge (by omega)
    linarith
  have hnum_lo : 0 ≤ a1 * M + h2 := by
    have : 0 ≤ a1 * M := mul_nonneg ha1_lo (by omega)
    omega
  have hnum_hi : a1 * M + h2 ≤ 2 * g * m * M + h2 := by
    have : a1 * M ≤ (2 * g * m) * M := mul_le_mul_of_nonneg_right ha1_hi (by omega)
    linarith
  set Q := (a1 + g - 1) / (2 * g)
  have hQ_div : (a1 + g - 1) % (2 * g) + 2 * g * Q = a1 + g - 1 :=
    Int.emod_add_mul_ediv (a1 + g - 1) (2 * g)
  have hv_lo : 0 ≤ (a1 + g - 1) % (2 * g) := Int.emod_nonneg _ (by omega)
  have hv_hi : (a1 + g - 1) % (2 * g) < 2 * g := Int.emod_lt_of_pos _ (by omega)
  have hQ_lo : 0 ≤ Q := by
    by_contra hlt
    have hle : Q ≤ -1 := by omega
    have hmul : (2 * g) * Q ≤ (2 * g) * (-1) := mul_le_mul_of_nonneg_left hle (by omega)
    linarith
  have hQ_hi : Q ≤ m := by
    by_contra hgt
    have hge : m + 1 ≤ Q := by omega
    have hmul : (2 * g) * (m + 1) ≤ (2 * g) * Q := mul_le_mul_of_nonneg_left hge (by omega)
    linarith
  have hgM : g * M = h2 - Δ := by dsimp [Δ]; ring
  have hq1_bounds : Q * (2 * h2) ≤ a1 * M + h2 ∧ a1 * M + h2 < (Q + 1) * (2 * h2) := by
    by_cases hQ0 : Q = 0
    · rw [hQ0] at hQ_div ⊢
      have ha1_le_g : a1 ≤ g := by linarith
      have ha1M_le : a1 * M ≤ g * M := mul_le_mul_of_nonneg_right ha1_le_g (by omega)
      refine ⟨by linarith, by linarith⟩
    · have hQ1 : 1 ≤ Q := by omega
      have ha1_ge : (2 * Q - 1) * g + 1 ≤ a1 := by linarith
      have ha1_le : a1 ≤ (2 * Q + 1) * g := by linarith
      have hmul_ge : ((2 * Q - 1) * g + 1) * M ≤ a1 * M :=
        mul_le_mul_of_nonneg_right ha1_ge (by omega)
      have hmul_le : a1 * M ≤ ((2 * Q + 1) * g) * M :=
        mul_le_mul_of_nonneg_right ha1_le (by omega)
      have hΔ_Q : (2 * Q - 1) * Δ ≤ M := by
        have h2Q : 2 * Q - 1 ≤ 2 * m - 1 := by omega
        have := mul_le_mul_of_nonneg_right h2Q (by omega : 0 ≤ Δ)
        linarith
      have hΔ_pos_Q : 1 ≤ (2 * Q + 1) * Δ := by
        have : 3 ≤ 2 * Q + 1 := by omega
        have := mul_le_mul this hΔ_pos (by omega) (by omega)
        omega
      have hid_lo : ((2 * Q - 1) * g + 1) * M + h2 = Q * (2 * h2) + M - (2 * Q - 1) * Δ := by
        calc
          ((2 * Q - 1) * g + 1) * M + h2
            = (2 * Q - 1) * (g * M) + M + h2 := by ring
          _ = (2 * Q - 1) * (h2 - Δ) + M + h2 := by rw [hgM]
          _ = Q * (2 * h2) + M - (2 * Q - 1) * Δ := by ring
      have hid_hi : ((2 * Q + 1) * g) * M + h2 = (Q + 1) * (2 * h2) - (2 * Q + 1) * Δ := by
        calc
          ((2 * Q + 1) * g) * M + h2
            = (2 * Q + 1) * (g * M) + h2 := by ring
          _ = (2 * Q + 1) * (h2 - Δ) + h2 := by rw [hgM]
          _ = (Q + 1) * (2 * h2) - (2 * Q + 1) * Δ := by ring
      refine ⟨by linarith, by linarith⟩
  have hq1_eq : (a1 * M + h2) / ((2 : ℤ) ^ s) = Q := by
    rw [hpow_s]
    set rem := (a1 * M + h2) - Q * (2 * h2)
    have hrem_lo : 0 ≤ rem := by dsimp [rem]; linarith
    have hrem_hi : rem < 2 * h2 := by dsimp [rem]; linarith
    have hsplit : a1 * M + h2 = rem + (2 * h2) * Q := by dsimp [rem]; ring
    rw [hsplit, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hrem_lo hrem_hi, zero_add]
  have hr_rem_lo : -(128 * g) + 1 ≤ r - 2 * (128 * g) * Q := by linarith
  have hr_rem_hi : r - 2 * (128 * g) * Q ≤ 128 * g := by linarith
  refine ⟨hnum_lo, hnum_hi, ?_⟩
  unfold barrettDecomposeZ
  dsimp only
  change (let r1 := if (a1 * M + h2) / (2 : ℤ) ^ s = m then 0 else (a1 * M + h2) / (2 : ℤ) ^ s;
    let u0 := r - 2 * (128 * g) * r1;
    let r0 := if (2 * (128 * g) * m + 1 - 1) / 2 < u0 then u0 - (2 * (128 * g) * m + 1) else u0;
    (r1, r0)) = decomposeParamZ (128 * g) m r
  rw [hq1_eq]
  have hhalf_q : (2 * (128 * g) * m + 1 - 1) / 2 = 128 * g * m := by
    have h2gm : 2 * (128 * g) * m + 1 - 1 = (128 * g * m) * 2 := by ring
    rw [h2gm, Int.mul_ediv_cancel _ (by omega)]
  rw [hhalf_q]
  have hgm_ge : 2 ≤ g * m := by
    have := mul_le_mul hg hm (by omega) (by omega)
    linarith
  by_cases hQm : Q = m
  · subst hQm
    simp only [↓reduceIte, mul_zero, sub_zero]
    have hr_gt_half : 128 * g * Q < r := by
      have : 128 * g ≤ 128 * g * (Q - 1) := by
        have : 1 ≤ Q - 1 := by omega
        have := mul_le_mul_of_nonneg_left this (by omega : 0 ≤ 128 * g)
        linarith
      linarith
    split_ifs
    symm
    exact decomposeParamZ_unique (by omega) hm (by omega) (by omega)
      (by linarith) (by linarith) (fun _ => rfl) ⟨1, by ring⟩
  · have hQ_lt : Q < m := by omega
    simp only [hQm, ↓reduceIte]
    have hu0_le_half : ¬ (128 * g * m < r - 2 * (128 * g) * Q) := by
      have : 128 * g ≤ 128 * g * m := by
        have := mul_le_mul_of_nonneg_left hm (by omega : 0 ≤ 128 * g)
        linarith
      omega
    split_ifs
    symm
    exact decomposeParamZ_unique (by omega) hm hQ_lo hQ_lt
      (by linarith) hr_rem_hi (by omega) ⟨0, by ring⟩

/-- Kiểm chứng bằng máy cho cả 5 ước số `m ∈ {44, 16, 11, 8, 6}` trên `q = 8,380,417`:
    trên mọi `0 ≤ r < 8,380,417`, phép chia Barrett 32-bit không bao giờ tràn thanh ghi có dấu
    `int32_t` (`< 2^31`) và cho đầu ra trùng khớp 100% với `decomposeParamZ`. -/
theorem barrettDecompose_five_divisors_q23 (r : ℤ) (hr0 : 0 ≤ r) (hr1 : r < 8380417) :
    (((r + 127) / 128) * 11275 + (2 : ℤ) ^ 23 < 2 ^ 31 ∧
      barrettDecomposeZ 95232 44 11275 24 r = decomposeParamZ 95232 44 r) ∧
    (((r + 127) / 128) * 1025 + (2 : ℤ) ^ 21 < 2 ^ 31 ∧
      barrettDecomposeZ 261888 16 1025 22 r = decomposeParamZ 261888 16 r) ∧
    (((r + 127) / 128) * 11275 + (2 : ℤ) ^ 25 < 2 ^ 31 ∧
      barrettDecomposeZ 380928 11 11275 26 r = decomposeParamZ 380928 11 r) ∧
    (((r + 127) / 128) * 1025 + (2 : ℤ) ^ 22 < 2 ^ 31 ∧
      barrettDecomposeZ 523776 8 1025 23 r = decomposeParamZ 523776 8 r) ∧
    (((r + 127) / 128) * 3075 + (2 : ℤ) ^ 24 < 2 ^ 31 ∧
      barrettDecomposeZ 698368 6 3075 25 r = decomposeParamZ 698368 6 r) := by
  have h44 := barrettDecomposeZ_eq_decomposeParamZ 744 44 11275 24 r
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr0 (by norm_num; exact hr1)
  have h16 := barrettDecomposeZ_eq_decomposeParamZ 2046 16 1025 22 r
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr0 (by norm_num; exact hr1)
  have h11 := barrettDecomposeZ_eq_decomposeParamZ 2976 11 11275 26 r
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr0 (by norm_num; exact hr1)
  have h8 := barrettDecomposeZ_eq_decomposeParamZ 4092 8 1025 23 r
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr0 (by norm_num; exact hr1)
  have h6 := barrettDecomposeZ_eq_decomposeParamZ 5456 6 3075 25 r
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr0 (by norm_num; exact hr1)
  norm_num at h44 h16 h11 h8 h6 ⊢
  exact ⟨⟨by linarith [h44.2.1], h44.2.2⟩, ⟨by linarith [h16.2.1], h16.2.2⟩,
    ⟨by linarith [h11.2.1], h11.2.2⟩, ⟨by linarith [h8.2.1], h8.2.2⟩,
    ⟨by linarith [h6.2.1], h6.2.2⟩⟩

end MathResearch.RomM5Support
