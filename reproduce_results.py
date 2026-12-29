#!/usr/bin/env python3
# -*- coding: utf-8 -*-
# Chuong trinh kiem chung toan hoc doc lap cho phan tich do an toan ROM va lua chon tham so ML-DSA (ROM-M2/M3/M5).
# Tai lap toan bo ket qua dinh luong Muc 2--8 chi dung thu vien chuan Python 3:
#   1. So hoc vanh R_{q,256} & R_{q,512}, NTT_512 == 2xNTT_256 == BaseMul_256 (0 B ROM moi),
#      phep chia Barrett 32-bit cho 5 uoc so m in {44, 16, 11, 8, 6}, SampleInBall_{n,tau},
#      HintBitPack/HintBitUnpack 4 cong sEF-CMA, vi du Muc 2--6 va chu trinh ky nhi phan khep kin;
#   2. Kiem chuan Core-SVP 21/21 thuc the MSIS (Est_S2), MLWE (uSVP & lai doi ngau), CRT 670 chu so,
#      can duoi Chernoff va do an toan ROM hop thanh 1-RO & 2-RO (cung 3 cau hinh q_H = 2^64);
#   3. Kiem chung ho 58/53 so nguyen to Solinas/Crandall NTT, phan bo bit 19..30, Vi du Lucas q23/q26,
#      chung minh may tinh vo nghiem & cuc tieu toan cuc (nhan cheo nguyen & lam tron co huong) cho toan bo
#      Bang 11 va chuoi cuc tieu don dieu 23..30 bit [32759..38798] tren P_Sol^(1024);
#   4. Kiem toan 7/7 bo tham so truoc hai rao can loc mo-dun luong tu nam 2026 (Bang 13).

import functools
import hashlib
import itertools
import math
import random
import statistics
import time
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext
from fractions import Fraction
from math import comb

# Độ chính xác mặc định 670 chữ số thập phân (~2225 bit) cho phân phối khuyết hạng CRT
getcontext().prec = 670

# ==============================================================================
# KHỐI 1: SỐ HỌC VÀNH R_{q,256} & R_{q,512}, CẦU NỐI 2xNTT_256 & ĐÓNG GÓI ROM-M5
# ==============================================================================

Q_STD = 8380417
ZETA_512_STD = 1753
ZETA_1024_STD = 2217225


def mods_sym(r: int, alpha: int) -> int:
    # Phép lấy dư đối xứng r mod^+- alpha thuộc (-alpha/2, alpha/2].
    rem = r % alpha
    return rem if rem <= alpha // 2 else rem - alpha


def power2round_q(r: int, d: int, q: int = Q_STD) -> tuple[int, int]:
    # Phân rã khóa công khai r = r1 * 2^d + r0 (mod q) với r0 thuộc (-2^(d-1), 2^(d-1)].
    r %= q
    r0 = mods_sym(r, 1 << d)
    return (r - r0) >> d, r0


def decompose_q(r: int, alpha: int, q: int = Q_STD) -> tuple[int, int]:
    # Phân rã phần bit cao và phần bit thấp có cuốn biên mô-đun q - 1 (Mục 3.2).
    if not (0 <= r < q):
        r %= q
    r0 = r % alpha
    if r0 > (alpha >> 1):
        r0 -= alpha
    if r - r0 == q - 1:
        return 0, r0 - 1
    return (r - r0) // alpha, r0


def make_hint_q(z: int, r: int, alpha: int, q: int = Q_STD) -> int:
    # Tạo bit gợi ý phát hiện tràn biên phần bit cao khi cộng nhiễu nhỏ z (Mục 3.2).
    return 1 if decompose_q(r, alpha, q)[0] != decompose_q(r + z, alpha, q)[0] else 0


def use_hint_q(h: int, r: int, alpha: int, q: int = Q_STD) -> int:
    # Khôi phục phần bit cao từ bit gợi ý h thuộc {0, 1} trên Z_m với m = (q-1)/alpha.
    m = (q - 1) // alpha
    r1, r0 = decompose_q(r, alpha, q)
    if h == 0:
        return r1
    return (r1 + 1) % m if r0 > 0 else (r1 - 1) % m


def verify_barrett_decompose_32bit() -> None:
    # Kiểm chứng phép chia Barrett int32_t không rẽ nhánh cho cả 5 ước số m thuộc {44, 16, 11, 8, 6}.
    barrett_specs = ((44, 11275, 24), (16, 1025, 22), (11, 11275, 26), (8, 1025, 23), (6, 3075, 25))
    assert all(((128 + u) >> 7) == 1 for u in range(128))
    for m, mm, sm in barrett_specs:
        assert (Q_STD - 1) % (2 * m) == 0
        g2 = (Q_STD - 1) // (2 * m)
        alpha = 2 * g2
        assert g2 % 128 == 0
        gm = g2 // 128
        half_s = 1 << (sm - 1)
        # (a) Bất đẳng thức đủ đại số bảo đảm khớp trên toàn bộ Z_q và không tràn thanh ghi có dấu int32_t
        delta_m = half_s - gm * mm
        assert 1 <= delta_m and (2 * m - 1) * delta_m <= mm
        assert 65472 * mm + half_s < (1 << 31)
        mm_prev = ((1 << (sm - 2)) - 1) // gm
        assert mm_prev <= 0 or (2 * m - 1) * ((1 << (sm - 2)) - gm * mm_prev) > mm_prev

        # (b) Quét vét cạn 100% toàn bộ 65,473 lớp tương đương a1 = (r + 127) >> 7 thuộc [0, 65,472]
        decomp = decompose_q
        q_std = Q_STD
        half_qm1 = (q_std - 1) // 2
        a1_wrap = 65473 - gm
        assert 128 * a1_wrap - 127 == q_std - g2 and 128 * 65472 == q_std - 1
        covered = 0
        for a1 in range(65473):
            r_lo = 0 if a1 == 0 else (a1 << 7) - 127
            r_hi = a1 << 7
            assert ((r_lo + 127) >> 7) == a1 and ((r_hi + 127) >> 7) == a1
            covered += r_hi - r_lo + 1
            r1_raw = (a1 * mm + half_s) >> sm
            wmask = (m - 1 - r1_raw) >> 31
            r1 = r1_raw & (~wmask)
            if a1 >= a1_wrap:
                assert r1_raw == m and wmask == -1 and r1 == 0
            exp_r1_lo, exp_r0_lo = decomp(r_lo, alpha, q_std)
            exp_r1_hi, exp_r0_hi = decomp(r_hi, alpha, q_std)
            assert exp_r1_lo == exp_r1_hi == r1 and exp_r0_hi - exp_r0_lo == r_hi - r_lo
            for r, exp_r0 in ((r_lo, exp_r0_lo), (r_hi, exp_r0_hi)):
                r0_wrap = r - r1 * alpha - (wmask & q_std)
                u0 = r - r1 * alpha
                r0_center = u0 - (((half_qm1 - u0) >> 31) & q_std)
                assert r0_wrap == exp_r0 and r0_center == exp_r0
        assert covered == q_std


def _bitrev(x: int, bits: int) -> int:
    # Đảo ngược thứ tự m = bits bit phục vụ bảng hằng số twiddle NTT 2^m điểm.
    res = 0
    for _ in range(bits):
        res = (res << 1) | (x & 1)
        x >>= 1
    return res


_ZETAS_256 = [pow(ZETA_512_STD, _bitrev(k, 8), Q_STD) for k in range(256)]
_ZETAS_512 = [pow(ZETA_1024_STD, _bitrev(k, 9), Q_STD) for k in range(512)]
_OUTER_OMEGAS_512 = [pow(ZETA_1024_STD, 2 * _bitrev(i, 8) + 1, Q_STD) for i in range(256)]
_INV_256 = pow(256, -1, Q_STD)
_INV_512 = pow(512, -1, Q_STD)
_INV_2 = (Q_STD + 1) // 2


def ntt_radix2(poly: list[int], n: int) -> list[int]:
    # Biến đổi NTT Cooley--Tukey log_2(n) tầng cho n thuộc {256, 512} trên F_q.
    zetas = _ZETAS_256 if n == 256 else _ZETAS_512
    a = [x % Q_STD for x in poly]
    idx, length = 0, n // 2
    while length >= 1:
        for start in range(0, n, 2 * length):
            idx += 1
            z = zetas[idx]
            for j in range(start, start + length):
                t = (z * a[j + length]) % Q_STD
                a[j + length] = (a[j] - t) % Q_STD
                a[j] = (a[j] + t) % Q_STD
        length >>= 1
    return a


def intt_radix2(hat_a: list[int], n: int) -> list[int]:
    # Biến đổi ngược INTT Gentleman--Sande log_2(n) tầng cho n thuộc {256, 512} trên F_q.
    zetas = _ZETAS_256 if n == 256 else _ZETAS_512
    inv_n = _INV_256 if n == 256 else _INV_512
    a = [x % Q_STD for x in hat_a]
    idx, length = n, 1
    while length < n:
        for start in range(0, n, 2 * length):
            idx -= 1
            z_neg = -zetas[idx]
            for j in range(start, start + length):
                t = a[j]
                a[j] = (t + a[j + length]) % Q_STD
                a[j + length] = (z_neg * (t - a[j + length])) % Q_STD
        length <<= 1
    return [(x * inv_n) % Q_STD for x in a]


def ntt_512_via_dual_256(poly: list[int]) -> list[int]:
    # Thực thi NTT_512 bằng cách tách chẵn--lẻ gọi 2 lõi cứng NTT_256 cộng 256 phép bướm ngoài.
    u_hat = ntt_radix2(poly[0::2], 256)
    v_hat = ntt_radix2(poly[1::2], 256)
    out = [0] * 512
    for i in range(256):
        t = (_OUTER_OMEGAS_512[i] * v_hat[i]) % Q_STD
        out[2 * i] = (u_hat[i] + t) % Q_STD
        out[2 * i + 1] = (u_hat[i] - t) % Q_STD
    return out


def intt_512_via_dual_256(hat_f: list[int]) -> list[int]:
    # Thực thi INTT_512 nghịch đảo bằng 256 phép bướm ngoài Gentleman--Sande và 2 lõi INTT_256.
    u_hat, v_hat = [0] * 256, [0] * 256
    for i in range(256):
        f0, f1 = hat_f[2 * i], hat_f[2 * i + 1]
        u_hat[i] = (_INV_2 * (f0 + f1)) % Q_STD
        v_hat[i] = (_INV_2 * pow(_OUTER_OMEGAS_512[i], -1, Q_STD) * (f0 - f1)) % Q_STD
    f_even = intt_radix2(u_hat, 256)
    f_odd = intt_radix2(v_hat, 256)
    out = [0] * 512
    out[0::2] = f_even
    out[1::2] = f_odd
    return out


def poly_mul_ntt(f: list[int], g: list[int], n: int) -> list[int]:
    # Nhân đa thức phản tuần hoàn modulo (x^n + 1, q) qua miền NTT.
    fh, gh = ntt_radix2(f, n), ntt_radix2(g, n)
    return intt_radix2([(fh[i] * gh[i]) % Q_STD for i in range(n)], n)


def poly_mul_512_basemul_256(f: list[int], g: list[int], karatsuba: bool = False) -> tuple[list[int], int]:
    # Phương án C (Mục 7.6, BaseMul Mục 2.3): Nhân trên R_{q,512} chỉ dùng NTT_256/INTT_256 và _ZETAS_256[128..255] (0 B ROM mới).
    fe, fo = ntt_radix2(f[0::2], 256), ntt_radix2(f[1::2], 256)
    ge, go = ntt_radix2(g[0::2], 256), ntt_radix2(g[1::2], 256)
    we, wo = [0] * 256, [0] * 256
    fq_muls = 0
    for m in range(128):
        z = _ZETAS_256[128 + m]
        for p, gam in ((0, z), (1, Q_STD - z)):
            i = 2 * m + p
            u0, v0, u1, v1 = fe[i], fo[i], ge[i], go[i]
            if karatsuba:
                p0, p1 = (u0 * u1) % Q_STD, (v0 * v1) % Q_STD
                p2 = (((u0 + v0) % Q_STD) * ((u1 + v1) % Q_STD)) % Q_STD
                we[i] = (p0 + (gam * p1) % Q_STD) % Q_STD
                wo[i] = (p2 - p0 - p1) % Q_STD
                fq_muls += 4
            else:
                p0, p1 = (u0 * u1) % Q_STD, (v0 * v1) % Q_STD
                we[i] = (p0 + (gam * p1) % Q_STD) % Q_STD
                wo[i] = ((u0 * v1) % Q_STD + (v0 * u1) % Q_STD) % Q_STD
                fq_muls += 5
    out = [0] * 512
    out[0::2], out[1::2] = intt_radix2(we, 256), intt_radix2(wo, 256)
    return out, fq_muls


def sample_in_ball_gen(c_tilde: bytes, n: int, tau: int) -> list[int]:
    # Thuật toán SampleInBall_{n,tau} tổng quát cho n = 2^m (m >= 1) và 1 <= tau <= n (Mục 2.3).
    assert n >= 2 and (n & (n - 1)) == 0 and 1 <= tau <= n
    m_bits = n.bit_length() - 1
    idx_bytes = (m_bits + 7) // 8
    idx_mask = n - 1
    sign_bytes = max(8, (tau + 7) // 8) if (n == 256 and tau <= 64) else (tau + 7) // 8
    buf_len = sign_bytes + 512 * idx_bytes
    buf = hashlib.shake_256(c_tilde).digest(buf_len)
    sign_int = int.from_bytes(buf[:sign_bytes], "little")
    pos = sign_bytes
    c = [0] * n
    for k_step in range(tau):
        i = n - tau + k_step
        while True:
            if pos + idx_bytes > len(buf):
                buf_len *= 2
                buf = hashlib.shake_256(c_tilde).digest(buf_len)
            word = int.from_bytes(buf[pos : pos + idx_bytes], "little")
            pos += idx_bytes
            j = word & idx_mask
            if j <= i:
                break
        c[i] = c[j]
        c[j] = -1 if ((sign_int >> k_step) & 1) else 1
    return c


def bitpack_unsigned(vals: list[int], width: int) -> bytes:
    # Đóng gói luồng số nguyên không dấu độ rộng width bit theo thứ tự bit thấp trước.
    acc, total_bits = 0, 0
    for v in vals:
        assert 0 <= v < (1 << width)
        acc |= v << total_bits
        total_bits += width
    return acc.to_bytes((total_bits + 7) // 8, "little")


def bitunpack_unsigned(buf: bytes, count: int, width: int) -> list[int] | None:
    # Giải mã chính tắc count số nguyên width-bit; từ chối nếu các bit đệm cao khác 0.
    total_bits = count * width
    exp_bytes = (total_bits + 7) // 8
    if len(buf) != exp_bytes:
        return None
    acc = int.from_bytes(buf, "little")
    if (acc >> total_bits) != 0:
        return None
    mask = (1 << width) - 1
    return [(acc >> (i * width)) & mask for i in range(count)]


def bitpack_signed_z(z_polys: list[list[int]], n: int, ug1: int) -> bytes:
    # Đóng gói song ánh phản hồi z thuộc [-gamma_1 + 1, gamma_1] theo bù dịch gamma_1 - z.
    g1 = 1 << ug1
    z_bits = 1 + ug1
    assert (n * z_bits) % 8 == 0
    out = []
    for zp in z_polys:
        assert len(zp) == n and all(-g1 + 1 <= v <= g1 for v in zp)
        out.append(bitpack_unsigned([g1 - v for v in zp], z_bits))
    return b"".join(out)


def bitunpack_signed_z(
    buf: bytes, n: int, l: int, ug1: int, beta: int | None = None
) -> list[list[int]] | None:
    # Giải đóng gói song ánh z_packed và kiểm tra điều kiện chuẩn vô cùng ||z||_inf < gamma_1 - beta.
    g1 = 1 << ug1
    z_bits = 1 + ug1
    if (n * z_bits) % 8 != 0:
        return None
    poly_bytes = (n * z_bits) // 8
    if len(buf) != l * poly_bytes:
        return None
    z_polys = []
    for j in range(l):
        unp = bitunpack_unsigned(buf[j * poly_bytes : (j + 1) * poly_bytes], n, z_bits)
        if unp is None:
            return None
        zj = [g1 - u_val for u_val in unp]
        if beta is not None and any(abs(v) >= g1 - beta for v in zj):
            return None
        z_polys.append(zj)
    return z_polys


def hint_bit_pack_gen(h_polys: list[list[int]], n: int, omega: int) -> bytes:
    # Đóng gói chính tắc HintBitPack_{n,k,omega} dùng chỉ số m = log_2(n) bit (Mục 3.3).
    assert 1 <= omega <= 255
    m_bits = n.bit_length() - 1
    slots = [0] * omega
    ptrs = []
    cursor = 0
    for poly in h_polys:
        assert len(poly) == n
        for idx, bit in enumerate(poly):
            if bit != 0:
                assert bit == 1 and cursor < omega
                slots[cursor] = idx
                cursor += 1
        ptrs.append(cursor)
    return bitpack_unsigned(slots, m_bits) + bytes(ptrs)


def hint_bit_unpack_gen(buf: bytes, n: int, k: int, omega: int) -> list[list[int]] | None:
    # Giải mã chính tắc HintBitUnpack_{n,k,omega} với 4 điều kiện kiểm tra chống giả mạo sEF-CMA.
    m_bits = n.bit_length() - 1
    idx_bytes = (omega * m_bits + 7) // 8
    if len(buf) != idx_bytes + k:
        return None
    slots = bitunpack_unsigned(buf[:idx_bytes], omega, m_bits)
    if slots is None:
        return None
    ptrs = list(buf[idx_bytes:])
    h_polys = [[0] * n for _ in range(k)]
    prev_p = 0
    for i in range(k):
        p_i = ptrs[i]
        if p_i < prev_p or p_i > omega:
            return None
        for j in range(prev_p, p_i):
            if slots[j] >= n or (j > prev_p and slots[j - 1] >= slots[j]):
                return None
            h_polys[i][slots[j]] = 1
        prev_p = p_i
    for j in range(prev_p, omega):
        if slots[j] != 0:
            return None
    return h_polys


# ==============================================================================
# KHỐI 2: BỘ ƯỚC LƯỢNG CORE-SVP XÉT LƯỢC BỎ HÀNG EST_S2 CHO MLWE & MSIS ĐẲNG HƯỚNG
# ==============================================================================

B_MAX = 4800
LOG2_SIEVE_CAP = 0.5 * math.log2(4.0 / 3.0)


def _build_log2_delta0(max_b: int) -> list[float]:
    arr = [0.0] * (max_b + 1)
    for b in range(50, max_b + 1):
        log2_term = (math.log2(math.pi * b) / b) + math.log2(b / (2.0 * math.pi * math.e))
        arr[b] = log2_term / (2.0 * (b - 1))
    return arr


LOG2_DELTA0 = _build_log2_delta0(B_MAX)
_HALF_LOG2_B = [0.0 if b == 0 else 0.5 * math.log2(b) for b in range(B_MAX + 1)]


def est_mlwe_coresvp(n: int, q: int, k: int, l: int, eta: int) -> tuple[int, int, float]:
    # Ước lượng Core-SVP cho MLWE: lấy cực tiểu giữa nhánh nguyên thủy uSVP và lai đối ngẫu.
    sigma = math.sqrt(((2 * eta + 1) ** 2 - 1) / 12.0)
    l2_sig = math.log2(sigma)
    log2_q = math.log2(q)
    nl1 = n * l + 1
    b_primal = B_MAX
    for m_sub in range(1, n * k + 1):
        d = m_sub + nl1
        q_term = (m_sub / d) * log2_q
        bt = b_primal - 1
        if bt < 50 or l2_sig + _HALF_LOG2_B[bt] > (2 * bt - d - 1) * LOG2_DELTA0[bt] + q_term:
            continue
        lo, hi = 50, bt
        while lo < hi:
            b = (lo + hi) // 2
            if l2_sig + _HALF_LOG2_B[b] <= (2 * b - d - 1) * LOG2_DELTA0[b] + q_term:
                hi = b
            else:
                lo = b + 1
        b_primal = lo

    lo_d, hi_d = 50, b_primal
    log2_2eta1 = math.log2(2 * eta + 1)
    c_pi = (4.0 * (math.pi ** 2)) / math.log(2.0)
    sig_q = sigma / q
    while lo_d < hi_d:
        b = (lo_d + hi_d) // 2
        ld0 = LOG2_DELTA0[b]
        ok = False
        cap_sieve = LOG2_SIEVE_CAP * b
        cap_tot = 0.292 * b
        max_z = min(n * l - 8, int(cap_tot / log2_2eta1))
        for z_h in range(0, max_z + 1):
            rem_n = n * l - z_h
            w_min, w_max = max(b, rem_n + 16), n * k + rem_n
            if w_min > w_max:
                continue
            w_opt = min(w_max, max(w_min, int(round(math.sqrt(rem_n * log2_q / ld0)))))
            w_cands = {w_min, w_max} | {min(w_max, max(w_min, w_opt + dw)) for dw in range(-6, 7)}
            for w in w_cands:
                log2_lv = w * ld0 + (rem_n / w) * log2_q
                if log2_lv < 58.0:
                    tau = (2.0 ** log2_lv) * sig_q
                    if tau < 8.0:
                        log2_mreq = 2.0 + c_pi * (tau * tau)
                        if log2_mreq <= cap_sieve and z_h * log2_2eta1 + log2_mreq <= cap_tot:
                            ok = True
                            break
            if ok:
                break
        if ok:
            hi_d = b
        else:
            lo_d = b + 1
    return b_primal, lo_d, 0.292 * min(b_primal, lo_d)


def est_iso_msis_s2(n: int, q: int, k: int, l_cols: int, b_inf: int) -> tuple[float, int, float, int]:
    # Bộ ước lượng MSIS đẳng hướng xét lược bỏ hàng Est_S2 (quét m_drop = 0, l_punc < q và m_drop = nk).
    assert 0 < b_inf and 2 * b_inf + 1 < q
    nk, nl = n * k, n * l_cols
    d_max = nk + nl
    log2_q = math.log2(q)
    sq2 = math.sqrt(2.0)
    log2_q_prob = math.log2((2.0 * b_inf + 1.0) / q)

    def max_log2_p_m0(b: int) -> float:
        ld0 = LOG2_DELTA0[b]
        best = -1e18
        for w in range(max(b, nk + 1), d_max + 1):
            sig = (2.0 ** (w * ld0 + (nk * log2_q) / w)) / math.sqrt(w)
            p1 = math.erf(b_inf / (sq2 * sig))
            if p1 > 0.0:
                val = w * math.log2(p1)
                if val > best:
                    best = val
        return best

    lo, hi = 50, min(B_MAX, d_max)
    while lo < hi:
        mid = (lo + hi) // 2
        if max_log2_p_m0(mid) >= -LOG2_SIEVE_CAP * mid:
            hi = mid
        else:
            lo = mid + 1
    b_m0 = lo

    def best_for_md(b: int, md: int) -> float:
        ld0 = LOG2_DELTA0[b]
        hp = nk - md
        disc = log2_q * (log2_q - 4.0 * hp * ld0)
        if disc <= 0.0:
            return -1e18
        sq_d = math.sqrt(disc)
        w_lo = max(b, hp + 1, int(math.floor((log2_q - sq_d) / (2.0 * ld0))) + 1)
        w_hi = min(hp + nl, int(math.ceil((log2_q + sq_d) / (2.0 * ld0))) - 1)
        while w_lo <= w_hi and w_lo * ld0 + (hp * log2_q) / w_lo >= log2_q:
            w_lo += 1
        while w_hi >= w_lo and w_hi * ld0 + (hp * log2_q) / w_hi >= log2_q:
            w_hi -= 1
        if w_lo > w_hi:
            return -1e18

        def ew(w: int) -> float:
            l2_ell = w * ld0 + (hp * log2_q) / w
            if l2_ell >= log2_q:
                return -1e18
            sig = (2.0 ** l2_ell) / math.sqrt(w)
            p1 = math.erf(b_inf / (sq2 * sig))
            return -1e18 if p1 <= 0.0 else md * log2_q_prob + w * math.log2(p1)

        tl, th = w_lo, w_hi
        while th - tl > 4:
            m1, m2 = tl + (th - tl) // 3, th - (th - tl) // 3
            if ew(m1) < ew(m2):
                tl = m1 + 1
            else:
                th = m2 - 1
        return max(ew(wc) for wc in range(tl, th + 1))

    def feasible_punctured(b: int) -> tuple[bool, int]:
        ld0 = LOG2_DELTA0[b]
        cap = -LOG2_SIEVE_CAP * b
        max_md = min(nk - 1, int(math.floor(cap / log2_q_prob)))
        min_md = max(1, nk - int(math.ceil(log2_q / (4.0 * ld0))))
        for md in range(min_md, max_md + 1):
            if best_for_md(b, md) >= cap:
                return True, md
        return False, 0

    lo_q, hi_q = 50, min(B_MAX, d_max)
    best_md = 0
    while lo_q < hi_q:
        mid = (lo_q + hi_q) // 2
        ok, md_w = feasible_punctured(mid)
        if ok:
            hi_q, best_md = mid, md_w
        else:
            lo_q = mid + 1
    b_qb = lo_q
    guess_bits = -nk * log2_q_prob
    m0_bits, qb_bits = 0.292 * b_m0, 0.292 * b_qb
    return min(m0_bits, qb_bits, guess_bits), b_m0, qb_bits, best_md


# ==============================================================================
# KHỐI 3: PHÂN PHỐI KHUYẾT HẠNG CRT, CẬN HAI TIÊN TRI & VÒNG KÝ TRÊN R_{q,512}
# ==============================================================================

_CRT_CACHE: dict[tuple[int, int, int, int], tuple[list[Decimal], list[Decimal]]] = {}
_F80_CTX = Context(prec=84, rounding=ROUND_FLOOR)
_C80_CTX = Context(prec=84, rounding=ROUND_CEILING)
_LN2_LO = _F80_CTX.ln(Decimal(2))
_LN2_HI = _C80_CTX.ln(Decimal(2))


def _decimal_log2_lower(x: Decimal) -> float:
    # Cận dưới toán học nghiêm ngặt cho log_2(x) dùng ngữ cảnh Decimal 84 chữ số có hướng.
    if x <= 0:
        return -1e9
    x_lo = _F80_CTX.create_decimal(x)
    if x_lo <= 0:
        return -1e9
    ln_x = _F80_CTX.ln(x_lo)
    q_log2 = _F80_CTX.divide(ln_x, _LN2_HI if ln_x >= 0 else _LN2_LO)
    return math.nextafter(math.nextafter(float(q_log2), -math.inf), -math.inf)


def _decimal_log2_upper(x: Decimal) -> float:
    # Cận trên toán học nghiêm ngặt cho log_2(x) (x > 0) dùng ngữ cảnh Decimal 84 chữ số có hướng.
    if x <= 0:
        return -1e9
    x_hi = _C80_CTX.create_decimal(x)
    ln_x = _C80_CTX.ln(x_hi)
    q_log2 = _C80_CTX.divide(ln_x, _LN2_LO if ln_x >= 0 else _LN2_HI)
    return math.nextafter(math.nextafter(float(q_log2), math.inf), math.inf)


def _log2_ratio_lb(num_i: int, den_i: int) -> float:
    # Cận dưới IEEE-754 nghiêm ngặt cho log_2(num_i / den_i) với hai số nguyên dương < 2^53.
    q_lo = math.nextafter(float(num_i) / float(den_i), 0.0)
    return math.nextafter(math.nextafter(math.log2(q_lo), -math.inf), -math.inf)


@functools.lru_cache(maxsize=4096)
def _log2_pi0_lower(q_cand: int, l: int, n: int) -> float:
    # Cận dưới nghiêm ngặt cho n * log_2(prod_{i=0}^{l-1} (1 - q^{i-l})) từ tử/mẫu nguyên chính xác.
    num_p0 = math.prod((q_cand ** l) - (q_cand ** i_m) for i_m in range(l))
    den_p0 = q_cand ** (l * l)
    ratio_lo = _F80_CTX.divide(_F80_CTX.create_decimal(num_p0), _C80_CTX.create_decimal(den_p0))
    return math.nextafter(n * _decimal_log2_lower(ratio_lo), -math.inf)


def min_rom_loss_crt(
    n: int, q: int, l: int, gamma1: int, gamma2: int, n_rep: float, q_s_log: int, q_h_log: int
) -> tuple[int, float]:
    # Tính cận trên có hướng phân phối khuyết hạng CRT từ tử/mẫu nguyên chính xác và bảo toàn getcontext().
    old_prec, old_round = getcontext().prec, getcontext().rounding
    try:
        prec = max(670, 260 + math.ceil(q_h_log * 1.6), l * l * 12 + 40)
        getcontext().prec = prec
        getcontext().rounding = ROUND_CEILING
        lo_ctx = Context(prec=prec, rounding=ROUND_FLOOR)
        q_int = int(q)
        qd = Decimal(q_int)
        ckey = (n, q_int, l, q_h_log)
        if ckey not in _CRT_CACHE:
            counts = []
            for s in range(l + 1):
                num_s, den_s = 1, 1
                for i in range(l - s):
                    num_s *= (q_int ** l - q_int ** i) ** 2
                    den_s *= q_int ** (l - s) - q_int ** i
                cnt_s, rem_s = divmod(num_s, den_s)
                assert rem_s == 0
                counts.append(cnt_s)
            q_l2_int = q_int ** (l * l)
            assert sum(counts) == q_l2_int
            den_ql2_lo = lo_ctx.create_decimal(q_l2_int)
            ps = [Decimal(cnt_s) / den_ql2_lo for cnt_s in counts]
            cap = min(n * l + 1, 64 + q_h_log // 4)

            def poly_mul_trunc(a_arr: list[Decimal], b_arr: list[Decimal]) -> list[Decimal]:
                out_len = min(cap, len(a_arr) + len(b_arr) - 1)
                out = [Decimal(0)] * out_len
                if a_arr is b_arr:
                    for i, ai in enumerate(a_arr):
                        if ai == 0 or 2 * i >= out_len:
                            continue
                        out[2 * i] += ai * ai
                        two_ai = ai + ai
                        for j in range(i + 1, min(len(a_arr), out_len - i)):
                            out[i + j] += two_ai * a_arr[j]
                    return out
                for i, ai in enumerate(a_arr):
                    if ai == 0 or i >= out_len:
                        continue
                    for j in range(min(len(b_arr), out_len - i)):
                        out[i + j] += ai * b_arr[j]
                return out

            pis, base, exp = [Decimal(1)], ps[:], n
            while exp > 0:
                if exp & 1:
                    pis = poly_mul_trunc(pis, base)
                exp >>= 1
                if exp > 0:
                    base = poly_mul_trunc(base, base)
            if cap <= n * l:
                ceil_ctx = Context(prec=84, rounding=ROUND_CEILING)
                floor_ctx = Context(prec=84, rounding=ROUND_FLOOR)
                f_num_int = sum(counts[s] * (q_int ** s) for s in range(l + 1))
                f_q_up = Decimal(f_num_int) / den_ql2_lo
                num_up = ceil_ctx.power(ceil_ctx.create_decimal(f_q_up), n)
                den_down = floor_ctx.power(floor_ctx.create_decimal(qd), cap)
                tail_upper = ceil_ctx.divide(num_up, den_down)
            else:
                tail_upper = Decimal(0)
            suffix_rem = [Decimal(0)] * len(pis)
            suffix_rem[-1] = tail_upper
            for idx in range(len(pis) - 2, -1, -1):
                suffix_rem[idx] = suffix_rem[idx + 1] + pis[idx + 1]
            _CRT_CACHE[ckey] = (pis, suffix_rem)

        pis, suffix_rem = _CRT_CACHE[ckey]
        c_ratio_ub = _C80_CTX.divide(Decimal(2 * gamma2 + 1), Decimal(2 * gamma1 - 1))
        log2_c = math.nextafter((n * l) * _decimal_log2_upper(c_ratio_ub), math.inf)
        qs, qh = 1 << q_s_log, 1 << q_h_log
        n_rep_dec = _C80_CTX.create_decimal(Decimal.from_float(n_rep))
        c_lin_ub = _decimal_log2_upper(
            _C80_CTX.multiply(Decimal(2 * qs * (qh + qs + 1)), n_rep_dec)
        )
        c_quad_ub = _decimal_log2_upper(
            _C80_CTX.divide(
                _C80_CTX.multiply(Decimal(qs * (qs + 1)), _C80_CTX.multiply(n_rep_dec, n_rep_dec)),
                Decimal(2),
            )
        )
        best_a, best_log2_delta = 0, 1e9
        sum_weighted = Decimal(0)
        qd_pow = Decimal(1)
        for a in range(0, len(pis) - 1):
            rem = suffix_rem[a]
            if a > 0:
                qd_pow *= qd
            sum_weighted += pis[a] * qd_pow
            if rem >= 1:
                continue
            one_minus_rem = lo_ctx.subtract(Decimal(1), rem)
            log2_da = _decimal_log2_upper(rem) if rem > 0 else -1e9
            log2_eps = math.nextafter(
                math.nextafter(log2_c - _decimal_log2_lower(one_minus_rem), math.inf)
                + _decimal_log2_upper(sum_weighted),
                math.inf,
            )
            t1 = math.nextafter(c_lin_ub + log2_eps, math.inf)
            t2 = math.nextafter(c_quad_ub + log2_eps, math.inf)
            m_top = max(t1, t2, log2_da)
            s_top = math.nextafter(
                math.nextafter(
                    math.nextafter(2.0 ** (t1 - m_top), math.inf)
                    + math.nextafter(2.0 ** (t2 - m_top), math.inf),
                    math.inf,
                )
                + (math.nextafter(2.0 ** (log2_da - m_top), math.inf) if rem > 0 else 0.0),
                math.inf,
            )
            log2_tot = math.nextafter(m_top + math.nextafter(math.log2(s_top), math.inf), math.inf)
            if log2_tot < best_log2_delta:
                best_log2_delta, best_a = log2_tot, a
        return best_a, best_log2_delta
    finally:
        getcontext().prec = old_prec
        getcontext().rounding = old_round


def chernoff_ternary_tail_log2(n: int, k: int, d: int, g2: int, beta: int, tau: int, om: int) -> tuple[float, float]:
    # Tính kỳ vọng xấp xỉ chuẩn mu_h và log_2 cận đuôi Chernoff có điều kiện trên B_tau.
    sig_ct0 = math.sqrt(tau * ((1 << (2 * d)) - 1) / 12.0)
    mu_h = (n * k * math.sqrt(2.0 / math.pi) * sig_ct0) / (2.0 * (g2 - beta))
    if om <= mu_h:
        return mu_h, 0.0
    delta = (om - mu_h) / mu_h
    return mu_h, mu_h * (delta - (1.0 + delta) * math.log(1.0 + delta)) / math.log(2.0)


def nrep_metrics_ternary(n: int, q: int, k: int, l: int, g1: int, g2: int, beta: int, l2_tail: float) -> tuple[float, float]:
    # Tính số lần lặp kỳ vọng theo mẫu số đối xứng Mục 7 và mẫu số Z_q kèm đuôi Chernoff.
    m_bins = (q - 1) // (2 * g2)
    rz_sym = ((2 * g1 - 2 * beta - 1) / (2.0 * g1 - 1.0)) ** (n * l)
    p0_sym = ((2 * (g2 - beta) - 1) / (2.0 * g2)) ** (n * k)
    rz_fips = ((2 * g1 - 2 * beta - 1) / (2.0 * g1)) ** (n * l)
    p0_zq = ((m_bins * (2 * (g2 - beta) - 1)) / float(q)) ** (n * k)
    return 1.0 / (rz_sym * p0_sym), 1.0 / (rz_fips * p0_zq * (1.0 - 2.0 ** l2_tail))


def combined_rom_security_1ro(mlwe_b: float, msis_b: float, h_ch: float, l2_drom: float, q_h_log: int) -> float:
    # Hàm hợp thành an toàn ROM mô hình 1 tiên tri H -> B_tau (Mục 5 & Mục 7).
    l2_qh = math.log2((1 << q_h_log) + (1 << 64) + 1)
    terms = [-mlwe_b, 0.5 * (l2_qh - msis_b), l2_qh - h_ch, l2_drom]
    m = max(terms)
    return 0.0 if m >= 0.0 else -(m + math.log2(sum(2.0 ** (t - m) for t in terms)))


def combined_rom_security_2ro(
    mlwe_b: float, msis_b: float, h_ch: float, l2_drom: float, lam: int, c_bytes: int, mu_bytes: int, n_rep: float
) -> float:
    # Hàm hợp thành an toàn ROM mô hình 2 tiên tri hạt giống c_tilde (Bổ đề hai tiên tri Mục 5.7).
    qh = float((1 << lam) + (1 << 64) + 1)
    qs = float(1 << 64)
    l2_qh = math.log2(qh)
    l2_dmu = math.log2(qh) + math.log2(qh - 1.0) - (8 * mu_bytes + 1)
    l2_dseed = math.log2(qh) + math.log2(qh + 1.0 + 2.0 * qs * n_rep) - (8 * c_bytes + 1)
    terms = [-mlwe_b, 0.5 * (l2_qh - msis_b), l2_qh - h_ch, l2_drom, l2_dmu, l2_dseed]
    m = max(terms)
    return 0.0 if m >= 0.0 else -(m + math.log2(sum(2.0 ** (t - m) for t in terms)))


def expand_s_shake256(rho_prime: bytes, n: int, l: int, k: int, eta: int) -> tuple[list[list[int]], list[list[int]]]:
    # Thuật toán ExpandS (Thuật toán 33 FIPS 204) tách 2 nửa byte 4-bit cho eta thuộc {1, 2, 4} (Mục 2.3).
    assert len(rho_prime) == 64 and eta in (1, 2, 4)
    polys = []
    for r in range(l + k):
        msg = rho_prime + r.to_bytes(2, "little")
        buf_len = 2 * n
        buf = hashlib.shake_256(msg).digest(buf_len)
        coeffs, pos = [], 0
        while len(coeffs) < n:
            if pos >= len(buf):
                buf_len *= 2
                buf = hashlib.shake_256(msg).digest(buf_len)
            b_val = buf[pos]
            pos += 1
            for nib in (b_val & 0x0F, b_val >> 4):
                if eta == 1 and nib < 15:
                    coeffs.append(1 - (nib % 3))
                elif eta == 2 and nib < 15:
                    coeffs.append(2 - (nib % 5))
                elif eta == 4 and nib < 9:
                    coeffs.append(4 - nib)
                if len(coeffs) == n:
                    break
        polys.append(coeffs)
    return polys[:l], polys[l:]


def expand_mask_shake256(rho_pp: bytes, kappa: int, n: int, l: int, ug1: int) -> list[list[int]]:
    # Thuật toán ExpandMask (Thuật toán 34 FIPS 204): giải nén từ (1+ug1)-bit u rồi gán y = gamma_1 - u (Mục 3.1).
    assert len(rho_pp) >= 41
    g1 = 1 << ug1
    z_bits = 1 + ug1
    poly_bytes = (n * z_bits) // 8
    y_polys = []
    for j in range(l):
        buf = hashlib.shake_256(rho_pp + (kappa + j).to_bytes(2, "little")).digest(poly_bytes)
        u_vals = bitunpack_unsigned(buf, n, z_bits)
        assert u_vals is not None
        y_polys.append([g1 - u for u in u_vals])
    return y_polys


def run_packed_dilithium_roundtrip(
    seed_tag: bytes,
    n: int,
    k: int,
    l: int,
    eta: int,
    tau: int,
    ug1: int,
    g2: int,
    d: int,
    omega: int,
    c_bytes: int,
    mu_bytes: int,
    k_bytes: int = 32,
    rhopp_bytes: int = 64,
) -> tuple[bytes, bytes, int]:
    # Chạy chu trình KeyGen -> Sign -> Pack -> Unpack -> Verify hoàn chỉnh trên R_{q,n} (n in {256, 512}).
    g1 = 1 << ug1
    beta = tau * eta
    alpha = 2 * g2
    m_bins = (Q_STD - 1) // alpha
    w1_bits = (m_bins - 1).bit_length()
    t1_bits = 23 - d
    z_bits = 1 + ug1

    xi = hashlib.shake_256(seed_tag + b"|xi").digest(32)
    seed_exp = hashlib.shake_256(xi + bytes([k, l])).digest(96 + k_bytes)
    rho, rho_prime, key_prf = seed_exp[:32], seed_exp[32:96], seed_exp[96 : 96 + k_bytes]
    assert len(key_prf) == k_bytes

    a_hat = []
    for i in range(k):
        row = []
        for j in range(l):
            xof = hashlib.shake_128(rho + bytes([j, i])).digest(4 * n)
            coeffs, pos = [], 0
            while len(coeffs) < n:
                if pos + 3 > len(xof):
                    xof = hashlib.shake_128(rho + bytes([j, i])).digest(len(xof) * 2)
                val = int.from_bytes(xof[pos : pos + 3], "little") & 0x7FFFFF
                pos += 3
                if val < Q_STD:
                    coeffs.append(val)
            row.append(coeffs)
        a_hat.append(row)

    s1, s2 = expand_s_shake256(rho_prime, n, l, k, eta)
    s1_hat = [ntt_radix2(p, n) for p in s1]

    t1_polys, t0_polys = [], []
    for i in range(k):
        acc_hat = [sum(a_hat[i][j][u] * s1_hat[j][u] for j in range(l)) % Q_STD for u in range(n)]
        ti = [(c_val + s2[i][u]) % Q_STD for u, c_val in enumerate(intt_radix2(acc_hat, n))]
        p1, p0 = [], []
        for c_val in ti:
            r1, r0 = power2round_q(c_val, d, Q_STD)
            p1.append(r1)
            p0.append(r0)
        t1_polys.append(p1)
        t0_polys.append(p0)

    pk_bytes = rho + b"".join(bitpack_unsigned(p1, t1_bits) for p1 in t1_polys)
    tr = hashlib.shake_256(pk_bytes).digest(mu_bytes)
    msg = b"Brief-Report-ROM-M5-Full-NTT512-Verification"
    mu = hashlib.shake_256(tr + msg).digest(mu_bytes)
    rho_pp = hashlib.shake_256(key_prf + bytes(32) + mu).digest(rhopp_bytes)
    assert len(rho_pp) == rhopp_bytes
    s2_hat = [ntt_radix2(p, n) for p in s2]
    t0_hat = [ntt_radix2(p, n) for p in t0_polys]

    attempts, kappa = 0, 0
    while True:
        attempts += 1
        y = expand_mask_shake256(rho_pp, kappa, n, l, ug1)
        kappa += l
        y_hat = [ntt_radix2(p, n) for p in y]
        w_polys = [
            intt_radix2([sum(a_hat[i][j][u] * y_hat[j][u] for j in range(l)) % Q_STD for u in range(n)], n)
            for i in range(k)
        ]
        w1_polys = [[decompose_q(c_val, alpha, Q_STD)[0] for c_val in wp] for wp in w_polys]
        w1_packed = b"".join(bitpack_unsigned(w1p, w1_bits) for w1p in w1_polys)
        c_tilde = hashlib.shake_256(mu + w1_packed).digest(c_bytes)
        c_poly = sample_in_ball_gen(c_tilde, n, tau)
        c_hat = ntt_radix2(c_poly, n)

        z_polys = []
        ok_z = True
        for j in range(l):
            cs1 = [mods_sym(v, Q_STD) for v in intt_radix2([(c_hat[u] * s1_hat[j][u]) % Q_STD for u in range(n)], n)]
            zj = [y[j][u] + cs1[u] for u in range(n)]
            if any(abs(v) >= g1 - beta for v in zj):
                ok_z = False
                break
            z_polys.append(zj)
        if not ok_z:
            continue

        ok_r0 = True
        wcs2_polys, ct0_polys = [], []
        for i in range(k):
            cs2 = intt_radix2([(c_hat[u] * s2_hat[i][u]) % Q_STD for u in range(n)], n)
            wcs2 = [(w_polys[i][u] - cs2[u]) % Q_STD for u in range(n)]
            if any(abs(decompose_q(v, alpha, Q_STD)[1]) >= g2 - beta for v in wcs2):
                ok_r0 = False
                break
            ct0 = [mods_sym(v, Q_STD) for v in intt_radix2([(c_hat[u] * t0_hat[i][u]) % Q_STD for u in range(n)], n)]
            if any(abs(v) >= g2 for v in ct0):
                ok_r0 = False
                break
            wcs2_polys.append(wcs2)
            ct0_polys.append(ct0)
        if not ok_r0:
            continue

        h_polys = [
            [make_hint_q(-ct0_polys[i][u], (wcs2_polys[i][u] + ct0_polys[i][u]) % Q_STD, alpha, Q_STD) for u in range(n)]
            for i in range(k)
        ]
        wt_h = sum(sum(hp) for hp in h_polys)
        if wt_h <= omega:
            break

    assert 0 <= wt_h <= omega
    z_packed = bitpack_signed_z(z_polys, n, ug1)
    h_packed = hint_bit_pack_gen(h_polys, n, omega)
    sig_bytes = c_tilde + z_packed + h_packed

    # Giải mã nhị phân độc lập, kiểm tra tính đơn ánh tái đóng gói và xác thực chữ ký trọn vẹn
    dec_sig = unpack_dilithium_sig(sig_bytes, n, k, l, ug1, beta, omega, c_bytes)
    assert dec_sig is not None
    c_tilde_v, z_v, h_v = dec_sig
    assert z_v == z_polys and h_v == h_polys
    assert c_tilde_v + bitpack_signed_z(z_v, n, ug1) + hint_bit_pack_gen(h_v, n, omega) == sig_bytes
    assert verify_packed_dilithium_sig(
        pk_bytes, msg, sig_bytes, n, k, l, eta, tau, ug1, g2, d, omega, c_bytes, mu_bytes, a_hat
    )
    return pk_bytes, sig_bytes, attempts


def unpack_dilithium_sig(
    sig_bytes: bytes,
    n: int,
    k: int,
    l: int,
    ug1: int,
    beta: int,
    omega: int,
    c_bytes: int,
) -> tuple[bytes, list[list[int]], list[list[int]]] | None:
    # Giải mã chính tắc chữ ký nhị phân sigma = c_tilde || z_packed || h_packed cho sEF-CMA.
    z_bits = 1 + ug1
    if (n * z_bits) % 8 != 0:
        return None
    z_byte_len = (n * z_bits) // 8
    z_raw_end = c_bytes + l * z_byte_len
    m_bits = n.bit_length() - 1
    h_byte_len = (omega * m_bits + 7) // 8 + k
    if len(sig_bytes) != z_raw_end + h_byte_len:
        return None
    c_tilde_v = sig_bytes[:c_bytes]
    z_v = bitunpack_signed_z(sig_bytes[c_bytes:z_raw_end], n, l, ug1, beta)
    if z_v is None:
        return None
    h_v = hint_bit_unpack_gen(sig_bytes[z_raw_end:], n, k, omega)
    if h_v is None:
        return None
    return c_tilde_v, z_v, h_v


def verify_packed_dilithium_sig(
    pk_bytes: bytes,
    msg: bytes,
    sig_bytes: bytes,
    n: int,
    k: int,
    l: int,
    eta: int,
    tau: int,
    ug1: int,
    g2: int,
    d: int,
    omega: int,
    c_bytes: int,
    mu_bytes: int,
    a_hat_cached: list[list[list[int]]] | None = None,
) -> bool:
    # Trình kiểm tra chữ ký nhị phân độc lập từ (pk_bytes, msg, sig_bytes) theo chuẩn sEF-CMA.
    t1_bits = 23 - d
    t1_byte_len = (n * t1_bits) // 8
    if len(pk_bytes) != 32 + k * t1_byte_len:
        return False
    dec = unpack_dilithium_sig(sig_bytes, n, k, l, ug1, tau * eta, omega, c_bytes)
    if dec is None:
        return False
    c_tilde_v, z_v, h_v = dec
    rho_v = pk_bytes[:32]
    t1_v = []
    for i in range(k):
        up_i = bitunpack_unsigned(pk_bytes[32 + i * t1_byte_len : 32 + (i + 1) * t1_byte_len], n, t1_bits)
        if up_i is None:
            return False
        t1_v.append(up_i)
    if a_hat_cached is None:
        a_hat = []
        for i in range(k):
            row = []
            for j in range(l):
                xof = hashlib.shake_128(rho_v + bytes([j, i])).digest(4 * n)
                coeffs, pos = [], 0
                while len(coeffs) < n:
                    if pos + 3 > len(xof):
                        xof = hashlib.shake_128(rho_v + bytes([j, i])).digest(len(xof) * 2)
                    val = int.from_bytes(xof[pos : pos + 3], "little") & 0x7FFFFF
                    pos += 3
                    if val < Q_STD:
                        coeffs.append(val)
                row.append(coeffs)
            a_hat.append(row)
    else:
        a_hat = a_hat_cached
    alpha = 2 * g2
    w1_bits = ((Q_STD - 1) // alpha - 1).bit_length()
    tr_v = hashlib.shake_256(pk_bytes).digest(mu_bytes)
    mu_v = hashlib.shake_256(tr_v + msg).digest(mu_bytes)
    c_v_hat = ntt_radix2(sample_in_ball_gen(c_tilde_v, n, tau), n)
    z_v_hat = [ntt_radix2(zp, n) for zp in z_v]
    w1_rec = []
    for i in range(k):
        t1_2d_hat = ntt_radix2([(v << d) % Q_STD for v in t1_v[i]], n)
        az_ct1 = intt_radix2(
            [(sum(a_hat[i][j][u] * z_v_hat[j][u] for j in range(l)) - c_v_hat[u] * t1_2d_hat[u]) % Q_STD for u in range(n)],
            n,
        )
        w1_rec.append([use_hint_q(h_v[i][u], az_ct1[u], alpha, Q_STD) for u in range(n)])
    c_check = hashlib.shake_256(mu_v + b"".join(bitpack_unsigned(wp, w1_bits) for wp in w1_rec)).digest(c_bytes)
    return c_check == c_tilde_v


def verify_sefcma_signature_nonmalleability(
    signed_cases: list[tuple[bytes, bytes, int, int, int, int, int, int, int, int, int, int, int]],
) -> None:
    # Kiểm chứng song ánh đóng gói z_packed, h_packed và tính không khả biến chữ ký nhị phân sEF-CMA.
    msg = b"Brief-Report-ROM-M5-Full-NTT512-Verification"
    # 1. Kiểm chứng 0 bit đệm dư, song ánh 2^{1+ug1} mẫu bit và từ chối 100% miền biên trên 6 cấu hình
    z_suites = (
        (256, 4, 17, 78),
        (256, 5, 19, 196),
        (256, 7, 19, 120),
        (256, 5, 19, 122),
        (256, 7, 20, 136),
        (512, 5, 20, 120),
    )
    checked_ug1: set[int] = set()
    for n, l, ug1, beta in z_suites:
        g1 = 1 << ug1
        z_bits = 1 + ug1
        assert (n * z_bits) % 8 == 0
        if ug1 not in checked_ug1:
            tot_pat = 1 << z_bits
            blk_c = 8 // math.gcd(z_bits, 8)
            assert g1 - 0 == g1 and g1 - (tot_pat - 1) == -g1 + 1
            assert len(range(-g1 + 1, g1 + 1)) == tot_pat
            if ug1 == 17:
                # Quét vét cạn 100% toàn bộ 2^18 = 262,144 mẫu bit trên chiều dài chu kỳ đóng gói blk_c = 4
                fwd_17 = [g1 - u for u in range(tot_pat)]
                assert fwd_17 == list(range(g1, -g1, -1))
                assert [g1 - v for v in fwd_17] == list(range(tot_pat))
                p_blk = bitpack_unsigned([0, 1, g1, tot_pat - 1], z_bits)
                assert bitunpack_unsigned(p_blk, 4, z_bits) == [0, 1, g1, tot_pat - 1]
            test_u = (
                list(range(2048))
                + list(range(g1 - 1024, g1 + 1024))
                + list(range(tot_pat - 2048, tot_pat))
                + [(1 << b) for b in range(z_bits)] * blk_c
                + [((tot_pat - 1) ^ (1 << b)) for b in range(z_bits)] * blk_c
            )
            test_u.extend(range((-len(test_u)) % n))
            test_c = [g1 - u for u in test_u]
            assert all(g1 - cv == uv and -g1 + 1 <= cv <= g1 for uv, cv in zip(test_u, test_c))
            polys_t = [test_c[i * n : (i + 1) * n] for i in range(len(test_c) // n)]
            p_t = bitpack_signed_z(polys_t, n, ug1)
            assert len(p_t) == (len(test_c) * z_bits) // 8
            assert bitunpack_signed_z(p_t, n, len(polys_t), ug1, None) == polys_t
            checked_ug1.add(ug1)

        # Từ chối 100% toàn bộ 2*beta + 1 giá trị biên [-g1+1, -(g1-beta)] U [g1-beta, g1]
        rej_vals = list(range(-g1 + 1, -(g1 - beta) + 1)) + list(range(g1 - beta, g1 + 1))
        assert len(rej_vals) == 2 * beta + 1
        pad_rej = rej_vals + [0] * ((-len(rej_vals)) % n)
        rej_polys = [pad_rej[i * n : (i + 1) * n] for i in range(len(pad_rej) // n)]
        assert bitunpack_signed_z(bitpack_signed_z(rej_polys, n, ug1), n, len(rej_polys), ug1, None) == rej_polys
        blk_c = 8 // math.gcd(z_bits, 8)
        blk_b = (blk_c * z_bits) // 8
        base_buf = bytearray(bitpack_signed_z([[0] * n], n, ug1))
        p1 = [[0] * n]
        for v_ok in (-(g1 - beta - 1), 0, g1 - beta - 1):
            p1[0][0] = v_ok
            base_buf[:blk_b] = bitpack_unsigned([g1 - v for v in p1[0][:blk_c]], z_bits)
            assert bitunpack_signed_z(bytes(base_buf), n, 1, ug1, beta) == p1
        p1[0][0] = 0
        for idx_r, v_bad in enumerate(rej_vals):
            pos_c = idx_r % blk_c
            blk_u = [g1] * blk_c
            blk_u[pos_c] = g1 - v_bad
            base_buf[:blk_b] = bitpack_unsigned(blk_u, z_bits)
            assert bitunpack_signed_z(bytes(base_buf), n, 1, ug1, beta) is None
        pl_tail = [[0] * n for _ in range(l)]
        pl_tail[l - 1][n - 1] = g1 - beta
        assert bitunpack_signed_z(bitpack_signed_z(pl_tail, n, ug1), n, l, ug1, beta) is None

    # 2. Kiểm tra tính không khả biến chữ ký nhị phân sEF-CMA trên chữ ký thực xuất ra từ run_packed_dilithium_roundtrip
    ahat_by_key: dict[tuple[bytes, int, int, int], list[list[list[int]]]] = {}
    standalone_checked: set[tuple[bytes, int, int, int]] = set()
    for pk_b, sig_b, n, k, l, eta, tau, ug1, g2, d, om, cb, mub in signed_cases:
        g1, beta = 1 << ug1, tau * eta
        z_bits = 1 + ug1
        m_bits = n.bit_length() - 1
        z_end = cb + l * ((n * z_bits) // 8)
        idx_h_bytes = (om * m_bits + 7) // 8

        rho_v = pk_b[:32]
        k_ah = (rho_v, n, k, l)
        if k_ah not in ahat_by_key:
            a_hat = []
            for i in range(k):
                row = []
                for j in range(l):
                    xof = hashlib.shake_128(rho_v + bytes([j, i])).digest(4 * n)
                    coeffs, pos = [], 0
                    while len(coeffs) < n:
                        if pos + 3 > len(xof):
                            xof = hashlib.shake_128(rho_v + bytes([j, i])).digest(len(xof) * 2)
                        val = int.from_bytes(xof[pos : pos + 3], "little") & 0x7FFFFF
                        pos += 3
                        if val < Q_STD:
                            coeffs.append(val)
                    row.append(coeffs)
                a_hat.append(row)
            ahat_by_key[k_ah] = a_hat
        a_hat = ahat_by_key[k_ah]

        def vfy(cand_sig: bytes, use_cache: bool = True) -> bool:
            return verify_packed_dilithium_sig(
                pk_b, msg, cand_sig, n, k, l, eta, tau, ug1, g2, d, om, cb, mub,
                a_hat if use_cache else None,
            )

        if k_ah not in standalone_checked:
            assert vfy(sig_b, False)
            standalone_checked.add(k_ah)
        else:
            assert vfy(sig_b, True)
        dec = unpack_dilithium_sig(sig_b, n, k, l, ug1, beta, om, cb)
        assert dec is not None
        c_v, z_v, h_v = dec
        assert c_v + bitpack_signed_z(z_v, n, ug1) + hint_bit_pack_gen(h_v, n, om) == sig_b

        # (a) Sai độ dài byte và lật bit trên c_tilde
        assert not vfy(sig_b[:-1]) and not vfy(sig_b + b"\x00")
        for c_pos in (0, cb // 2, cb - 1):
            t_sig = bytearray(sig_b)
            t_sig[c_pos] ^= 0x01
            assert not vfy(bytes(t_sig))

        # (b) Nhiễu nhỏ hợp lệ trên z_packed (bị c_check từ chối) và tràn biên chuẩn z_packed (bị điều kiện chuẩn từ chối)
        z_pert = [row[:] for row in z_v]
        z_pert[0][0] = z_pert[0][0] - 1 if z_pert[0][0] > -(g1 - beta - 1) else z_pert[0][0] + 1
        sig_z_pert = c_v + bitpack_signed_z(z_pert, n, ug1) + sig_b[z_end:]
        assert sig_z_pert != sig_b and unpack_dilithium_sig(sig_z_pert, n, k, l, ug1, beta, om, cb) is not None
        assert not vfy(sig_z_pert)
        for bad_zv in (g1 - beta, -(g1 - beta), g1, -g1 + 1):
            z_ovf = [row[:] for row in z_v]
            z_ovf[l - 1][n - 1] = bad_zv
            sig_z_ovf = c_v + bitpack_signed_z(z_ovf, n, ug1) + sig_b[z_end:]
            assert unpack_dilithium_sig(sig_z_ovf, n, k, l, ug1, beta, om, cb) is None
            assert not vfy(sig_z_ovf)

        # (c) Lật bit gợi ý hợp lệ và đối chứng đúng 4 điều kiện kiểm tra quy cách của HintBitUnpack (Hình fig:hint-bit-pack-gen)
        h_flip = [row[:] for row in h_v]
        wt_cur = sum(sum(r) for r in h_flip)
        if wt_cur > 0:
            fi, fu = next((ri, ru) for ri, r in enumerate(h_flip) for ru, b in enumerate(r) if b == 1)
            h_flip[fi][fu] = 0
        else:
            h_flip[0][0] = 1
        sig_h_flip = sig_b[:z_end] + hint_bit_pack_gen(h_flip, n, om)
        assert sig_h_flip != sig_b and not vfy(sig_h_flip)

        # Điều kiện 1 (Hình 9: bit đệm cao bằng 0 khi 8*B_idx > omega*nu; khi (omega*nu) % 8 == 0 có đúng 0 bit đệm dư)
        assert (om * m_bits) % 8 == 0 and 8 * idx_h_bytes - om * m_bits == 0

        # Điều kiện 2 (Hình 9: mảng con trỏ đơn điệu 0 <= p_0 <= ... <= p_{k-1} <= omega): kiểm tra cả p_1 < p_0 lẫn p_{k-1} > omega
        slots_orig = bitunpack_unsigned(sig_b[z_end : z_end + idx_h_bytes], om, m_bits)
        assert slots_orig is not None
        ptrs_orig = list(sig_b[z_end + idx_h_bytes :])
        slots_g2a = [0] * om
        slots_g2a[0], slots_g2a[1] = 1, 2
        ptrs_g2a = [2, 1] + [2] * (k - 2)
        sig_g2a = sig_b[:z_end] + bitpack_unsigned(slots_g2a, m_bits) + bytes(ptrs_g2a)
        assert not vfy(sig_g2a)
        ptrs_g2b = ptrs_orig[:]
        ptrs_g2b[-1] = om + 1
        sig_g2b = sig_b[: z_end + idx_h_bytes] + bytes(ptrs_g2b)
        assert not vfy(sig_g2b)

        # Điều kiện 3 (Hình 9: chỉ số tăng ngặt w_{j-1} < w_j < n trong cùng một đa thức): kiểm tra đảo thứ tự và trùng chỉ số
        for w0_bad, w1_bad in ((9, 4), (4, 4)):
            slots_g3 = [0] * om
            slots_g3[0], slots_g3[1] = w0_bad, w1_bad
            ptrs_g3 = [2] + [max(2, p) if idx_p > 0 else 2 for idx_p, p in enumerate(ptrs_orig)][1:]
            ptrs_g3 = sorted(min(om, max(2, p)) for p in ptrs_g3)
            sig_g3 = sig_b[:z_end] + bitpack_unsigned(slots_g3, m_bits) + bytes(ptrs_g3)
            assert not vfy(sig_g3)

        # Điều kiện 4 (Hình 9: các ô dư bằng 0 tại mọi vị trí j >= p_{k-1} khi wt(h) < omega)
        assert ptrs_orig[-1] < om
        slots_g4 = slots_orig[:]
        slots_g4[om - 1] = 1
        sig_g4 = sig_b[:z_end] + bitpack_unsigned(slots_g4, m_bits) + bytes(ptrs_orig)
        assert not vfy(sig_g4)

    # Kiểm chứng vét cạn Điều kiện 1 của HintBitUnpack trên các cấu hình có số bit đệm cao 8*B_idx - omega*nu > 0
    for n_pad, k_pad, om_pad, active_pos in ((512, 3, 4, (0, 5, 300, 511)), (512, 11, 94, (0, 7, 257, 511))):
        nu_pad = n_pad.bit_length() - 1
        b_idx_pad = (om_pad * nu_pad + 7) // 8
        n_pad_bits = 8 * b_idx_pad - om_pad * nu_pad
        assert n_pad_bits > 0
        h_pad = [[0] * n_pad for _ in range(k_pad)]
        h_pad[0][active_pos[1]] = h_pad[0][active_pos[2]] = h_pad[-1][active_pos[3]] = 1
        pk_pad = hint_bit_pack_gen(h_pad, n_pad, om_pad)
        assert hint_bit_unpack_gen(pk_pad, n_pad, k_pad, om_pad) == h_pad
        for bit_offset in range(n_pad_bits):
            bad_pad = bytearray(pk_pad)
            bad_pad[b_idx_pad - 1] ^= 1 << (7 - bit_offset)
            assert hint_bit_unpack_gen(bytes(bad_pad), n_pad, k_pad, om_pad) is None


def verify_core_manuscript_examples() -> None:
    # Kiểm chứng tự động toàn bộ chuỗi ví dụ đại diện trong Mục 2--6.
    def p_mul_rq(a: list[int], b: list[int], n: int, q: int) -> list[int]:
        out = [0] * n
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                if i + j < n:
                    out[i + j] = (out[i + j] + ai * bj) % q
                else:
                    out[i + j - n] = (out[i + j - n] - ai * bj) % q
        return out

    # Mục 2.1, 2.8: Ví dụ 1 (ex:2d-minkowski-gs) và Ví dụ 13 (exer:minkowski-2d)
    det_ex1 = abs(3 * 4 - 1 * 5)
    b1_sq_ex1 = 3 * 3 + 1 * 1
    mu21_ex1 = Fraction(3 * 5 + 1 * 4, b1_sq_ex1)
    b2s_ex1 = (5 - mu21_ex1 * 3, 4 - mu21_ex1 * 1)
    b2_sq_ex1 = b2s_ex1[0] ** 2 + b2s_ex1[1] ** 2
    assert det_ex1 == 7 and mu21_ex1 == Fraction(19, 10) and b2s_ex1 == (Fraction(-7, 10), Fraction(21, 10))
    assert b1_sq_ex1 * b2_sq_ex1 == det_ex1 ** 2 == 49
    u_ex1 = ((-2, 1), (1, 0))
    assert u_ex1[0][0] * u_ex1[1][1] - u_ex1[0][1] * u_ex1[1][0] == -1
    bp_ex1 = (
        (3 * u_ex1[0][0] + 5 * u_ex1[1][0], 3 * u_ex1[0][1] + 5 * u_ex1[1][1]),
        (1 * u_ex1[0][0] + 4 * u_ex1[1][0], 1 * u_ex1[0][1] + 4 * u_ex1[1][1]),
    )
    assert bp_ex1 == ((-1, 3), (2, 1)) and max(abs(-1), abs(2)) == 2 < math.sqrt(7.0) and (-1) ** 2 + 2 ** 2 == 5 < 14
    mu_gs = Fraction(7 * 11 + 2 * 3, 53)
    b2_gs = (11 - mu_gs * 7, 3 - mu_gs * 2)
    assert mu_gs == Fraction(83, 53) and b2_gs == (Fraction(2, 53), Fraction(-7, 53))
    assert 7 * b2_gs[0] + 2 * b2_gs[1] == 0

    # Mục 2.2: Ví dụ 2--6 (ex:polynomial-ring, ex:poly-as-vector, ex:small-polynomials, ex:module, ex:negacyclic-qary-lattice)
    f_ex2, g_ex2 = [33, 41, 0, 12], [2, 17, 39, 14]
    assert [(x + y) % 43 for x, y in zip(f_ex2, g_ex2)] == [35, 15, 39, 26]
    assert [(x - y) % 43 for x, y in zip(f_ex2, g_ex2)] == [31, 24, 4, 41]
    assert p_mul_rq(f_ex2, g_ex2, 4, 43) == [19, 3, 10, 21]

    f_ex3, g_ex3 = [12, 3, 0, 4, 30], [7, 13, 22, 27, 28]
    assert [(x + y) % 31 for x, y in zip(f_ex3, g_ex3)] == [19, 16, 22, 0, 27]
    assert [(x - y) % 31 for x, y in zip(f_ex3, g_ex3)] == [5, 21, 9, 8, 2]
    assert p_mul_rq(f_ex3, g_ex3, 5, 31) == [18, 29, 1, 12, 28]

    f_ex4, g_ex4 = [378, 0, 1, 2, 377], [3, 376, 2, 378, 377]
    assert [mods_sym(v, 379) for v in f_ex4] == [-1, 0, 1, 2, -2]
    assert [mods_sym(v, 379) for v in g_ex4] == [3, -3, 2, -1, -2]
    h_ex4 = p_mul_rq(f_ex4, g_ex4, 5, 379)
    assert h_ex4 == [367, 11, 3, 0, 371] and [mods_sym(v, 379) for v in h_ex4] == [-12, 11, 3, 0, -8]
    assert max(abs(mods_sym(v, 379)) for v in h_ex4) == 12 <= 5 * 2 * 3 < 379 // 2

    a_ex5 = [[12, 7, 0, 1, 29], [3, 17, 22, 9, 16], [14, 8, 29, 7, 4]]
    b_ex5 = [[25, 12, 5, 23, 18], [3, 29, 1, 4, 7], [3, 24, 14, 4, 7]]
    assert [[(u + v) % 31 for u, v in zip(ra, rb)] for ra, rb in zip(a_ex5, b_ex5)] == [
        [6, 19, 5, 24, 16], [6, 15, 23, 13, 23], [17, 1, 12, 11, 11]
    ]
    assert [[(u - v) % 31 for u, v in zip(ra, rb)] for ra, rb in zip(a_ex5, b_ex5)] == [
        [18, 26, 26, 9, 11], [0, 19, 21, 5, 9], [11, 15, 15, 3, 28]
    ]
    dot_ex5 = [sum(p_mul_rq(ra, rb, 5, 31)[u] for ra, rb in zip(a_ex5, b_ex5)) % 31 for u in range(5)]
    assert dot_ex5 == [4, 1, 25, 13, 18]

    rot_a_ex6 = ((2, -3), (3, 2))
    assert [[v % 5 for v in row] for row in rot_a_ex6] == [[2, 2], [3, 2]]
    vec_af_ex6 = [(rot_a_ex6[r][0] * 4 + rot_a_ex6[r][1] * 2) % 5 for r in range(2)]
    assert vec_af_ex6 == [2, 1] == p_mul_rq([2, 3], [4, 2], 2, 5)
    for v_short in ((0, -1, 1, -1), (1, 0, 1, 1)):
        assert (v_short[0] + 2 * v_short[2] + 2 * v_short[3]) % 5 == 0
        assert (v_short[1] + 3 * v_short[2] + 2 * v_short[3]) % 5 == 0
        assert sum(x * x for x in v_short) == 3 <= 20

    # Mục 2.3--2.6: Ví dụ 7 (bướm NTT q=17), Ví dụ 8 mới (SampleInBall_{8,3}), Ví dụ 9 (MLWE/MSIS q=17) và định danh q=41
    f_ex7, g_ex7 = [1, 2, 3, 4], [3, 16, 2, 15]
    f_ex7_l1 = [(f_ex7[0] + 4 * f_ex7[2]) % 17, (f_ex7[1] + 4 * f_ex7[3]) % 17, (f_ex7[0] - 4 * f_ex7[2]) % 17, (f_ex7[1] - 4 * f_ex7[3]) % 17]
    ntt_f_ex7 = [(f_ex7_l1[0] + 2 * f_ex7_l1[1]) % 17, (f_ex7_l1[0] - 2 * f_ex7_l1[1]) % 17, (f_ex7_l1[2] + 8 * f_ex7_l1[3]) % 17, (f_ex7_l1[2] - 8 * f_ex7_l1[3]) % 17]
    g_ex7_l1 = [(g_ex7[0] + 4 * g_ex7[2]) % 17, (g_ex7[1] + 4 * g_ex7[3]) % 17, (g_ex7[0] - 4 * g_ex7[2]) % 17, (g_ex7[1] - 4 * g_ex7[3]) % 17]
    ntt_g_ex7 = [(g_ex7_l1[0] + 2 * g_ex7_l1[1]) % 17, (g_ex7_l1[0] - 2 * g_ex7_l1[1]) % 17, (g_ex7_l1[2] + 8 * g_ex7_l1[3]) % 17, (g_ex7_l1[2] - 8 * g_ex7_l1[3]) % 17]
    hat_h_ex7 = [(ntt_f_ex7[u] * ntt_g_ex7[u]) % 17 for u in range(4)]
    ih_ex7_l1 = [(9 * (14 + 13)) % 17, (9 * 9 * (14 - 13)) % 17, (9 * (0 + 10)) % 17, (9 * 15 * (0 - 10)) % 17]
    ih_ex7_l2 = [(9 * (ih_ex7_l1[0] + ih_ex7_l1[2])) % 17, (9 * (ih_ex7_l1[1] + ih_ex7_l1[3])) % 17, (9 * 13 * (ih_ex7_l1[0] - ih_ex7_l1[2])) % 17, (9 * 13 * (ih_ex7_l1[1] - ih_ex7_l1[3])) % 17]
    assert f_ex7_l1 == [13, 1, 6, 3] and ntt_f_ex7 == [15, 11, 13, 16] and ntt_g_ex7 == [10, 12, 0, 7]
    assert hat_h_ex7 == [14, 13, 0, 10] and ih_ex7_l1 == [5, 13, 5, 10]
    assert ih_ex7_l2 == [5, 3, 0, 11] == p_mul_rq(f_ex7, g_ex7, 4, 17)
    n_sib, tau_sib, b0_sib, stream_sib = 8, 3, 2, [15, 9, 22, 14]
    assert (1 << 3) == n_sib and (1 << tau_sib) * comb(n_sib, tau_sib) == 448
    assert [(b0_sib >> r) & 1 for r in range(tau_sib)] == [0, 1, 0]
    c_sib, pos_sib, trace_sib = [0] * n_sib, 0, []
    for r_step in range(tau_sib):
        i_sib = n_sib - tau_sib + r_step
        while True:
            j_sib = stream_sib[pos_sib] & (n_sib - 1)
            pos_sib += 1
            if j_sib <= i_sib:
                break
        c_sib[i_sib] = c_sib[j_sib]
        c_sib[j_sib] = -1 if ((b0_sib >> r_step) & 1) else 1
        trace_sib.append(c_sib[:])
    assert pos_sib == 4 and trace_sib == [
        [0, 1, 0, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0, -1, 0],
        [0, 1, 0, 0, 0, 0, 1, -1],
    ]
    assert sum(abs(v) for v in c_sib) == tau_sib and max(abs(v) for v in c_sib) == 1

    a_ex9 = [[[1, 4, 2, 13], [5, 0, 11, 3]], [[2, 9, 15, 6], [7, 3, 1, 10]]]
    s1_ex9, s2_ex9 = [[1, 0, -1, 1], [0, 1, 1, -1]], [[-1, 1, 0, 0], [1, 0, -1, 0]]
    t_ex9 = [
        [
            mods_sym(p_mul_rq(a_ex9[r][0], s1_ex9[0], 4, 17)[u] + p_mul_rq(a_ex9[r][1], s1_ex9[1], 4, 17)[u] + s2_ex9[r][u], 17)
            for u in range(4)
        ]
        for r in range(2)
    ]
    assert t_ex9 == [[1, -5, -4, -1], [1, -2, -8, -4]]
    yh_ex9, yt_ex9 = [[-3, -2, 2, -1], [2, 0, 2, -1]], [[-1, -1, -1, -1], [1, -1, -1, -1]]
    for r in range(2):
        ay_r = [(p_mul_rq(a_ex9[r][0], yt_ex9[0], 4, 17)[u] + p_mul_rq(a_ex9[r][1], yt_ex9[1], 4, 17)[u]) % 17 for u in range(4)]
        assert [(yh_ex9[r][u] + ay_r[u]) % 17 for u in range(4)] == [0, 0, 0, 0]
    xyh_ex9 = [[mods_sym(v, 17) for v in p_mul_rq([0, 1, 0, 0], p, 4, 17)] for p in yh_ex9]
    xyt_ex9 = [[mods_sym(v, 17) for v in p_mul_rq([0, 1, 0, 0], p, 4, 17)] for p in yt_ex9]
    assert xyh_ex9 == [[1, -3, -2, 2], [1, 2, 0, 2]] and xyt_ex9 == [[1, -1, -1, -1], [1, 1, -1, -1]]
    assert max(abs(v) for p in yh_ex9 + yt_ex9 for v in p) == 3 == max(abs(v) for p in xyh_ex9 + xyt_ex9 for v in p)

    ax_id = p_mul_rq([5, 14, 29, 3], [1, 0, -1, 1], 4, 41)
    t_id = [(x + y) % 41 for x, y in zip(ax_id, [-1, 1, 0, -1])]
    w_id = p_mul_rq([5, 14, 29, 3], [0, 1, 5, -4], 4, 41)
    assert t_id == [19, 30, 21, 34] and [decompose_q(v, 8, 41)[0] for v in w_id] == [4, 3, 1, 0]

    # Mục 3: Toàn bộ hệ số đa thức của ex:toy-dilithium-numerical trên Z_{98993}[x]/(x^4 + 1), Nhận xét Mục 3.3 và Ví dụ 20 (Mục 3.4)
    qt = 98993
    a_cols = [
        [
            [83831, 86182, 34460, 53827], [84109, 26539, 57487, 49250],
            [95705, 84707, 74757, 85481], [52599, 20391, 59361, 18240],
            [34258, 93745, 15427, 3945],
        ],
        [
            [52753, 4611, 33768, 68049], [78952, 68437, 21583, 35337],
            [8110, 6018, 86989, 84426], [30833, 51209, 68814, 96318],
            [567, 74669, 28186, 94530],
        ],
        [
            [26611, 31871, 51791, 53135], [7915, 41093, 54045, 86724],
            [38849, 66776, 12868, 40821], [51956, 43227, 14013, 88049],
            [42638, 83911, 12415, 44545],
        ],
        [
            [77983, 73743, 73630, 76856], [95963, 98131, 25363, 57139],
            [42661, 14351, 34674, 64475], [19027, 33104, 17796, 44217],
            [40249, 60948, 57689, 70091],
        ],
    ]
    s1_t = [[3, 13, -6, -2], [-10, 7, 0, 0], [-2, 5, -13, 9], [-7, 0, 1, 0]]
    s2_t = [
        [14, -13, 12, 3], [5, -2, -14, -14], [10, 13, -3, -11],
        [-14, -13, 10, 11], [14, 14, 9, 10],
    ]
    y_t = [
        [915, 3143, -1424, 893], [2, -819, 2904, -805],
        [-797, -3770, 1184, -1217], [3051, 1878, 1447, 1773],
    ]
    c_t = [0, -1, 1, -1]
    t_toy, w_toy = [], []
    for i in range(5):
        acc_t, acc_w = [0] * 4, [0] * 4
        for j in range(4):
            pt = p_mul_rq(a_cols[j][i], s1_t[j], 4, qt)
            pw = p_mul_rq(a_cols[j][i], y_t[j], 4, qt)
            acc_t = [(acc_t[u] + pt[u]) % qt for u in range(4)]
            acc_w = [(acc_w[u] + pw[u]) % qt for u in range(4)]
        t_toy.append([(acc_t[u] + s2_t[i][u]) % qt for u in range(4)])
        w_toy.append(acc_w)
    assert t_toy == [
        [57924, 81390, 10162, 83131], [40264, 19231, 1880, 93259],
        [52802, 92079, 23039, 13512], [16927, 8863, 32968, 36575],
        [6826, 54397, 87113, 45439],
    ]
    z_toy = [
        [(y_t[j][u] + cs[u]) % qt for u in range(4)]
        for j, cs in enumerate(p_mul_rq(c_t, s1_t[j], 4, qt) for j in range(4))
    ]
    assert z_toy == [
        [932, 3136, 97557, 909], [9, 98184, 2887, 98205],
        [98223, 95203, 1186, 97796], [3050, 1886, 1440, 1779],
    ]
    wcs2_toy = [
        [(w_toy[i][u] - cs2[u]) % qt for u in range(4)]
        for i, cs2 in enumerate(p_mul_rq(c_t, s2_t[i], 4, qt) for i in range(5))
    ]
    r0_toy = [[mods_sym(v, 12374) for v in row] for row in wcs2_toy]
    w1_toy = [[(v - mods_sym(v, 12374)) // 12374 for v in row] for row in w_toy]
    az_ct_toy = []
    for i in range(5):
        az_i = [0] * 4
        for j in range(4):
            pz = p_mul_rq(a_cols[j][i], z_toy[j], 4, qt)
            az_i = [(az_i[u] + pz[u]) % qt for u in range(4)]
        ct_i = p_mul_rq(c_t, t_toy[i], 4, qt)
        az_ct_toy.append([(az_i[u] - ct_i[u]) % qt for u in range(4)])
    assert az_ct_toy == wcs2_toy
    assert [[(v - mods_sym(v, 12374)) // 12374 for v in row] for row in az_ct_toy] == w1_toy
    assert max(abs(v if v <= qt // 2 else v - qt) for row in z_toy for v in row) == 3790
    assert max(abs(v) for row in r0_toy for v in row) == 5345
    assert [power2round_q(v, 3, 23) for v in (5, 2, 19, 8)] == [(1, -3), (0, 2), (2, 3), (1, 0)]
    assert decompose_q(10, 4, 29) == (2, 2) and make_hint_q(2, 10, 4, 29) == 1 and use_hint_q(1, 10, 4, 29) == 3
    assert decompose_q(27, 4, 29) == (0, -2) and decompose_q(28, 4, 29) == (0, -1)
    assert make_hint_q(-2, 28, 4, 29) == 1 and use_hint_q(1, 28, 4, 29) == 6 == decompose_q(26, 4, 29)[0]
    assert use_hint_q(1, 0, 4, 29) == 6 and abs(mods_sym(0 - 4 * 6, 29)) == 5
    assert make_hint_q(3, 10, 4, 29) == 1 and use_hint_q(1, 10, 4, 29) == 3 == decompose_q(13, 4, 29)[0]
    mu_h_d14 = chernoff_ternary_tail_log2(256, 4, 14, 95232, 78, 39, 80)[0]
    assert round(mu_h_d14, 2) == 126.81 and round(mu_h_d14, 1) == 126.8
    rej_gate1 = [
        1.0 - ((2 * (1 << ug) - 2 * b_v - 1) / (2.0 * (1 << ug))) ** (256 * l_v)
        for ug, b_v, l_v in ((19, 120, 7), (19, 196, 5), (17, 78, 4))
    ]
    assert [round(100.0 * rv, 1) for rv in rej_gate1] == [33.8, 38.1, 45.9]
    h8 = [[0] * 256 for _ in range(4)]
    h8[0][5] = h8[0][120] = h8[2][17] = h8[2][18] = h8[2][250] = 1
    assert list(hint_bit_pack_gen(h8, 256, 6)) == [5, 120, 17, 18, 250, 0, 2, 2, 5, 5]

    # Mục 4--5: Mô hình hữu hạn q_S thuộc {0, 1, 2} và Ví dụ ex:corank-min-entropy (q=17, n=2, l=2)
    eps_f, p_f = Fraction(1, 3), Fraction(1, 3)
    for qs_f in (0, 1, 2):
        t_lin = Fraction(2 * qs_f * (2 + qs_f)) * eps_f / (1 - p_f)
        t_quad = Fraction(qs_f * (qs_f + 1)) * eps_f / (2 * (1 - p_f) ** 2)
        bnd_f = t_lin + t_quad
        assert (bnd_f == 0) if qs_f == 0 else (bnd_f >= Fraction(1, 12))
    q_ex, n_ex, l_ex, g1_ex, g2_ex = 17, 2, 2, 8, 2
    alpha_ex = 2 * g2_ex
    m_ex = (q_ex - 1) // alpha_ex
    assert 1 <= g1_ex <= (q_ex + 1) // 2
    assert (q_ex - 1) % alpha_ex == 0 and q_ex > 4 * g2_ex and m_ex == 4
    dirichlet_lb = Fraction(1, m_ex ** (n_ex * l_ex))
    c_round = Fraction(2 * g2_ex + 1, 2 * g1_ex - 1) ** (n_ex * l_ex)
    assert dirichlet_lb == Fraction(1, 256) and c_round == Fraction(1, 81) and c_round >= dirichlet_lb

    p0_c = Fraction((q_ex**2 - 1) * (q_ex**2 - q_ex), q_ex**4)
    p1_c = Fraction((q_ex**2 - 1) ** 2, (q_ex**4) * (q_ex - 1))
    p2_c = Fraction(1, q_ex**4)
    assert (p0_c, p1_c, p2_c) == (Fraction(4608, 4913), Fraction(5184, 83521), Fraction(1, 83521))
    assert p0_c + p1_c + p2_c == 1
    pi_c = [
        p0_c * p0_c,
        2 * p0_c * p1_c,
        p1_c * p1_c + 2 * p0_c * p2_c,
        2 * p1_c * p2_c,
        p2_c * p2_c,
    ]
    assert sum(pi_c) == 1 and round(float(pi_c[1]), 5) == 0.11643
    assert pi_c == [
        Fraction(21233664, 24137569),
        Fraction(47775744, 410338673),
        Fraction(27030528, 6975757441),
        Fraction(10368, 6975757441),
        Fraction(1, 6975757441),
    ]
    delta0_ex = 1 - pi_c[0]
    delta1_ex = 1 - pi_c[0] - pi_c[1]
    assert delta0_ex == sum(pi_c[1:]) == Fraction(2903905, 24137569)
    assert delta1_ex == sum(pi_c[2:]) == Fraction(1590641, 410338673)
    assert delta1_ex.numerator * 17 == 27040897 and delta1_ex.denominator * 17 == 6975757441
    eps_bar0_ex = (c_round / (1 - delta0_ex)) * pi_c[0]
    eps_bar1_ex = (c_round / (1 - delta1_ex)) * (pi_c[0] + q_ex * pi_c[1])
    assert eps_bar0_ex == Fraction(1, 81) and eps_bar1_ex == Fraction(221, 6237)

    # Đối chứng tổ hợp chính xác 100% trên 15^4 = 50,625 mặt nạ S_7^2 cho cả 5 tầng corank(A^square) thuộc {0..4}
    assert pow(4, 2, 17) == 16 and pow(13, 2, 17) == 16
    hb17 = [decompose_q(r, alpha_ex, q_ex)[0] for r in range(q_ex)]
    s7_r17 = [(a0 % 17, a1 % 17) for a0 in range(-7, 8) for a1 in range(-7, 8)]
    all_r17 = [(x0, x1) for x0 in range(17) for x1 in range(17)]

    def crt_poly17(v1: int, v2: int) -> tuple[int, int]:
        return ((9 * (v1 + v2)) % 17, (15 * (v1 - v2)) % 17)

    def mul_r17(pa: tuple[int, int], pb: tuple[int, int]) -> tuple[int, int]:
        return ((pa[0] * pb[0] - pa[1] * pb[1]) % 17, (pa[0] * pb[1] + pa[1] * pb[0]) % 17)

    def corank_f17(m2: list[list[int]]) -> int:
        if all(m2[r][c] % 17 == 0 for r in range(2) for c in range(2)):
            return 2
        return 0 if ((m2[0][0] * m2[1][1] - m2[0][1] * m2[1][0]) % 17) != 0 else 1

    d_r2a, d_r2b = [[2, 3], [5, 11]], [[4, 1], [6, 9]]
    d_r1a, d_r1b = [[3, 5], [6, 10]], [[7, 2], [4, 6]]
    d_r0 = [[0, 0], [0, 0]]
    for d1, d2, exp_cr in (
        (d_r2a, d_r2b, 0),
        (d_r1a, d_r2b, 1),
        (d_r2a, d_r1b, 1),
        (d_r1a, d_r1b, 2),
        (d_r0, d_r2b, 2),
        (d_r0, d_r1b, 3),
        (d_r0, d_r0, 4),
    ):
        assert corank_f17(d1) + corank_f17(d2) == exp_cr
        amat = [[crt_poly17(d1[r][c], d2[r][c]) for c in range(2)] for r in range(2)]
        col0_ker: dict[tuple[int, int, int, int], int] = {}
        for y1 in all_r17:
            u0, u1 = mul_r17(amat[0][0], y1), mul_r17(amat[1][0], y1)
            k_u = (u0[0], u0[1], u1[0], u1[1])
            col0_ker[k_u] = col0_ker.get(k_u, 0) + 1
        ker_sz = 0
        for y2 in all_r17:
            v0, v1 = mul_r17(amat[0][1], y2), mul_r17(amat[1][1], y2)
            ker_sz += col0_ker.get(((-v0[0]) % 17, (-v0[1]) % 17, (-v1[0]) % 17, (-v1[1]) % 17), 0)
        assert ker_sz == q_ex ** exp_cr

        col0_s7: dict[tuple[int, int, int, int], int] = {}
        col1_s7: dict[tuple[int, int, int, int], int] = {}
        for y_p in s7_r17:
            u0, u1 = mul_r17(amat[0][0], y_p), mul_r17(amat[1][0], y_p)
            ku = (u0[0], u0[1], u1[0], u1[1])
            col0_s7[ku] = col0_s7.get(ku, 0) + 1
            v0, v1 = mul_r17(amat[0][1], y_p), mul_r17(amat[1][1], y_p)
            kv = (v0[0], v0[1], v1[0], v1[1])
            col1_s7[kv] = col1_s7.get(kv, 0) + 1
        w_hist = [0] * 256
        for (u00, u01, u10, u11), cu in col0_s7.items():
            for (v00, v01, v10, v11), cv in col1_s7.items():
                w_idx = (
                    hb17[(u00 + v00) % 17]
                    + 4 * hb17[(u01 + v01) % 17]
                    + 16 * hb17[(u10 + v10) % 17]
                    + 64 * hb17[(u11 + v11) % 17]
                )
                w_hist[w_idx] += cu * cv
        assert sum(w_hist) == 50625
        eps_a = Fraction(max(w_hist), 50625)
        assert dirichlet_lb <= eps_a <= min(Fraction(1, 1), c_round * (q_ex ** exp_cr))

    # Kiểm chứng thêm ma trận chữ nhật A thuộc R_17^{3x2} (k=3 > l=2) có corank(A^square) = 1
    a_rect = [[crt_poly17(d_r1a[r][c], d_r2b[r][c]) for c in range(2)] for r in range(2)] + [[(3, 7), (11, 2)]]
    c0_rect: dict[tuple[int, int, int, int, int, int], int] = {}
    c1_rect: dict[tuple[int, int, int, int, int, int], int] = {}
    for y_p in s7_r17:
        u0, u1, u2 = mul_r17(a_rect[0][0], y_p), mul_r17(a_rect[1][0], y_p), mul_r17(a_rect[2][0], y_p)
        ku3 = (u0[0], u0[1], u1[0], u1[1], u2[0], u2[1])
        c0_rect[ku3] = c0_rect.get(ku3, 0) + 1
        v0, v1, v2 = mul_r17(a_rect[0][1], y_p), mul_r17(a_rect[1][1], y_p), mul_r17(a_rect[2][1], y_p)
        kv3 = (v0[0], v0[1], v1[0], v1[1], v2[0], v2[1])
        c1_rect[kv3] = c1_rect.get(kv3, 0) + 1
    w_rect = [0] * 4096
    for u6, cu in c0_rect.items():
        for v6, cv in c1_rect.items():
            idx6 = 0
            for t_i in range(5, -1, -1):
                idx6 = (idx6 << 2) | hb17[(u6[t_i] + v6[t_i]) % 17]
            w_rect[idx6] += cu * cv
    eps_rect = Fraction(max(w_rect), 50625)
    assert Fraction(1, 4096) <= eps_rect <= c_round * q_ex

    # Mục 5.4--5.7: Đầy đủ bộ ba Ví dụ 25--27 trên Z_{29}[x]/(x^2 + 1) (ex:stmsis-extraction, ex:forking-msis, ex:sefcma-msis-extract)
    a_29, t_29, c_29, z1_29 = [7, 19], [15, 22], [0, 1], [3, -4]
    assert [power2round_q(v, 2, 29) for v in t_29] == [(4, -1), (5, 2)]
    t1_29, t0_29 = [4, 5], [-1, 2]
    az1_29 = p_mul_rq(a_29, z1_29, 2, 29)
    ct_29 = p_mul_rq(c_29, t_29, 2, 29)
    ct1_29 = p_mul_rq(c_29, t1_29, 2, 29)
    assert az1_29 == [10, 0] and ct_29 == [7, 15]
    r1_st = [(az - 4 * ct1) % 29 for az, ct1 in zip(az1_29, ct1_29)]
    v1_29 = [use_hint_q(hb, rv, 4, 29) for hb, rv in zip((1, 0), r1_st)]
    assert r1_st == [1, 13] and v1_29 == [1, 3]
    assert [use_hint_q(hb, rv, 4, 29) for hb, rv in zip((0, 0), r1_st)] == [0, 3]
    assert [decompose_q((az - ct) % 29, 4, 29)[0] for az, ct in zip(az1_29, ct_29)] == [1, 3]
    u1_29 = [mods_sym(rv - 4 * vv, 29) for rv, vv in zip(r1_st, v1_29)]
    u2_29 = [mods_sym(v, 29) for v in p_mul_rq(c_29, t0_29, 2, 29)]
    e1_29 = [u2v - u1v for u1v, u2v in zip(u1_29, u2_29)]
    assert u1_29 == [-3, 1] and u2_29 == [-2, -1] and e1_29 == [1, -2]
    assert [(e1_29[u] + az1_29[u] - ct_29[u]) % 29 for u in range(2)] == [4, 12]
    assert max(abs(v) for p in (e1_29, z1_29, c_29) for v in p) == 4 <= 7

    e2_29, z2_fork, c2_fork = [4, -3], [-5, -3], [0, -1]
    az2_fork = p_mul_rq(a_29, z2_fork, 2, 29)
    ct2_fork = p_mul_rq(c2_fork, t_29, 2, 29)
    assert [(e2_29[u] + az2_fork[u] - ct2_fork[u]) % 29 for u in range(2)] == [4, 12]
    z_msis_29 = ([e1_29[u] - e2_29[u] for u in range(2)], [z1_29[u] - z2_fork[u] for u in range(2)], [c_29[u] - c2_fork[u] for u in range(2)])
    assert z_msis_29 == ([-3, 1], [8, -1], [0, 2])
    assert max(abs(v) for p in z_msis_29 for v in p) == 8 <= 14
    az_diff_f = p_mul_rq(a_29, z_msis_29[1], 2, 29)
    ct_diff_f = p_mul_rq(t_29, z_msis_29[2], 2, 29)
    assert [(z_msis_29[0][u] + az_diff_f[u] - ct_diff_f[u]) % 29 for u in range(2)] == [0, 0]

    z2_sef, h2_sef = [1, 1], (1, 1)
    r2_sef = [(az - 4 * ct1) % 29 for az, ct1 in zip(p_mul_rq(a_29, z2_sef, 2, 29), ct1_29)]
    assert r2_sef == [8, 10] and decompose_q(8, 4, 29) == (2, 0) and decompose_q(10, 4, 29) == (2, 2)
    assert [use_hint_q(hb, rv, 4, 29) for hb, rv in zip(h2_sef, r2_sef)] == [1, 3] == v1_29
    dz_sef = [z1_29[u] - z2_sef[u] for u in range(2)]
    adz_sef = [mods_sym(v, 29) for v in p_mul_rq(a_29, dz_sef, 2, 29)]
    du_sef = [-v for v in adz_sef]
    assert dz_sef == [2, -5] and adz_sef == [-7, 3] and du_sef == [7, -3]
    assert [(du_sef[u] + p_mul_rq(a_29, dz_sef, 2, 29)[u]) % 29 for u in range(2)] == [0, 0]
    assert max(abs(v) for v in du_sef + dz_sef) == 7 <= 14

    # Mục 6: Ví dụ ex:bkz-coresvp-calc và Ví dụ 32 (ex:rom-m2-m5-puncturing-check: Delta_disc < 0)
    assert [(round(0.292 * b_v, 2), round(0.265 * b_v, 2)) for b_v in (422, 624, 863)] == [
        (123.22, 111.83), (182.21, 165.36), (252.0, 228.7)
    ]
    l2_q_std = math.log2(Q_STD)
    for n_p, k_p, l_p, tz_p, exp_bm0, exp_cf, exp_dd, exp_qb, exp_guess in (
        (256, 12, 5, 1547266, 1432, 418.14, -102.84, 526.18, 4415.4),
        (256, 17, 7, 2652162, 2000, 584.00, -159.82, 705.76, 2871.7),
        (512, 11, 5, 2586626, 2655, 775.26, -182.17, 937.90, 3919.6),
    ):
        cf_p, bm0_p, qb_p, _ = est_iso_msis_s2(n_p, Q_STD, k_p, l_p + 1, tz_p)
        dd_p = l2_q_std * (l2_q_std - 4.0 * (n_p * k_p) * LOG2_DELTA0[bm0_p])
        guess_p = -(n_p * k_p) * math.log2((2.0 * tz_p + 1.0) / Q_STD)
        assert bm0_p == exp_bm0 and round(cf_p, 2) == exp_cf and dd_p < 0.0
        assert round(dd_p, 2) == exp_dd and round(qb_p, 2) == exp_qb and round(guess_p, 1) == exp_guess

    # Khóa bổ sung các ví dụ còn lại Mục 2--7 (Ví dụ 12, 14, 19, 21--23, 31, 35) và biên nội dòng Mục 3/6
    ay0_ex12 = p_mul_rq([5, 14, 29, 3], [3, -6, -7, 4], 4, 41)
    assert ay0_ex12 == [16, 40, 38, 3] and [decompose_q(v, 8, 41)[0] for v in ay0_ex12] == [2, 0, 0, 0]
    a14_l1 = [(1 + 4 * 16) % 17, (0 + 4 * 2) % 17, (1 - 4 * 16) % 17, (0 - 4 * 2) % 17]
    ex14_ntt = [(a14_l1[0] + 2 * a14_l1[1]) % 17, (a14_l1[0] - 2 * a14_l1[1]) % 17, (a14_l1[2] + 8 * a14_l1[3]) % 17, (a14_l1[2] - 8 * a14_l1[3]) % 17]
    assert a14_l1 == [14, 8, 5, 9] and ex14_ntt == [13, 15, 9, 1] and [(v * v) % 17 for v in ex14_ntt] == [16, 4, 13, 1]
    assert p_mul_rq([1, 0, 16, 2], [1, 0, 16, 2], 4, 17) == [0, 4, 11, 4]
    assert [decompose_q(r, 8, 41) for r in range(36, 41)] == [(4, 4), (0, -4), (0, -3), (0, -2), (0, -1)]
    assert make_hint_q(3, 39, 8, 41) == 0 and make_hint_q(-4, 39, 8, 41) == 1 and use_hint_q(1, 39, 8, 41) == 4
    assert Fraction(1, 8) / (Fraction(1, 8) + Fraction(1, 12)) == Fraction(3, 5)
    assert abs(Fraction(1, 6) - Fraction(1, 4)) == Fraction(1, 12)
    t1_ex22 = 2 * (1 << 10) * ((1 << 20) + (1 << 10) + 1) * (2.0 ** -45) / 0.25
    t2_ex22 = (1 << 10) * (2.0 ** -45) * ((1 << 10) + 1) / (2.0 * (0.25 ** 2))
    assert round(t1_ex22 * 1e4, 2) == 2.44 and round(math.log2(t1_ex22), 2) == -12.0
    assert round(t2_ex22 * 1e7, 2) == 2.39 and round(math.log2(t2_ex22), 2) == -22.0
    l2_sig87 = 0.5 * math.log2(2.0)
    nl1_87 = 256 * 7 + 1
    ex31_b863 = [
        m_s for m_s in range(1, 2049)
        if l2_sig87 + _HALF_LOG2_B[863] <= (2 * 863 - (m_s + nl1_87) - 1) * LOG2_DELTA0[863] + (m_s / (m_s + nl1_87)) * l2_q_std
        and not (l2_sig87 + _HALF_LOG2_B[862] <= (2 * 862 - (m_s + nl1_87) - 1) * LOG2_DELTA0[862] + (m_s / (m_s + nl1_87)) * l2_q_std)
    ]
    assert ex31_b863[0] == 1706 and ex31_b863[-1] == 1789
    best_m_ex31 = max(range(1, 2049), key=lambda m_s: (2 * 863 - (m_s + nl1_87) - 1) * LOG2_DELTA0[863] + (m_s / (m_s + nl1_87)) * l2_q_std)
    assert best_m_ex31 == 1747 and best_m_ex31 + nl1_87 == 3540
    assert l2_sig87 + _HALF_LOG2_B[870] <= (2 * 870 - 3841 - 1) * LOG2_DELTA0[870] + (2048 / 3841) * l2_q_std
    assert not (l2_sig87 + _HALF_LOG2_B[869] <= (2 * 869 - 3841 - 1) * LOG2_DELTA0[869] + (2048 / 3841) * l2_q_std)
    u_iso_ex35 = math.sqrt(3072.0) * 523777.0
    u_sp_ex35 = math.sqrt(128.0 * (523777.0 ** 2) + 2944.0 * (261888.0 ** 2))
    assert round(u_iso_ex35 / 1e7, 3) == 2.903 and round(u_sp_ex35 / 1e7, 3) == 1.540 and round(u_iso_ex35 / u_sp_ex35, 2) == 1.89
    assert 1.00081 < (2.0 ** LOG2_DELTA0[3212]) and (2.0 ** LOG2_DELTA0[376]) < 1.00416
    assert (2 * (131072 - 78) - 1) / 262143.0 - (2 * (131072 - 78) - 1) / 262144.0 < 4e-6


def verify_deterministic_hint_mc_rom_suites(n_samples: int = 8) -> None:
    # Kiểm chứng Monte Carlo tất định phân phối wt(h) và p_omega trên khóa thực cho ROM-M2/M3/M5.
    specs = (
        ("ROM-M2", 256, 12, 5, 2, 61, 19, 261888, 13, 128),
        ("ROM-M3", 256, 17, 7, 1, 136, 20, 523776, 12, 96),
        ("ROM-M5", 512, 11, 5, 1, 120, 20, 523776, 12, 96),
    )
    for sname, n, k, l, eta, tau, ug1, g2, d, om in specs:
        beta = tau * eta
        m_bins = (Q_STD - 1) // (2 * g2)
        xi = hashlib.shake_256(sname.encode() + b"|mc-key").digest(32)
        seed_exp = hashlib.shake_256(xi + bytes([k, l])).digest(96)
        rho, rho_prime = seed_exp[:32], seed_exp[32:96]
        s1, s2 = expand_s_shake256(rho_prime, n, l, k, eta)
        s1_hat = [ntt_radix2(p, n) for p in s1]
        t0_hat = []
        for i in range(k):
            acc_hat = [0] * n
            for j in range(l):
                xof = hashlib.shake_128(rho + bytes([j, i])).digest(4 * n)
                coeffs, pos = [], 0
                while len(coeffs) < n:
                    if pos + 3 > len(xof):
                        xof = hashlib.shake_128(rho + bytes([j, i])).digest(len(xof) * 2)
                    val = int.from_bytes(xof[pos : pos + 3], "little") & 0x7FFFFF
                    pos += 3
                    if val < Q_STD:
                        coeffs.append(val)
                for u in range(n):
                    acc_hat[u] = (acc_hat[u] + coeffs[u] * s1_hat[j][u]) % Q_STD
            ti = [(cv + s2[i][u]) % Q_STD for u, cv in enumerate(intt_radix2(acc_hat, n))]
            t0_hat.append(ntt_radix2([power2round_q(cv, d, Q_STD)[1] for cv in ti], n))
        rng_seed = int.from_bytes(hashlib.shake_256(sname.encode() + b"|mc-rng").digest(8), "little")
        prng = random.Random(rng_seed)
        r0_bound = g2 - beta - 1
        span_r0 = 2 * r0_bound + 1
        randbelow = prng.randrange
        wts = []
        for s_idx in range(n_samples):
            c_seed = hashlib.shake_256(sname.encode() + s_idx.to_bytes(4, "little")).digest(64)
            c_hat = ntt_radix2(sample_in_ball_gen(c_seed, n, tau), n)
            wt_h = 0
            for i in range(k):
                ct0_i = intt_radix2([(c_hat[u] * t0_hat[i][u]) % Q_STD for u in range(n)], n)
                for v_u in (mods_sym(v, Q_STD) for v in ct0_i):
                    assert abs(v_u) < g2
                    if v_u == 0:
                        continue
                    r0_u = randbelow(span_r0) - r0_bound
                    if v_u > 0:
                        if r0_u + v_u > g2:
                            wt_h += 1
                    elif (r0_u + v_u < -g2) if randbelow(m_bins) == 0 else (r0_u + v_u <= -g2):
                        wt_h += 1
            wts.append(wt_h)
        mu_h, l2_tail = chernoff_ternary_tail_log2(n, k, d, g2, beta, tau, om)
        mean_w, max_w = statistics.mean(wts), max(wts)
        p_om_mc = sum(1 for w in wts if w > om) / len(wts)
        assert abs(mean_w - mu_h) <= 5.0 and max_w <= om and p_om_mc == 0.0
        n_sym, _ = nrep_metrics_ternary(n, Q_STD, k, l, 1 << ug1, g2, beta, l2_tail)
        n_sym_ch = n_sym / (1.0 - 2.0 ** l2_tail)
        assert round(n_sym, 2) == round(n_sym_ch, 2) == round(n_sym / (1.0 - p_om_mc), 2)


# ==============================================================================
# KHỐI 4: TIÊU CHUẨN NGUYÊN TỐ LUCAS, CHỨNG MINH VÔ NGHIỆM & KIỂM CHỨNG 4 CHẶNG
# ==============================================================================


def factorize_int(n: int) -> list[int]:
    # Phân tích ra danh sách các ước nguyên tố phân biệt của số nguyên dương n.
    primes, d = [], 2
    while d * d <= n:
        if n % d == 0:
            primes.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        primes.append(n)
    return primes


def verify_solinas_ntt_prime(q: int, min_two_n: int = 512) -> tuple[bool, int, int, int]:
    # Chứng minh tính nguyên tố tất định theo Định lý Lucas, tìm zeta_512 và Q_inv 32-bit.
    if q < 3 or (q - 1) % min_two_n != 0:
        return False, 0, 0, 0
    p_divs = factorize_int(q - 1)
    g_found = 0
    for g in range(2, q):
        if pow(g, q - 1, q) != 1:
            return False, 0, 0, 0
        if all(pow(g, (q - 1) // p, q) != 1 for p in p_divs):
            g_found = g
            break
    if g_found == 0:
        return False, 0, 0, 0
    z0 = pow(g_found, (q - 1) // 512, q)
    z512 = min(pow(z0, 2 * u + 1, q) for u in range(256))
    assert pow(z512, 256, q) == q - 1
    qinv_u = pow(q, -1, 1 << 32)
    qinv = qinv_u - (1 << 32) if qinv_u >= (1 << 31) else qinv_u
    assert (q * qinv - 1) % (1 << 32) == 0
    return True, g_found, z512, qinv


_CRT_LB_CACHE: dict[tuple[int, int, int, int], tuple[list[float], list[float], float]] = {}
_ANALYTIC_LB_CACHE: dict[tuple[int, int, int], int] = {}


def _all_divisors(num: int) -> list[int]:
    # Liệt kê toàn bộ ước nguyên dương của num từ phân tích thừa số nguyên tố.
    divs = [1]
    rem = num
    for p in factorize_int(num):
        pw = 1
        mults = []
        while rem % p == 0:
            rem //= p
            pw *= p
            mults.append(pw)
        divs += [d * m for d in divs[:] for m in mults]
    divs.sort()
    return divs


def min_rom_loss_crt_lower_bound(
    n: int,
    q: int,
    l: int,
    gamma1: int,
    gamma2: int,
    one_minus_p_ub: float,
    q_s_log: int,
    q_h_log: int,
    reject_thresh_log2: float = -128.0,
) -> float:
    # Cận dưới toán học nghiêm ngặt cho log_2(min_{0 <= a <= n*l} Delta_ROM(a)) dùng tử/mẫu nguyên.
    assert 0.0 < one_minus_p_ub <= 1.0
    prec = max(300 + math.ceil(q_h_log * 1.6), l * l * 12 + 40)
    c_ratio_lb = _F80_CTX.divide(Decimal(2 * gamma2 + 1), Decimal(2 * gamma1))
    log2_c_fips = math.nextafter((n * l) * _decimal_log2_lower(c_ratio_lb), -math.inf)
    qs = float(1 << q_s_log)
    qh_tot = float((1 << q_h_log) + (1 << q_s_log) + 1)
    n_rep_lb = math.nextafter(1.0 / one_minus_p_ub, -math.inf)
    c_lin = math.nextafter(math.log2(2.0 * qs * qh_tot * n_rep_lb), -math.inf)
    c_quad = math.nextafter(math.log2(0.5 * qs * (qs + 1.0) * (n_rep_lb ** 2)), -math.inf)

    cap = min(n * l + 1, 66 + q_h_log // 4)
    q_int = int(q)
    while True:
        ckey = (n, q_int, l, cap)
        if ckey not in _CRT_LB_CACHE:
            fctx = Context(prec=prec, rounding=ROUND_FLOOR)
            cctx = Context(prec=prec, rounding=ROUND_CEILING)
            qd = Decimal(q_int)
            ps_lb = []
            for s in range(l + 1):
                num_int, den_int = 1, q_int ** (l * l)
                for i in range(l - s):
                    num_int *= (q_int ** l - q_int ** i) ** 2
                    den_int *= q_int ** (l - s) - q_int ** i
                num_dec = fctx.create_decimal(num_int)
                den_dec = cctx.create_decimal(den_int)
                ps_lb.append(fctx.divide(num_dec, den_dec))

            def pmul_fl(a_arr: list[Decimal], b_arr: list[Decimal]) -> list[Decimal]:
                olen = min(cap, len(a_arr) + len(b_arr) - 1)
                out = [Decimal(0)] * olen
                for i, ai in enumerate(a_arr):
                    if ai == 0 or i >= olen:
                        continue
                    for j in range(min(len(b_arr), olen - i)):
                        bj = b_arr[j]
                        if bj != 0:
                            out[i + j] = fctx.add(out[i + j], fctx.multiply(ai, bj))
                return out

            pis_lb, base, exp = [Decimal(1)], ps_lb[:], n
            while exp > 0:
                if exp & 1:
                    pis_lb = pmul_fl(pis_lb, base)
                exp >>= 1
                if exp > 0:
                    base = pmul_fl(base, base)
            suf_lb = [Decimal(0)] * len(pis_lb)
            for idx in range(len(pis_lb) - 2, -1, -1):
                suf_lb[idx] = fctx.add(suf_lb[idx + 1], pis_lb[idx + 1])
            a_max = n * l if cap == n * l + 1 else len(pis_lb) - 2
            da_l2, sw_l2 = [], []
            sw_acc, q_pw = Decimal(0), Decimal(1)
            for j, pj in enumerate(pis_lb):
                if j > 0:
                    q_pw = fctx.multiply(q_pw, qd)
                sw_acc = fctx.add(sw_acc, fctx.multiply(pj, q_pw))
                if j <= a_max:
                    da_l2.append(_decimal_log2_lower(suf_lb[j]) if suf_lb[j] > 0 else -1e9)
                    sw_l2.append(_decimal_log2_lower(sw_acc))
            _CRT_LB_CACHE[ckey] = (da_l2, sw_l2, _decimal_log2_lower(sw_acc))

        da_l2, sw_l2, sw_cap_l2 = _CRT_LB_CACHE[ckey]
        best_head = math.inf
        for l2_da, l2_sw in zip(da_l2, sw_l2):
            l2_eps = math.nextafter(log2_c_fips + l2_sw, -math.inf)
            t1 = math.nextafter(c_lin + l2_eps, -math.inf)
            t2 = math.nextafter(c_quad + l2_eps, -math.inf)
            if l2_da > -1e8:
                mt = max(t1, t2, l2_da)
                val = mt + math.log2(2.0 ** (t1 - mt) + 2.0 ** (t2 - mt) + 2.0 ** (l2_da - mt))
            else:
                mt = max(t1, t2)
                val = mt + math.log2(2.0 ** (t1 - mt) + 2.0 ** (t2 - mt))
            if val < best_head:
                best_head = val
        best_head = math.nextafter(best_head, -math.inf)
        if cap == n * l + 1:
            l2_tail = math.inf
            break
        l2_tail = math.nextafter(math.nextafter(c_lin + log2_c_fips, -math.inf) + sw_cap_l2, -math.inf)
        if best_head <= reject_thresh_log2 or l2_tail > reject_thresh_log2:
            break
        cap = min(n * l + 1, cap * 2)

    glb = min(best_head, l2_tail)
    if glb > reject_thresh_log2:
        assert cap == n * l + 1 or l2_tail > reject_thresh_log2
    return glb


def _msis_fast_fail_witness(
    n: int,
    k: int,
    l_cols: int,
    b_inf: int,
    b_req: int,
    log2_q: float,
    l_cols_max: int | None = None,
) -> bool:
    # Chứng nhân tất định dọc đường đi nhị phân chứng minh b_m0 <= b_req - 1 với mọi lc thuộc [l_cols, lc_hi].
    lc_hi = l_cols if l_cols_max is None else l_cols_max
    assert lc_hi >= l_cols
    nk = n * k
    if n * (k + lc_hi) < b_req - 1 or B_MAX < b_req - 1:
        return True
    b_test = b_req - 1
    if b_test < 50:
        return False
    lc_eff = max(l_cols, (b_test + n - 1) // n - k)
    d_eff = n * (k + lc_eff)
    w_lo = max(b_test, nk + 1)
    if w_lo > d_eff:
        return False
    sq2 = math.sqrt(2.0)

    def ew_at(b_val: int, w: int) -> float:
        l2_len = w * LOG2_DELTA0[b_val] + (nk * log2_q) / w
        if l2_len > 500.0:
            return -1e18
        p1 = math.erf(b_inf / (sq2 * ((2.0 ** l2_len) / math.sqrt(w))))
        return -1e18 if p1 <= 0.0 else w * math.log2(p1)

    cap_test = -LOG2_SIEVE_CAP * b_test
    tl, th = w_lo, d_eff
    w_star = -1
    while th - tl > 3:
        m1, m2 = tl + (th - tl) // 3, th - (th - tl) // 3
        v1, v2 = ew_at(b_test, m1), ew_at(b_test, m2)
        if v1 >= cap_test:
            w_star = m1
            break
        if v2 >= cap_test:
            w_star = m2
            break
        if v1 < v2:
            tl = m1 + 1
        else:
            th = m2 - 1
    if w_star < 0:
        for wc in range(tl, th + 1):
            if ew_at(b_test, wc) >= cap_test:
                w_star = wc
                break
    if w_star < 0:
        return False

    # Kiểm chứng tất định mọi điểm giữa mid > b_test trên đường đi tìm kiếm nhị phân của est_iso_msis_s2
    mids_above: set[int] = set()
    distinct_his = {min(B_MAX, n * (k + lc)) for lc in range(lc_eff, lc_hi + 1)}
    for hi_0 in distinct_his:
        lo_s, hi_s = 50, hi_0
        while lo_s < hi_s and hi_s > b_test:
            mid_s = (lo_s + hi_s) // 2
            if mid_s > b_test:
                mids_above.add(mid_s)
                hi_s = mid_s
            elif mid_s == b_test:
                hi_s = b_test
            else:
                lo_s = mid_s + 1

    for mid_b in mids_above:
        cap_m = -LOG2_SIEVE_CAP * mid_b
        w1 = max(w_star, mid_b)
        if w1 <= d_eff and ew_at(mid_b, w1) >= cap_m:
            continue
        w_opt_m = int(round(math.sqrt(nk * log2_q / LOG2_DELTA0[mid_b])))
        w2 = min(d_eff, max(mid_b, nk + 1, w_opt_m))
        if w2 <= d_eff and ew_at(mid_b, w2) >= cap_m:
            continue
        return False
    return True


@functools.lru_cache(maxsize=4096)
def _pow_n_cached(base: int, n_deg: int) -> int:
    # Bộ nhớ đệm lũy thừa nguyên chính xác base^n_deg phục vụ cắt tỉa nhân chéo không sai số.
    return base ** n_deg


def _pow_ratio_ub(num_i: int, den_i: int, exp_i: int) -> float:
    # Cận trên làm tròn có hướng lên nghiêm ngặt cho (num_i / den_i)^exp_i với 0 < num_i <= den_i.
    if exp_i <= 0:
        return 1.0
    base_ub = math.nextafter(float(num_i) / float(den_i), math.inf)
    acc, cur, e = 1.0, base_ub, exp_i
    while e > 0:
        if e & 1:
            acc = math.nextafter(acc * cur, math.inf)
        e >>= 1
        if e > 0:
            cur = math.nextafter(cur * cur, math.inf)
    return min(1.0, acc)


def _prob_lt_one_sixth_exact(
    num_rz: int, den_rz: int, l_rep: int, num_p0: int, den_p0: int, k_rep: int, n_deg: int
) -> bool:
    # Kiểm chứng bất đẳng thức số nguyên chính xác 100%:
    # (num_rz / den_rz)^(n*l) * (num_p0 / den_p0)^(n*k) < 1/6 (khong dung dung sai dau phay dong heuristic).
    if num_rz <= 0 or num_p0 <= 0:
        return True
    approx = 1.0
    if l_rep > 0:
        approx *= (num_rz / den_rz) ** (n_deg * l_rep)
    if k_rep > 0:
        approx *= (num_p0 / den_p0) ** (n_deg * k_rep)
    if approx > 0.1666667:
        return False
    ub = math.nextafter(
        _pow_ratio_ub(num_rz, den_rz, n_deg * l_rep) * _pow_ratio_ub(num_p0, den_p0, n_deg * k_rep),
        math.inf,
    )
    if math.nextafter(6.0 * ub, math.inf) < 1.0:
        return True
    lhs, rhs = 6, 1
    if l_rep > 0:
        lhs *= _pow_n_cached(num_rz, n_deg) ** l_rep
        rhs *= _pow_n_cached(den_rz, n_deg) ** l_rep
    if k_rep > 0:
        lhs *= _pow_n_cached(num_p0, n_deg) ** k_rep
        rhs *= _pow_n_cached(den_p0, n_deg) ** k_rep
    return lhs < rhs


def _chernoff_tail_lb_log2(n: int, k: int, d: int, g2: int, beta: int, tau: int, om: int) -> tuple[float, float]:
    # Cận dưới làm tròn có hướng xuống nghiêm ngặt cho log_2 đuôi Chernoff thông qua (om - mu) - om*ln(om/mu).
    var_lb = math.nextafter((tau * ((1 << (2 * d)) - 1)) / 12.0, -math.inf)
    sig_lb = math.nextafter(math.sqrt(var_lb), -math.inf)
    c2pi_lb = math.nextafter(math.sqrt(math.nextafter(2.0 / math.pi, -math.inf)), -math.inf)
    num_lb = math.nextafter(math.nextafter((n * k) * c2pi_lb, -math.inf) * sig_lb, -math.inf)
    mu_lb = math.nextafter(num_lb / float(2 * (g2 - beta)), -math.inf)
    if om <= mu_lb:
        return mu_lb, 0.0
    ratio_ub = math.nextafter(float(om) / mu_lb, math.inf)
    ln_ub = math.nextafter(math.log(ratio_ub), math.inf)
    neg_lb = math.nextafter(
        math.nextafter(float(om) - mu_lb, -math.inf) - math.nextafter(float(om) * ln_ub, math.inf),
        -math.inf,
    )
    ln2_lb = math.nextafter(math.log(2.0), -math.inf)
    return mu_lb, math.nextafter(neg_lb / ln2_lb, -math.inf)


def prove_ternary_level_infeasible(q_cand: int, lam: int, n: int) -> bool:
    # Chứng minh vô nghiệm chặt chẽ cho cả hai mô hình mẫu số bằng nhân chéo nguyên và làm tròn có hướng.
    if (q_cand - 1) % (2 * n) != 0:
        return True
    q_bits = math.ceil(math.log2(q_cand))
    half_qm1 = (q_cand - 1) // 2
    l2_qh = math.log2((1 << lam) + (1 << 64) + 1)
    rom_thresh = lam - 0.005001
    msis_req = 2.0 * rom_thresh + l2_qh
    b_req = next(b for b in range(50, B_MAX + 1) if 0.292 * b >= msis_req)
    tau_min = next((t for t in range(1, (2 * n) // 3 + 1) if (1 << t) * comb(n, t) >= (1 << (2 * lam))), 0)
    if tau_min == 0:
        return True
    g2_divs = [
        g2 for g2 in _all_divisors(half_qm1)
        if 4 * g2 < q_cand and g2 > tau_min and 2 * (2 * g2 + 1 + tau_min) < half_qm1
    ]
    ug1_list = [u for u in range(1, q_bits) if 2 * (1 << u) < q_cand and (1 << u) > tau_min]
    if not ug1_list or not g2_divs:
        return True
    log2_q = math.log2(q_cand)
    mlwe_cache: dict[tuple[int, int, int], float] = {}
    qh_tot_f = float(1 << lam) + float(1 << 64) + 1.0
    c_lin_min = math.nextafter(math.log2(2.0 * float(1 << 64) * qh_tot_f), -math.inf)

    for g2 in g2_divs:
        m_div = (q_cand - 1) // (2 * g2)
        for ug1 in ug1_list:
            g1 = 1 << ug1
            c_rat_1 = _log2_ratio_lb(2 * g2 + 1, 2 * g1)
            for eta in itertools.count(1):
                min_beta = tau_min * eta
                if min_beta >= g1 or min_beta >= g2:
                    break
                num_rz_s, den_rz_s = 2 * g1 - 2 * min_beta - 1, 2 * g1 - 1
                num_p0_s, den_p0_s = 2 * (g2 - min_beta) - 1, 2 * g2
                assert num_rz_s * (2 * g1) > num_rz_s * den_rz_s
                assert num_p0_s * q_cand > (m_div * num_p0_s) * den_p0_s
                if _prob_lt_one_sixth_exact(num_rz_s, den_rz_s, 1, num_p0_s, den_p0_s, 1, n):
                    break
                for l in itertools.count(1):
                    if _prob_lt_one_sixth_exact(num_rz_s, den_rz_s, l, num_p0_s, den_p0_s, l, n):
                        break
                    l2_pi0 = _log2_pi0_lower(q_cand, l, n)
                    c_base_lb = math.nextafter(c_lin_min + l2_pi0, -math.inf)
                    if math.nextafter(c_base_lb + math.nextafter((n * l) * c_rat_1, -math.inf), -math.inf) > -rom_thresh:
                        continue
                    rz_ub_l = _pow_ratio_ub(num_rz_s, den_rz_s, n * l)
                    for k in itertools.count(l):
                        if _prob_lt_one_sixth_exact(num_rz_s, den_rz_s, l, num_p0_s, den_p0_s, k, n):
                            break
                        min_2z = 2 * max(g1 - ((2 * n) // 3) * eta, 2 * g2 + 1 + tau_min)
                        if min_2z >= half_qm1 or _msis_fast_fail_witness(n, k, l + 1, min_2z, b_req, log2_q):
                            continue
                        p_acc_ub = min(1.0, math.nextafter(rz_ub_l * _pow_ratio_ub(num_p0_s, den_p0_s, n * k), math.inf))
                        l2_dr_0 = min_rom_loss_crt_lower_bound(n, q_cand, l, g1, g2, p_acc_ub, 64, lam, -rom_thresh)
                        if l2_dr_0 > -rom_thresh:
                            continue
                        mkey = (k, l, eta)
                        if mkey not in mlwe_cache:
                            mlwe_cache[mkey] = est_mlwe_coresvp(n, q_cand, k, l, eta)[2]
                        if mlwe_cache[mkey] < rom_thresh:
                            continue
                        for d in range(1, q_bits):
                            if power2round_q(q_cand - 1, d, q_cand)[0] >= (1 << (q_bits - d)):
                                continue
                            for tau in range(tau_min, (2 * n) // 3 + 1):
                                beta, ct0 = tau * eta, tau * (1 << (d - 1))
                                if beta >= g1 or beta >= g2 or ct0 >= g2:
                                    break
                                tz = 2 * max(g1 - beta, 2 * g2 + 1 + ct0)
                                if tz >= half_qm1:
                                    continue
                                if _prob_lt_one_sixth_exact(
                                    2 * g1 - 2 * beta - 1, 2 * g1 - 1, l, 2 * (g2 - beta) - 1, 2 * g2, k, n
                                ):
                                    break
                                if _msis_fast_fail_witness(n, k, l + 1, tz, b_req, log2_q):
                                    continue
                                msis_v = est_iso_msis_s2(n, q_cand, k, l + 1, tz)[0]
                                if msis_v < msis_req:
                                    continue
                                h_ch = tau + math.log2(comb(n, tau))
                                p_t_ub = min(
                                    1.0,
                                    math.nextafter(
                                        _pow_ratio_ub(2 * g1 - 2 * beta - 1, 2 * g1 - 1, n * l)
                                        * _pow_ratio_ub(2 * (g2 - beta) - 1, 2 * g2, n * k),
                                        math.inf,
                                    ),
                                )
                                l2_dr_lb = min_rom_loss_crt_lower_bound(
                                    n, q_cand, l, g1, g2, p_t_ub, 64, lam, -rom_thresh
                                )
                                rom_ub = combined_rom_security_1ro(mlwe_cache[mkey], msis_v, h_ch, l2_dr_lb, lam)
                                if round(rom_ub, 2) >= lam:
                                    return False
    return True


def analytic_level_size_lower_bound(q_cand: int, lam: int, n_deg: int, cap_bytes: int = 20000) -> int:
    # Cận dưới giải tích có chặn trần cap_bytes (nhân chéo nguyên, MLWE & làm tròn có hướng) cho |pk| + |sigma| Mục 8.1.
    ckey = (q_cand, lam, n_deg)
    if cap_bytes == 20000 and ckey in _ANALYTIC_LB_CACHE:
        return _ANALYTIC_LB_CACHE[ckey]
    q_bits = math.ceil(math.log2(q_cand))
    half_qm1 = (q_cand - 1) // 2
    log_n = n_deg.bit_length() - 1
    log2_q = math.log2(q_cand)
    l_fl = {128: 5, 192: 7, 256: 5}[lam]
    min_mlwe_fl = 340.000001 if (q_bits == 23 and lam == 256) else {128: 160.0, 192: 220.0, 256: 300.0}[lam]
    rom_req = {128: 131.70, 192: 194.38, 256: 259.31}[lam] - 0.005001
    cons_req = lam - 0.005001
    l2_qh = math.log2((1 << lam) + (1 << 64) + 1)
    msis_req = 2.0 * rom_req + l2_qh
    b_req = next(b for b in range(50, B_MAX + 1) if 0.292 * b >= msis_req)
    tau_m = next((t for t in range(1, (2 * n_deg) // 3 + 1) if (1 << t) * comb(n_deg, t) >= (1 << (2 * lam))), 0)
    ch_min = (1 << tau_m) * comb(n_deg, tau_m)
    cb_m = max(32, (ch_min.bit_length() - 1 + 7) // 8 if (ch_min & (ch_min - 1)) == 0 else (ch_min.bit_length() + 7) // 8)
    qh_tot_f = float(1 << lam) + float(1 << 64) + 1.0
    c_lin_min = math.nextafter(math.log2(2.0 * float(1 << 64) * qh_tot_f), -math.inf)

    g2_divs = [
        g2 for g2 in _all_divisors(half_qm1)
        if 4 * g2 < q_cand and g2 > tau_m and 2 * (2 * g2 + 1 + tau_m) < half_qm1
    ]
    valid_ds = [
        d for d in range(1, q_bits)
        if power2round_q(q_cand - 1, d, q_cand)[0] < (1 << (q_bits - d))
        and any(tau_m * (1 << (d - 1)) < g2 and 2 * (2 * g2 + 1 + tau_m * (1 << (d - 1))) < half_qm1 for g2 in g2_divs)
    ]
    ug1_all = [u for u in range(1, q_bits) if 2 * (1 << u) < q_cand and (1 << u) > tau_m]
    if not g2_divs or not valid_ds or not ug1_all:
        if cap_bytes == 20000:
            _ANALYTIC_LB_CACHE[ckey] = cap_bytes
        return cap_bytes
    d_max_g = max(valid_ds)
    ug1_min_g = ug1_all[0]
    min_hint_g = (8 * log_n + 7) // 8
    mlwe_cache: dict[tuple[int, int, int], float] = {}

    default_cap = {128: 9800, 192: 13800, 256: 17800}[lam] if cap_bytes == 20000 else cap_bytes
    best_lb = default_cap
    min_2z_glb = min(
        2 * (2 * g2 + 1 + tau_m * (1 << (d - 1)))
        for g2 in g2_divs for d in valid_ds if tau_m * (1 << (d - 1)) < g2
    )
    min_z_fl = (n_deg * l_fl * (1 + ug1_min_g)) // 8
    for k in itertools.count(l_fl):
        if 32 + (n_deg * k * (q_bits - d_max_g)) // 8 + min_z_fl + min_hint_g + k + cb_m >= best_lb:
            break
        if _msis_fast_fail_witness(n_deg, k, l_fl + 1, min_2z_glb, b_req, log2_q, k + 1):
            continue
        g2_k = [
            g2 for g2 in g2_divs
            if not _prob_lt_one_sixth_exact(
                1, 1, 0, ((q_cand - 1) // (2 * g2)) * (2 * (g2 - tau_m) - 1), q_cand, k, n_deg
            )
        ]
        if not g2_k:
            break
        min_tz_k = 2 * (2 * g2_k[0] + 1 + tau_m)
        if -n_deg * k * math.log2((2.0 * min_tz_k + 1.0) / q_cand) < msis_req:
            continue
        if _msis_fast_fail_witness(n_deg, k, l_fl + 1, min_tz_k, b_req, log2_q, k + 1):
            continue

        for d in reversed(valid_ds):
            pk_b = 32 + (n_deg * k * (q_bits - d)) // 8
            if pk_b + min_z_fl + min_hint_g + k + cb_m >= best_lb:
                break
            ct0_m = tau_m * (1 << (d - 1))
            g2_kd = [g2 for g2 in g2_k if ct0_m < g2 and 2 * (2 * g2 + 1 + ct0_m) < half_qm1]
            if not g2_kd:
                continue
            g2_min_kd, g2_max_kd = g2_kd[0], g2_kd[-1]
            min_tz_kd = 2 * (2 * g2_min_kd + 1 + ct0_m)
            if -n_deg * k * math.log2((2.0 * min_tz_kd + 1.0) / q_cand) < msis_req:
                continue
            if _msis_fast_fail_witness(n_deg, k, l_fl + 1, min_tz_kd, b_req, log2_q, k + 1):
                continue
            om_kd = 0
            for om_c in range(8, 256, 8):
                mh_lb, lt_lb = _chernoff_tail_lb_log2(n_deg, k, d, g2_max_kd, tau_m, tau_m, om_c)
                if om_c > mh_lb and lt_lb <= -12.5:
                    om_kd = om_c
                    break
            if om_kd == 0:
                continue
            hint_kd = (om_kd * log_n + 7) // 8 + k

            for l in range(l_fl, k + 1):
                if pk_b + (n_deg * l * (1 + ug1_min_g)) // 8 + hint_kd + cb_m >= best_lb:
                    break
                if _msis_fast_fail_witness(n_deg, k, l + 1, min_tz_kd, b_req, log2_q):
                    continue
                l2_pi0 = _log2_pi0_lower(q_cand, l, n_deg)
                c_base_lb = math.nextafter(c_lin_min + l2_pi0, -math.inf)
                u_first = -1
                for u in ug1_all:
                    if pk_b + (n_deg * l * (1 + u)) // 8 + hint_kd + cb_m >= best_lb:
                        break
                    if _prob_lt_one_sixth_exact(2 * (1 << u) - 2 * tau_m - 1, 2 * (1 << u), l, 1, 1, 0, n_deg):
                        continue
                    c_rat_u = _log2_ratio_lb(2 * g2_min_kd + 1, 2 * (1 << u))
                    if math.nextafter(c_base_lb + math.nextafter((n_deg * l) * c_rat_u, -math.inf), -math.inf) <= -rom_req:
                        u_first = u
                        break
                if u_first < 0:
                    continue
                for g2 in g2_kd:
                    m_div = (q_cand - 1) // (2 * g2)
                    for eta_c in (1, 2, 4):
                        min_b = tau_m * eta_c
                        if min_b >= g2:
                            break
                        if _prob_lt_one_sixth_exact(1, 1, 0, m_div * (2 * (g2 - min_b) - 1), q_cand, k, n_deg):
                            continue
                        om_g = 0
                        for om_c in range(om_kd, 256, 8):
                            if pk_b + (n_deg * l * (1 + u_first)) // 8 + (om_c * log_n + 7) // 8 + k + cb_m >= best_lb:
                                break
                            mh_lb, lt_lb = _chernoff_tail_lb_log2(n_deg, k, d, g2, min_b, tau_m, om_c)
                            if om_c > mh_lb and lt_lb <= -12.5:
                                om_g = om_c
                                break
                        if om_g == 0:
                            continue
                        hint_g = (om_g * log_n + 7) // 8 + k
                        max_b = ((2 * n_deg) // 3) * eta_c
                        for u in ug1_all:
                            if u < u_first:
                                continue
                            g1 = 1 << u
                            if min_b >= g1:
                                continue
                            cand_lb = pk_b + (n_deg * l * (1 + u)) // 8 + hint_g + cb_m
                            if cand_lb >= best_lb:
                                break
                            if _prob_lt_one_sixth_exact(
                                2 * g1 - 2 * min_b - 1, 2 * g1, l, m_div * (2 * (g2 - min_b) - 1), q_cand, k, n_deg
                            ):
                                continue
                            min_2z = 2 * max(g1 - max_b, 2 * g2 + 1 + ct0_m)
                            if min_2z >= half_qm1 or _msis_fast_fail_witness(n_deg, k, l + 1, min_2z, b_req, log2_q):
                                continue
                            c_rat_u = _log2_ratio_lb(2 * g2 + 1, 2 * g1)
                            if math.nextafter(c_base_lb + math.nextafter((n_deg * l) * c_rat_u, -math.inf), -math.inf) > -rom_req:
                                continue
                            mk = (k, l, eta_c)
                            if mk not in mlwe_cache:
                                mlwe_cache[mk] = est_mlwe_coresvp(n_deg, q_cand, k, l, eta_c)[2]
                            wm = mlwe_cache[mk]
                            if wm >= min_mlwe_fl and (wm - 3.5) >= cons_req:
                                best_lb = cand_lb
                                break
    if cap_bytes == 20000:
        _ANALYTIC_LB_CACHE[ckey] = best_lb
    return best_lb


def _has_solinas_solution_below(q_cand: int, lam: int, n: int, bound_bytes: int) -> bool:
    # Kiểm tra nhánh-và-cận đúng chiều 100% (nhân chéo nguyên & làm tròn có hướng) xem có tồn tại cấu hình Mục 8.1 đạt |pk| + |sigma| < bound_bytes.
    q_bits = math.ceil(math.log2(q_cand))
    log_n = n.bit_length() - 1
    half_qm1 = (q_cand - 1) // 2
    log2_q = math.log2(q_cand)
    min_rom_floor = {128: 131.70, 192: 194.38, 256: 259.31}[lam]
    min_mlwe_floor = 340.000001 if (q_bits == 23 and lam == 256) else {128: 160.0, 192: 220.0, 256: 300.0}[lam]
    l_floor = {128: 5, 192: 7, 256: 5}[lam]
    rom_thresh, cons_thresh = min_rom_floor - 0.005001, lam - 0.005001
    l2_qh = math.log2((1 << lam) + (1 << 64) + 1)
    msis_req = 2.0 * rom_thresh + l2_qh
    b_req = next(b for b in range(50, B_MAX + 1) if 0.292 * b >= msis_req)
    tau_min = next((t for t in range(1, (2 * n) // 3 + 1) if (1 << t) * comb(n, t) >= (1 << (2 * lam))), 0)
    ch_min = (1 << tau_min) * comb(n, tau_min)
    cb_min = max(32, (ch_min.bit_length() - 1 + 7) // 8 if (ch_min & (ch_min - 1)) == 0 else (ch_min.bit_length() + 7) // 8)
    min_hint_b = (8 * log_n + 7) // 8

    g2_divs = [
        g2 for g2 in _all_divisors(half_qm1)
        if 4 * g2 < q_cand and g2 > tau_min and 2 * (2 * g2 + 1 + tau_min) < half_qm1
    ]
    if not g2_divs:
        return False
    valid_ds = [
        d for d in range(1, q_bits)
        if power2round_q(q_cand - 1, d, q_cand)[0] < (1 << (q_bits - d))
        and any(tau_min * (1 << (d - 1)) < g2 and 2 * (2 * g2 + 1 + tau_min * (1 << (d - 1))) < half_qm1 for g2 in g2_divs)
    ]
    ug1_list = [u for u in range(1, q_bits) if 2 * (1 << u) < q_cand and (1 << u) > tau_min]
    if not valid_ds or not ug1_list:
        return False
    d_max = max(valid_ds)
    ug1_min = ug1_list[0]
    qh_tot_f = float(1 << lam) + float(1 << 64) + 1.0
    c_lin_min = math.nextafter(math.log2(2.0 * float(1 << 64) * qh_tot_f), -math.inf)
    mlwe_cache: dict[tuple[int, int, int], float] = {}
    min_2z_glb = min(
        2 * (2 * g2 + 1 + tau_min * (1 << (d - 1)))
        for g2 in g2_divs for d in valid_ds if tau_min * (1 << (d - 1)) < g2
    )
    min_z_fl = (n * l_floor * (1 + ug1_min)) // 8

    for k in itertools.count(l_floor):
        if 32 + (n * k * (q_bits - d_max)) // 8 + min_z_fl + min_hint_b + k + cb_min >= bound_bytes:
            break
        if _msis_fast_fail_witness(n, k, l_floor + 1, min_2z_glb, b_req, log2_q, k + 1):
            continue
        for d in reversed(valid_ds):
            pk_b = 32 + (n * k * (q_bits - d)) // 8
            if pk_b + min_z_fl + min_hint_b + k + cb_min >= bound_bytes:
                break
            ct0_m = tau_min * (1 << (d - 1))
            g2_d = [
                g2 for g2 in g2_divs
                if ct0_m < g2 and 2 * (2 * g2 + 1 + ct0_m) < half_qm1
                and not _prob_lt_one_sixth_exact(
                    1, 1, 0, ((q_cand - 1) // (2 * g2)) * (2 * (g2 - tau_min) - 1), q_cand, k, n
                )
            ]
            if not g2_d:
                continue
            min_2z_kd = 2 * (2 * g2_d[0] + 1 + ct0_m)
            if -n * k * math.log2((2.0 * min_2z_kd + 1.0) / q_cand) < msis_req:
                continue
            if _msis_fast_fail_witness(n, k, l_floor + 1, min_2z_kd, b_req, log2_q, k + 1):
                continue
            for l in range(l_floor, k + 1):
                if pk_b + (n * l * (1 + ug1_min)) // 8 + min_hint_b + k + cb_min >= bound_bytes:
                    break
                l2_pi0 = _log2_pi0_lower(q_cand, l, n)
                c_base_lb = math.nextafter(c_lin_min + l2_pi0, -math.inf)
                for ug1 in ug1_list:
                    z_b = (n * l * (1 + ug1)) // 8
                    if pk_b + z_b + min_hint_b + k + cb_min >= bound_bytes:
                        break
                    g1 = 1 << ug1
                    for g2 in g2_d:
                        c_rat_g = _log2_ratio_lb(2 * g2 + 1, 2 * g1)
                        if math.nextafter(c_base_lb + math.nextafter((n * l) * c_rat_g, -math.inf), -math.inf) > -rom_thresh:
                            continue
                        m_div = (q_cand - 1) // (2 * g2)
                        for eta in (1, 2, 4):
                            min_b = tau_min * eta
                            if min_b >= g1 or min_b >= g2:
                                continue
                            if _prob_lt_one_sixth_exact(
                                2 * g1 - 2 * min_b - 1, 2 * g1, l, m_div * (2 * (g2 - min_b) - 1), q_cand, k, n
                            ):
                                continue
                            min_2z = 2 * max(g1 - ((2 * n) // 3) * eta, 2 * g2 + 1 + ct0_m)
                            if min_2z >= half_qm1 or _msis_fast_fail_witness(n, k, l + 1, min_2z, b_req, log2_q):
                                continue
                            rz_ub_m = _pow_ratio_ub(2 * g1 - 2 * min_b - 1, 2 * g1, n * l)
                            p0_ub_m = _pow_ratio_ub(m_div * (2 * (g2 - min_b) - 1), q_cand, n * k)
                            rp_ub_m = math.nextafter(rz_ub_m * p0_ub_m, math.inf)
                            om_0 = 0
                            for om_c in range(8, 256, 8):
                                if pk_b + z_b + (om_c * log_n + 7) // 8 + k + cb_min >= bound_bytes:
                                    break
                                mh_lb, lt_lb = _chernoff_tail_lb_log2(n, k, d, g2, min_b, tau_min, om_c)
                                if om_c > mh_lb and lt_lb <= -12.5:
                                    one_m_tail_ub = math.nextafter(1.0 - (2.0 ** lt_lb), math.inf)
                                    if math.nextafter(6.0 * math.nextafter(rp_ub_m * one_m_tail_ub, math.inf), math.inf) >= 1.0:
                                        om_0 = om_c
                                        break
                            if om_0 == 0:
                                continue
                            mkey = (k, l, eta)
                            if mkey not in mlwe_cache:
                                mlwe_cache[mkey] = est_mlwe_coresvp(n, q_cand, k, l, eta)[2]
                            wmlwe = mlwe_cache[mkey]
                            if wmlwe < min_mlwe_floor or (wmlwe - 3.5) < cons_thresh:
                                continue
                            for tau in range(tau_min, (2 * n) // 3 + 1):
                                beta, ct0 = tau * eta, tau * (1 << (d - 1))
                                if beta >= g1 or beta >= g2 or ct0 >= g2:
                                    break
                                tz = 2 * max(g1 - beta, 2 * g2 + 1 + ct0)
                                if tz >= half_qm1:
                                    continue
                                h_ch = tau + math.log2(comb(n, tau))
                                cb = max(32, math.ceil(h_ch / 8))
                                if pk_b + z_b + (om_0 * log_n + 7) // 8 + k + cb >= bound_bytes:
                                    break
                                if _prob_lt_one_sixth_exact(
                                    2 * g1 - 2 * beta - 1, 2 * g1, l, m_div * (2 * (g2 - beta) - 1), q_cand, k, n
                                ):
                                    continue
                                if _msis_fast_fail_witness(n, k, l + 1, tz, b_req, log2_q):
                                    continue
                                rz_f = ((2 * g1 - 2 * beta - 1) / (2.0 * g1)) ** (n * l)
                                p0_z = ((m_div * (2 * (g2 - beta) - 1)) / float(q_cand)) ** (n * k)
                                om_f, n_zq_f = 0, 0.0
                                for om in range(om_0, 256, 8):
                                    if pk_b + z_b + (om * log_n + 7) // 8 + k + cb >= bound_bytes:
                                        break
                                    mh, lt = chernoff_ternary_tail_log2(n, k, d, g2, beta, tau, om)
                                    if om > mh and lt <= -12.5:
                                        nz = 1.0 / (rz_f * p0_z * (1.0 - 2.0 ** lt))
                                        if nz <= 6.0:
                                            om_f, n_zq_f = om, nz
                                            break
                                if om_f == 0:
                                    continue
                                wiso = est_iso_msis_s2(n, q_cand, k, l + 1, tz)[0]
                                if wiso < msis_req:
                                    continue
                                if round(combined_rom_security_1ro(wmlwe, wiso, h_ch, -1e9, lam), 2) < min_rom_floor:
                                    continue
                                if round(combined_rom_security_1ro(wmlwe - 3.5, wiso, h_ch, -1e9, lam), 2) < lam:
                                    continue
                                p_sym_ub = min(
                                    1.0,
                                    math.nextafter(
                                        _pow_ratio_ub(2 * g1 - 2 * beta - 1, 2 * g1 - 1, n * l)
                                        * _pow_ratio_ub(2 * (g2 - beta) - 1, 2 * g2, n * k),
                                        math.inf,
                                    ),
                                )
                                l2_lb = min_rom_loss_crt_lower_bound(
                                    n, q_cand, l, g1, g2, p_sym_ub, 64, lam, -rom_thresh
                                )
                                if l2_lb > -rom_thresh:
                                    continue
                                _, wl2_dr = min_rom_loss_crt(n, q_cand, l, g1, g2, n_zq_f, 64, lam)
                                wrom = combined_rom_security_1ro(wmlwe, wiso, h_ch, wl2_dr, lam)
                                wrom_c = combined_rom_security_1ro(wmlwe - 3.5, wiso, h_ch, wl2_dr, lam)
                                if round(wrom, 2) >= min_rom_floor and round(wrom_c, 2) >= lam:
                                    return True
    return False


def _tighten_level_lb(qc_v: int, lam_v: int, n_v: int, cur_lb: int, cap_v: int) -> int:
    # Nâng cận dưới từ cur_lb lên tối đa cap_v bằng tìm kiếm nhị phân có chặn chặt qua _has_solinas_solution_below.
    if cap_v <= cur_lb:
        return cur_lb
    if not _has_solinas_solution_below(qc_v, lam_v, n_v, cap_v):
        return cap_v
    lo_b, hi_b = cur_lb, cap_v - 1
    while lo_b < hi_b:
        mid_b = (lo_b + hi_b + 1) // 2
        if not _has_solinas_solution_below(qc_v, lam_v, n_v, mid_b):
            lo_b = mid_b
        else:
            hi_b = mid_b - 1
    return lo_b


def prove_solinas_global_minimum_32759(
    all_512: set[int],
    all_1024: set[int],
    already_proved_infeas: set[int],
    all_witness_groups: list[tuple],
) -> None:
    # Chứng minh bằng máy tính cực tiểu toàn cục cho toàn bộ 45 chứng nhân và chuỗi cực tiểu dải 23..30 bit.
    proved_exact: dict[tuple[int, int], int] = {}
    achieved_band_min: dict[int, int] = {}

    # 1. Chứng minh cực tiểu toàn cục chặt cho toàn bộ 45 chứng nhân (Bảng 11 + toàn bộ 23-bit + các chứng nhân đạt cực tiểu dải 25/29/30 bit)
    for _, qw, wits in all_witness_groups:
        for lam_w, n_w, exp_tot_w, *_ in wits:
            if qw == 8380417:
                assert analytic_level_size_lower_bound(qw, lam_w, n_w, exp_tot_w + 1) <= exp_tot_w
            assert not _has_solinas_solution_below(qw, lam_w, n_w, exp_tot_w)
            proved_exact[(qw, lam_w)] = exp_tot_w
        if len(wits) == 3 and qw in all_1024:
            bl_w = (qw - 1).bit_length()
            tot_3 = sum(w[2] for w in wits)
            if bl_w not in achieved_band_min or tot_3 < achieved_band_min[bl_w]:
                achieved_band_min[bl_w] = tot_3

    assert _has_solinas_solution_below(8380417, 128, 256, 7214)
    assert _has_solinas_solution_below(8380417, 192, 256, 10867)
    assert _has_solinas_solution_below(8380417, 256, 512, 14681)

    # 2. Toàn bộ 13 mô-đun <= 5,767,169 của P_Sol đều vô nghiệm ở cả Mức 3 lẫn Mức 5 (không có bộ ba mức đầy đủ)
    small_13 = sorted(q for q in all_512 if q <= 5767169)
    assert len(small_13) == 13 and already_proved_infeas <= set(small_13)
    for q_small in small_13:
        assert prove_ternary_level_infeasible(q_small, 256, 256)
        if q_small not in already_proved_infeas:
            assert prove_ternary_level_infeasible(q_small, 192, 256)
            assert prove_ternary_level_infeasible(q_small, 256, 512)

    # 3. Chứng minh chuỗi cực tiểu đơn điệu ngặt theo từng dải độ dài bit 23..30 bit trên toàn bộ P_Sol^(1024)
    exp_band_seq = [32759, 33234, 34279, 35255, 36003, 37467, 38268, 38798]
    assert [achieved_band_min[bl] for bl in range(23, 31)] == exp_band_seq
    assert all(exp_band_seq[i] < exp_band_seq[i + 1] for i in range(len(exp_band_seq) - 1))

    for bl_idx, bl in enumerate(range(23, 31)):
        b_target = exp_band_seq[bl_idx]
        primes_1024_b = sorted(q for q in all_1024 if (q - 1).bit_length() == bl and q > 5767169)
        assert len(primes_1024_b) >= 1
        for qc in primes_1024_b:
            lb2 = proved_exact[(qc, 128)] if (qc, 128) in proved_exact else analytic_level_size_lower_bound(qc, 128, 256, 9400)
            lb3 = proved_exact[(qc, 192)] if (qc, 192) in proved_exact else analytic_level_size_lower_bound(qc, 192, 256, 13400)
            cap5 = max(1, b_target - lb2 - lb3) if qc != 8380417 else b_target - lb2 - lb3
            if qc != 8380417:
                cap5 = max(cap5, 32760 - lb2 - lb3)
            lb5 = proved_exact[(qc, 256)] if (qc, 256) in proved_exact else analytic_level_size_lower_bound(qc, 256, 512, cap5)
            if lb2 + lb3 + lb5 < b_target:
                lb2 = _tighten_level_lb(qc, 128, 256, lb2, b_target - lb3 - lb5)
            if lb2 + lb3 + lb5 < b_target:
                lb3 = _tighten_level_lb(qc, 192, 256, lb3, b_target - lb2 - lb5)
            if lb2 + lb3 + lb5 < b_target:
                lb5 = _tighten_level_lb(qc, 256, 512, lb5, b_target - lb2 - lb3)
            assert lb2 + lb3 + lb5 >= b_target
            if qc != 8380417:
                assert lb2 + lb3 + lb5 > 32759

    # 4. Đối chứng thêm 5 mô-đun thuộc P_Sol \ P_Sol^(1024) (b = 9) ở dải >= 24-bit đều có tổng ba mức > 32,759 B
    for q_b9 in sorted(q for q in (all_512 - all_1024) if (q - 1).bit_length() >= 24):
        lb2 = analytic_level_size_lower_bound(q_b9, 128, 256, 9400)
        lb3 = analytic_level_size_lower_bound(q_b9, 192, 256, 13400)
        lb5 = analytic_level_size_lower_bound(q_b9, 256, 512, max(1, 32760 - lb2 - lb3))
        if lb2 + lb3 + lb5 <= 32759:
            assert not _has_solinas_solution_below(q_b9, 128, 256, 32760 - lb3 - lb5)
        else:
            assert lb2 + lb3 + lb5 > 32759


def main() -> None:
    t_start = time.perf_counter()

    print("=== [1/4] KIEM TRA R_{q,256} & R_{q,512}, CAU NOI 2xNTT_256/BASEMUL, BARRETT 32-BIT & VONG KY ROM-M* ===")
    assert pow(ZETA_1024_STD, 2, Q_STD) == ZETA_512_STD and pow(ZETA_1024_STD, 512, Q_STD) == Q_STD - 1
    assert (_INV_256 * (1 << 64)) % Q_STD == 41978 and (_INV_512 * (1 << 64)) % Q_STD == 20989
    exp_draws_m5 = sum(512.0 / (i + 1) for i in range(392, 512))
    assert round(393.0 / 512.0, 3) == 0.768 and round(exp_draws_m5, 2) == 136.58 and round(120.0 / exp_draws_m5, 3) == 0.879

    # Kiểm chứng vét cạn 766/766 đẳng thức đảo bit INTT_n và 128/128 hằng số quay nửa trên _ZETAS_256[128..255]
    brv_cnt = 0
    for nu_b, z_arr in ((8, _ZETAS_256), (9, _ZETAS_512)):
        for s_lvl in range(nu_b):
            for k_idx in range(1 << s_lvl):
                assert _bitrev((1 << (s_lvl + 1)) - 1 - k_idx, nu_b) == (1 << nu_b) - _bitrev((1 << s_lvl) + k_idx, nu_b)
                assert ((-z_arr[(1 << (s_lvl + 1)) - 1 - k_idx]) * z_arr[(1 << s_lvl) + k_idx]) % Q_STD == 1
                brv_cnt += 1
    assert brv_cnt == 766
    for m_idx in range(128):
        assert pow(ZETA_512_STD, 2 * _bitrev(2 * m_idx, 8) + 1, Q_STD) == _ZETAS_256[128 + m_idx]
        assert pow(ZETA_512_STD, 2 * _bitrev(2 * m_idx + 1, 8) + 1, Q_STD) == (Q_STD - _ZETAS_256[128 + m_idx]) % Q_STD

    verify_barrett_decompose_32bit()
    verify_core_manuscript_examples()

    rng = random.Random(20261208)
    for n_deg in (256, 512):
        f = [rng.randrange(Q_STD) for _ in range(n_deg)]
        g = [rng.randrange(Q_STD) for _ in range(n_deg)]
        prod_ntt = poly_mul_ntt(f, g, n_deg)
        prod_ref = [0] * n_deg
        for i, fi in enumerate(f):
            for j, gj in enumerate(g):
                if i + j < n_deg:
                    prod_ref[i + j] = (prod_ref[i + j] + fi * gj) % Q_STD
                else:
                    prod_ref[i + j - n_deg] = (prod_ref[i + j - n_deg] - fi * gj) % Q_STD
        assert prod_ntt == prod_ref and intt_radix2(ntt_radix2(f, n_deg), n_deg) == f
        if n_deg == 512:
            hat_9layer = ntt_radix2(f, 512)
            hat_dual256 = ntt_512_via_dual_256(f)
            assert hat_9layer == hat_dual256 and intt_512_via_dual_256(hat_dual256) == f
            prod_c_std, muls_std = poly_mul_512_basemul_256(f, g, False)
            prod_c_kar, muls_kar = poly_mul_512_basemul_256(f, g, True)
            assert prod_c_std == prod_ref == prod_c_kar and (muls_std, muls_kar) == (1280, 1024)

    # Kiểm tra SampleInBall_{n,tau} tổng quát và HintBitPack/HintBitUnpack 8-bit & 9-bit
    c_m3 = sample_in_ball_gen(b"seed-rom-m3-tau136", 256, 136)
    c_m5 = sample_in_ball_gen(b"seed-rom-m5-n512-tau120", 512, 120)
    assert sum(abs(x) for x in c_m3) == 136 and all(x in (-1, 0, 1) for x in c_m3)
    assert sum(abs(x) for x in c_m5) == 120 and all(x in (-1, 0, 1) for x in c_m5)

    # Kiểm tra Ví dụ đóng gói gợi ý 9-bit (n=512, k=3, omega=4 -> ceil(36/8)+3 = 8 byte, 4 bit đệm = 0)
    h_ex = [[0] * 512 for _ in range(3)]
    h_ex[0][5], h_ex[0][300], h_ex[2][511] = 1, 1, 1
    packed_ex = hint_bit_pack_gen(h_ex, 512, 4)
    assert len(packed_ex) == 8 and hint_bit_unpack_gen(packed_ex, 512, 3, 4) == h_ex
    tampered_pad = bytearray(packed_ex)
    tampered_pad[4] |= 0x80
    assert hint_bit_unpack_gen(bytes(tampered_pad), 512, 3, 4) is None
    tampered_slot = bitpack_unsigned([5, 300, 511, 7], 9) + bytes([2, 2, 3])
    assert hint_bit_unpack_gen(tampered_slot, 512, 3, 4) is None

    pk_44, sig_44, att_44 = run_packed_dilithium_roundtrip(b"ML-DSA-44", 256, 4, 4, 2, 39, 17, 95232, 13, 80, 32, 64)
    pk_m2, sig_m2, att_m2 = run_packed_dilithium_roundtrip(
        b"ROM-M2", 256, 12, 5, 2, 61, 19, 261888, 13, 128, 33, 64, (2 * 128 + 8) // 8, (2 * 128 + 72) // 8
    )
    pk_m3, sig_m3, att_m3 = run_packed_dilithium_roundtrip(
        b"ROM-M3", 256, 17, 7, 1, 136, 20, 523776, 12, 96, 49, 96, (2 * 192 + 8) // 8, (2 * 192 + 72) // 8
    )
    pk_m5, sig_m5, att_m5 = run_packed_dilithium_roundtrip(
        b"ROM-M5", 512, 11, 5, 1, 120, 20, 523776, 12, 96, 65, 128, (2 * 256 + 8) // 8, (2 * 256 + 72) // 8
    )
    _, sig_m2_2ro, _ = run_packed_dilithium_roundtrip(
        b"ROM-M2", 256, 12, 5, 2, 61, 19, 261888, 13, 128, 52, 64, (2 * 128 + 8) // 8, (2 * 128 + 72) // 8
    )
    _, sig_m3_2ro, _ = run_packed_dilithium_roundtrip(
        b"ROM-M3", 256, 17, 7, 1, 136, 20, 523776, 12, 96, 76, 96, (2 * 192 + 8) // 8, (2 * 192 + 72) // 8
    )
    _, sig_m5_2ro, _ = run_packed_dilithium_roundtrip(
        b"ROM-M5", 512, 11, 5, 1, 120, 20, 523776, 12, 96, 100, 128, (2 * 256 + 8) // 8, (2 * 256 + 72) // 8
    )
    assert (len(pk_44), len(sig_44)) == (1312, 2420)
    assert (len(pk_m2), len(sig_m2), len(sig_m2_2ro)) == (3872, 3373, 3392)
    assert (len(pk_m3), len(sig_m3), len(sig_m3_2ro)) == (6016, 4866, 4893)
    assert (len(pk_m5), len(sig_m5), len(sig_m5_2ro)) == (7776, 6904, 6939)
    verify_sefcma_signature_nonmalleability([
        (pk_44, sig_44, 256, 4, 4, 2, 39, 17, 95232, 13, 80, 32, 64),
        (pk_m2, sig_m2, 256, 12, 5, 2, 61, 19, 261888, 13, 128, 33, 64),
        (pk_m3, sig_m3, 256, 17, 7, 1, 136, 20, 523776, 12, 96, 49, 96),
        (pk_m5, sig_m5, 512, 11, 5, 1, 120, 20, 523776, 12, 96, 65, 128),
        (pk_m5, sig_m5_2ro, 512, 11, 5, 1, 120, 20, 523776, 12, 96, 100, 128),
    ])
    print(
        f"  [OK] NTT_512 == 2xNTT_256 == BaseMul_256 (0B ROM); Barrett 5x int32_t; "
        f"ExpandS/ExpandMask(g1-u) Sign->Verify ROM-M2/M3/M5 sau ({att_m2}, {att_m3}, {att_m5}) lan thu."
    )

    print("\n=== [2/4] KIEM CHUAN 21/21 THUC THE MSIS (EST_S2), CRT HAU TO 670 CHU SO & CAN ROM 1-RO / 2-RO ===")
    assert chernoff_ternary_tail_log2(256, 12, 13, 261888, 122, 61, 86)[1] == 0.0
    table10_suites = [
        (
            "Ref-M2", 128, 256, 4, 4, 2, 39, 17, 95232, 13, 80,
            1312, 2420, (4.28, 4.34), 122.64, 123.52, 121.76, 109.79, 12, -209, 0.00,
        ),
        (
            "ROM-M2", 128, 256, 12, 5, 2, 61, 19, 261888, 13, 128,
            3872, 3373, (5.67, 5.67), 162.06, 474.21, 472.16, 418.14, 47, -913, 131.70,
        ),
        (
            "Ref-M3", 192, 256, 6, 5, 4, 49, 19, 261888, 13, 55,
            1952, 3293, (5.11, 5.13), 182.21, 186.30, 176.08, 167.32, 44, -856, 0.00,
        ),
        (
            "ROM-M3", 192, 256, 17, 7, 1, 136, 20, 523776, 12, 96,
            6016, 4866, (3.92, 3.92), 222.50, 655.54, 624.59, 584.00, 66, -1328, 194.38,
        ),
        (
            "Ref-M5", 256, 256, 8, 7, 2, 60, 19, 261888, 13, 75,
            2592, 4595, (3.87, 3.90), 244.99, 265.43, 253.46, 239.44, 63, -1267, 0.00,
        ),
        (
            "Ref-5+", 256, 256, 9, 8, 2, 60, 19, 261888, 13, 85,
            2912, 5246, (4.61, 4.64), 287.91, 306.89, 293.46, 277.69, 75, -1507, 1.01,
        ),
        (
            "ROM-M5", 256, 512, 11, 5, 1, 120, 20, 523776, 12, 96,
            7776, 6904, (4.90, 4.90), 342.81, 861.11, 824.02, 775.26, 97, -1885, 259.31,
        ),
    ]
    def assert_select_params_constraints(
        lam_c: int, q_h_log_c: int, lam_ch_c: int, n_c: int, k_c: int, l_c: int, eta_c: int,
        tau_c: int, ug1_c: int, g2_c: int, d_c: int, om_c: int,
        mlwe_c: float, msis_sefcma_c: float, msis_fork_c: float,
        a_c: int, l2_drom_c: float, l2_tail_c: float, n_sym_c: float, n_zq_c: float, rom_c: float,
    ) -> None:
        g1_c, beta_c = 1 << ug1_c, tau_c * eta_c
        h_ch_c = tau_c + math.log2(comb(n_c, tau_c))
        l2_qh_c = math.log2((1 << q_h_log_c) + (1 << 64) + 1)
        two_z0_c = 2 * max(g1_c - beta_c, 2 * g2_c + 1)
        two_z_c = 2 * max(g1_c - beta_c, 2 * g2_c + 1 + tau_c * (1 << (d_c - 1)))
        # Kiểm chứng các ràng buộc đúng đắn (C1)--(C9): vành NTT, phân rã làm tròn, miền mặt nạ, nén khóa t1 và N_rep <= 6.0
        assert n_c in (256, 512) and (Q_STD - 1) % (2 * n_c) == 0
        assert (Q_STD - 1) % (2 * g2_c) == 0 and Q_STD > 4 * g2_c
        assert eta_c in (1, 2, 4) and 2 * g1_c < Q_STD and beta_c < g1_c and beta_c < g2_c
        assert 1 <= tau_c <= (2 * n_c) // 3 and 1 <= d_c < 23 and tau_c * (1 << (d_c - 1)) < g2_c
        assert Q_STD - 1 + (1 << (d_c - 1)) <= (1 << 23) and power2round_q(Q_STD - 1, d_c, Q_STD)[0] < (1 << (23 - d_c))
        assert 8 <= om_c <= 255 and om_c % 8 == 0 and l2_tail_c <= -12.5
        assert 1.0 < n_sym_c <= 6.0 and 1.0 < n_zq_c <= 6.0 and k_c >= l_c and 0 <= a_c < n_c * l_c
        # Kiểm chứng các ràng buộc an toàn (A1)--(A7) và CheckROM: MLWE, Delta_ROM, h_ch, sEF-CMA (zeta') và MSIS (2*zeta_0, 2*zeta)
        assert mlwe_c >= lam_c and l2_drom_c <= -lam_c and h_ch_c >= lam_ch_c and (l2_qh_c - h_ch_c) <= -lam_c
        assert msis_sefcma_c >= lam_c and two_z0_c <= two_z_c < (Q_STD - 1) // 2
        assert est_iso_msis_s2(n_c, Q_STD, k_c, l_c + 1, two_z0_c)[0] > 2 * lam_c + l2_qh_c
        assert msis_fork_c > 2 * lam_c + l2_qh_c and 0.5 * (l2_qh_c - msis_fork_c) <= -lam_c and rom_c >= lam_c

    rom_2ro_summary = []
    for (
        sname, lam, n, k, l, eta, tau, ug1, g2, d, om,
        epk, esig, (enrep_2g, enrep_4g), emlwe_ref, eweak, estrong, efork, ea, edrom, erom
    ) in table10_suites:
        g1 = 1 << ug1
        beta = tau * eta
        log_n = n.bit_length() - 1
        h_ch = tau + math.log2(comb(n, tau))
        cb1 = 32 if sname.startswith("Ref") else max(32, math.ceil(h_ch / 8))
        pk_b = 32 + (n * k * (23 - d)) // 8
        hint_b = (om * log_n + 7) // 8 + k
        sig_b = (n * l * (1 + ug1)) // 8 + hint_b + cb1
        assert pk_b == epk and sig_b == esig

        zeta = max(g1 - beta, 2 * g2 + 1 + tau * (1 << (d - 1)))
        zeta_p = max(2 * (g1 - beta), 4 * g2 + 2)
        c_weak, _, _, _ = est_iso_msis_s2(n, Q_STD, k, l + 1, zeta)
        c_strong, _, _, _ = est_iso_msis_s2(n, Q_STD, k, l, zeta_p)
        c_fork, _, c_qb, _ = est_iso_msis_s2(n, Q_STD, k, l + 1, 2 * zeta)
        assert round(c_weak, 2) == eweak and round(c_strong, 2) == estrong and round(c_fork, 2) == efork

        n_sym_2gate, _ = nrep_metrics_ternary(n, Q_STD, k, l, g1, g2, beta, -100.0)
        assert round(n_sym_2gate, 2) == enrep_2g
        _, _, mlwe_self = est_mlwe_coresvp(n, Q_STD, k, l, eta)
        assert -3.25 <= mlwe_self - emlwe_ref <= 4.70
        for nr_chk in (enrep_2g,) if enrep_2g == enrep_4g else (enrep_2g, enrep_4g):
            a_opt, l2_drom = min_rom_loss_crt(n, Q_STD, l, g1, g2, nr_chk, 64, lam)
            rom_1 = combined_rom_security_1ro(emlwe_ref, c_fork, h_ch, l2_drom, lam)
            assert a_opt == ea and int(math.ceil(l2_drom)) == edrom and round(rom_1, 2) == erom
        rom_1_self = combined_rom_security_1ro(mlwe_self, c_fork, h_ch, l2_drom, lam)

        if sname.startswith("ROM-"):
            mu_h, l2_tail = chernoff_ternary_tail_log2(n, k, d, g2, beta, tau, om)
            exp_mu_tail = {"ROM-M2": (86.47, -12.51), "ROM-M3": (45.72, -30.20), "ROM-M5": (55.58, -17.38)}[sname]
            assert (round(mu_h, 2), round(l2_tail, 2)) == exp_mu_tail
            q_msis = (0.265 / 0.292) * c_fork
            q_rom = combined_rom_security_1ro((0.265 / 0.292) * emlwe_ref, q_msis, h_ch, l2_drom, lam)
            exp_q = {"ROM-M2": (379.48, 125.72), "ROM-M3": (530.00, 169.00), "ROM-M5": (703.58, 223.79)}[sname]
            assert (round(q_msis, 2), round(q_rom, 2)) == exp_q
            n_sym, n_zq = nrep_metrics_ternary(n, Q_STD, k, l, g1, g2, beta, l2_tail)
            n_sym_chernoff = n_sym / (1.0 - 2.0 ** l2_tail)
            assert l2_tail <= -12.5 and round(n_sym_chernoff, 2) == enrep_4g and n_zq <= 6.0
            cb2 = max((3 * lam) // 8 + 4, math.ceil(h_ch / 8))
            mub2 = lam // 2
            sig2 = sig_b - cb1 + cb2
            rom_2_ref = combined_rom_security_2ro(emlwe_ref, c_fork, h_ch, l2_drom, lam, cb2, mub2, n_zq)
            rom_2 = combined_rom_security_2ro(mlwe_self, c_fork, h_ch, l2_drom, lam, cb2, mub2, n_zq)
            assert round(rom_1, 2) == round(rom_1_self, 2) == round(rom_2_ref, 2) == round(rom_2, 2) == erom
            assert c_qb > c_fork
            assert_select_params_constraints(
                lam, lam, 2 * lam, n, k, l, eta, tau, ug1, g2, d, om,
                min(emlwe_ref, mlwe_self), c_strong, c_fork, a_opt, l2_drom, l2_tail, n_sym, n_zq,
                min(rom_1, rom_1_self, rom_2_ref, rom_2),
            )
            rom_2ro_summary.append(f"{sname}: 1RO={pk_b+sig_b}B/2RO={pk_b+sig2}B({rom_2:.2f}b, qb={c_qb:.2f}b, Ch=2^{l2_tail:.1f})")

    # Kiểm chứng 3 cấu hình thu gọn dưới ngân sách truy vấn băm thực tế q_H = 2^64 (Nhận xét Mục 7.6)
    qh64_suites = [
        (128, 256, 10, 5, 2, 41, 19, 261888, 13, 104, 6578, 360.91, 330.54, 132.41),
        (192, 256, 14, 7, 1, 62, 19, 261888, 12, 88, 9575, 537.28, 503.70, 197.35),
        (256, 256, 18, 9, 1, 90, 20, 523776, 12, 80, 12555, 641.52, 616.12, 260.22),
    ]
    for lam, n, k, l, eta, tau, ug1, g2, d, om, etot, esefcma, emsis, erom64 in qh64_suites:
        g1, beta = 1 << ug1, tau * eta
        log_n = n.bit_length() - 1
        h_ch = tau + math.log2(comb(n, tau))
        cb = max(32, math.ceil(h_ch / 8))
        tot = (32 + (n * k * (23 - d)) // 8) + ((n * l * (1 + ug1)) // 8 + (om * log_n + 7) // 8 + k + cb)
        _, _, mc = est_mlwe_coresvp(n, Q_STD, k, l, eta)
        zeta_p = max(2 * (g1 - beta), 4 * g2 + 2)
        msis_sefcma, _, _, _ = est_iso_msis_s2(n, Q_STD, k, l, zeta_p)
        two_z = 2 * max(g1 - beta, 2 * g2 + 1 + tau * (1 << (d - 1)))
        msis_c, _, _, _ = est_iso_msis_s2(n, Q_STD, k, l + 1, two_z)
        _, l2_t = chernoff_ternary_tail_log2(n, k, d, g2, beta, tau, om)
        n_sym, n_zq = nrep_metrics_ternary(n, Q_STD, k, l, g1, g2, beta, l2_t)
        a64, l2_dr = min_rom_loss_crt(n, Q_STD, l, g1, g2, n_zq, 64, 64)
        rom64 = combined_rom_security_1ro(mc, msis_c, h_ch, l2_dr, 64)
        assert_select_params_constraints(
            lam, 64, lam + 65, n, k, l, eta, tau, ug1, g2, d, om,
            mc, msis_sefcma, msis_c, a64, l2_dr, l2_t, n_sym, n_zq, rom64,
        )
        assert tot == etot and round(msis_sefcma, 2) == esefcma and round(msis_c, 2) == emsis and round(rom64, 2) == erom64
    verify_deterministic_hint_mc_rom_suites(8)
    print(
        "  [OK] Khop 21/21 MSIS (Est_S2), mlwe_self~emlwe_ref ([-3.21,+4.67]b), MC wt(h) & 3 cau hinh q_H=2^64; "
        + "; ".join(rom_2ro_summary)
    )

    print("\n=== [3/4] KIEM CHUNG HO 58 SO NGUYEN TO SOLINAS/CRANDALL (6/6 SO 23-BIT) & 29 CHUNG NHAN TAM PHAN ===")
    pure_512, all_512, pure_1024, all_1024 = set(), set(), set(), set()
    for a in range(18, 31):
        for b in range(9, a):
            for c_coef in (1, 3, 5):
                qc = (1 << a) - c_coef * (1 << b) + 1
                if qc <= (1 << 18) or (qc - 1) % 512 != 0:
                    continue
                ok, _, _, qinv = verify_solinas_ntt_prime(qc, 512)
                if ok:
                    if (qc - 1) % (1 << 16) == 0:
                        assert qinv == 2 - qc
                    all_512.add(qc)
                    if c_coef == 1:
                        pure_512.add(qc)
                    if (qc - 1) % 1024 == 0:
                        all_1024.add(qc)
                        if c_coef == 1:
                            pure_1024.add(qc)
    assert (len(pure_512), len(all_512) - len(pure_512), len(all_512)) == (21, 37, 58)
    assert (len(pure_1024), len(all_1024) - len(pure_1024), len(all_1024)) == (19, 34, 53)
    bit_dist_512 = tuple(sum(1 for q in all_512 if (q - 1).bit_length() == bl) for bl in range(19, 31))
    assert bit_dist_512 == (3, 4, 2, 3, 6, 8, 8, 3, 4, 7, 6, 4)

    # Đối chứng tường minh toàn bộ thặng dư trung gian của Ví dụ 36 (ex:lucas-solinas-verify) trên q_23 và q_26
    q23_ex, q26_ex = 8380417, 67043329
    assert factorize_int(q23_ex - 1) == [2, 3, 11, 31] and q23_ex - 1 == (1 << 13) * 3 * 11 * 31
    assert pow(10, q23_ex - 1, q23_ex) == 1
    assert [pow(10, (q23_ex - 1) // p, q23_ex) for p in (2, 3, 11, 31)] == [8380416, 949247, 2805264, 3615446]
    z0_23 = pow(10, (q23_ex - 1) // 512, q23_ex)
    assert z0_23 == 1921994 and min((pow(z0_23, 2 * u + 1, q23_ex), 2 * u + 1) for u in range(256)) == (1753, 181)
    assert pow(10, ((q23_ex - 1) // 1024) * 181, q23_ex) == 2217225 and q23_ex - 2217225 == 6163192
    assert pow(2217225, 2, q23_ex) == 1753 and pow(6163192, 2, q23_ex) == 1753
    assert factorize_int(q26_ex - 1) == [2, 3, 11, 31] and q26_ex - 1 == (1 << 16) * 3 * 11 * 31
    assert pow(7, q26_ex - 1, q26_ex) == 1
    assert [pow(7, (q26_ex - 1) // p, q26_ex) for p in (2, 3, 11, 31)] == [67043328, 7268817, 27778272, 39923828]
    z0_26 = pow(7, (q26_ex - 1) // 512, q26_ex)
    assert z0_26 == 274619 and min((pow(z0_26, 2 * u + 1, q26_ex), 2 * u + 1) for u in range(256)) == (274619, 1)
    assert 2 - q26_ex == -67043327 and q26_ex * (-67043327) == -1046529 * (1 << 32) + 1
    p23_512 = sorted(q for q in all_512 if math.ceil(math.log2(q)) == 23)
    p23_1024 = sorted(q for q in all_1024 if math.ceil(math.log2(q)) == 23)
    assert p23_512 == p23_1024 == [5767169, 7340033, 8257537, 8378369, 8380417, 8383489]
    assert (round(132 + math.log2(comb(256, 132)), 2), round(133 + math.log2(comb(256, 133)), 2)) == (383.49, 384.39)
    assert (round(117 + math.log2(comb(512, 117)), 2), round(118 + math.log2(comb(512, 118)), 2)) == (509.44, 512.18)
    assert 12 * 133 * 1024 + 13 == 1634317 and 12 * 118 * 2048 + 13 == 2899981
    assert round(math.exp(256 * 133 * (7.0 / (1 << 20) + 17.0 / 418816)), 2) == 5.00
    assert 2 * (2 * 418816 + 1 + 133 * 2048) == 2220034 > (4188161 - 1) // 2

    # Chứng minh bằng máy tính vô nghiệm không điều kiện ở Mức 3 & Mức 5 trên {1769473, 4188161, 5767169}
    for q_infeas in (1769473, 4188161, 5767169):
        assert prove_ternary_level_infeasible(q_infeas, 192, 256)
        assert prove_ternary_level_infeasible(q_infeas, 256, 512)

    solinas_ternary_witnesses = [
        ("2^21 - 5*2^16 + 1", 1769473, [
            (128, 256, 7029, 12, 5, 1, 62, 18, 147456, 11, 72, 393.62, 132.38),
        ]),
        ("2^22 - 3*2^11 + 1", 4188161, [
            (128, 256, 7197, 12, 5, 2, 62, 19, 261760, 12, 80, 398.00, 133.64),
        ]),
        ("2^23 - 2^13 + 1", 8380417, [
            (128, 256, 7213, 12, 5, 2, 62, 19, 380928, 13, 96, 399.16, 133.84),
            (192, 256, 10866, 17, 7, 1, 141, 20, 523776, 12, 80, 583.42, 195.55),
            (256, 512, 14680, 11, 5, 1, 120, 20, 523776, 12, 96, 775.26, 259.31),
        ]),
        ("2^23 - 2^17 + 1", 8257537, [
            (128, 256, 7221, 12, 5, 2, 62, 19, 344064, 13, 104, 403.54, 134.22),
            (192, 256, 10866, 17, 7, 1, 142, 20, 516096, 12, 80, 583.42, 195.61),
            (256, 512, 14680, 11, 5, 1, 120, 20, 516096, 12, 96, 775.55, 259.42),
        ]),
        ("2^23 - 5*2^10 + 1", 8383489, [
            (128, 256, 7221, 12, 5, 2, 62, 19, 349312, 13, 104, 403.54, 134.22),
            (192, 256, 10866, 17, 7, 1, 141, 20, 523968, 12, 80, 583.42, 195.55),
            (256, 512, 14680, 11, 5, 1, 120, 20, 523968, 12, 96, 775.26, 259.31),
        ]),
        ("2^24 - 2^14 + 1", 16760833, [
            (128, 256, 7413, 12, 5, 4, 62, 20, 523776, 14, 136, 401.79, 134.12),
            (192, 256, 11114, 17, 7, 2, 136, 21, 761856, 13, 104, 585.17, 194.55),
            (256, 512, 14707, 11, 5, 1, 120, 20, 761856, 13, 120, 775.84, 259.53),
        ]),
        ("2^25 - 5*2^20 + 1", 28311553, [
            (128, 256, 7757, 12, 5, 4, 62, 20, 786432, 14, 96, 405.59, 134.29),
            (192, 256, 11467, 18, 7, 2, 142, 21, 1572864, 14, 104, 598.31, 199.36),
            (256, 512, 15255, 10, 5, 1, 120, 20, 442368, 12, 96, 784.31, 261.39),
        ]),
        ("2^25 - 2^12 + 1", 33550337, [
            (128, 256, 7732, 11, 5, 4, 62, 20, 524224, 13, 72, 395.08, 132.89),
            (192, 256, 11634, 17, 7, 2, 142, 21, 1048448, 13, 80, 607.36, 199.46),
            (256, 512, 15246, 10, 5, 1, 120, 20, 524224, 12, 88, 780.81, 260.96),
        ]),
        ("2^26 - 2^16 + 1", 67043329, [
            (128, 256, 8291, 10, 6, 1, 62, 18, 180224, 12, 88, 422.52, 134.35),
            (192, 256, 11691, 18, 7, 4, 138, 22, 3047424, 15, 104, 592.18, 196.43),
            (256, 512, 15273, 10, 5, 1, 120, 20, 761856, 13, 112, 779.64, 260.72),
        ]),
        ("2^27 - 2^21 + 1", 132120577, [
            (128, 256, 8483, 10, 6, 2, 62, 19, 393216, 13, 88, 395.95, 133.15),
            (192, 256, 11882, 17, 7, 4, 141, 22, 3145728, 15, 104, 584.58, 196.05),
            (256, 512, 15638, 10, 5, 2, 120, 21, 1032192, 14, 152, 780.81, 260.96),
        ]),
        ("2^28 - 2^16 + 1", 268369921, [
            (128, 256, 8691, 10, 6, 4, 62, 20, 573440, 14, 104, 392.74, 132.04),
            (192, 256, 12552, 15, 8, 2, 139, 21, 1277952, 14, 104, 581.37, 194.47),
            (256, 512, 16224, 10, 5, 2, 120, 21, 1597440, 14, 104, 796.58, 261.62),
        ]),
    ]
    extra_23bit_witnesses = [
        ("2^23 - 5*2^19 + 1", 5767169, [
            (128, 256, 7253, 12, 5, 2, 62, 19, 262144, 13, 136, 400.33, 133.99),
        ]),
        ("2^23 - 2^20 + 1", 7340033, [
            (128, 256, 7245, 12, 5, 2, 61, 19, 262144, 13, 128, 412.01, 131.70),
            (192, 256, 10874, 17, 7, 1, 142, 20, 458752, 12, 88, 584.29, 196.01),
            (256, 512, 14689, 11, 5, 1, 120, 20, 458752, 12, 104, 777.60, 260.15),
        ]),
        ("2^23 - 5*2^11 + 1", 8378369, [
            (128, 256, 7253, 12, 5, 2, 62, 19, 261824, 13, 136, 417.85, 134.35),
            (192, 256, 10866, 17, 7, 1, 142, 20, 523648, 12, 80, 583.12, 195.47),
            (256, 512, 14680, 11, 5, 1, 120, 20, 523648, 12, 96, 775.26, 259.31),
        ]),
    ]
    band_min_extra_witnesses = [
        ("2^25 - 5*2^12 + 1", 33533953, [
            (128, 256, 7732, 11, 5, 4, 62, 20, 523968, 13, 72, 395.08, 132.89),
            (192, 256, 11475, 18, 7, 2, 136, 21, 1397248, 14, 112, 619.04, 194.95),
            (256, 512, 15072, 11, 5, 1, 120, 21, 1047936, 14, 160, 778.76, 260.50),
        ]),
        ("2^29 - 5*2^20 + 1", 531628033, [
            (128, 256, 8987, 10, 6, 4, 62, 20, 851968, 14, 80, 400.62, 134.02),
            (192, 256, 12719, 14, 8, 2, 136, 20, 851968, 13, 80, 612.62, 194.95),
            (256, 512, 16562, 10, 5, 4, 120, 22, 2768896, 15, 120, 777.01, 259.96),
        ]),
        ("2^30 - 2^18 + 1", 1073479681, [
            (128, 256, 9033, 8, 7, 1, 62, 18, 129024, 12, 96, 395.66, 133.07),
            (192, 256, 12975, 14, 8, 4, 136, 21, 1677312, 14, 80, 585.75, 194.62),
            (256, 512, 16790, 9, 5, 4, 120, 22, 1597440, 14, 96, 781.39, 261.06),
        ]),
    ]
    min_rom_floor = {128: 131.70, 192: 194.38, 256: 259.31}
    min_mlwe_floor = {128: 160.0, 192: 220.0, 256: 300.0}
    min_l_floor = {128: 5, 192: 7, 256: 5}

    def check_witness_group(q_cand: int, wits: list[tuple]) -> list[str]:
        q_bits = math.ceil(math.log2(q_cand))
        sizes_str = []
        for lam, wn, exp_tot, wk, wl, weta, wtau, ug1, wg2, wd, wom, exp_iso, exp_rom in wits:
            wg1 = 1 << ug1
            wbeta = wtau * weta
            wlogn = wn.bit_length() - 1
            wh = wtau + math.log2(comb(wn, wtau))
            wcb = max(32, math.ceil(wh / 8))
            wpk = 32 + (wn * wk * (q_bits - wd)) // 8
            wsig = (wn * wl * (1 + ug1)) // 8 + (wom * wlogn + 7) // 8 + wk + wcb
            assert wl >= min_l_floor[lam] and wpk + wsig == exp_tot and 8 <= wom <= 255 and wom % 8 == 0
            assert power2round_q(q_cand - 1, wd, q_cand)[0] < (1 << (q_bits - wd))
            assert (q_cand - 1) % (2 * wg2) == 0 and 4 * wg2 < q_cand and wtau * (1 << (wd - 1)) < wg2
            _, wl2_tail = chernoff_ternary_tail_log2(wn, wk, wd, wg2, wbeta, wtau, wom)
            _, wn_zq = nrep_metrics_ternary(wn, q_cand, wk, wl, wg1, wg2, wbeta, wl2_tail)
            _, _, wmlwe = est_mlwe_coresvp(wn, q_cand, wk, wl, weta)
            w2zeta = 2 * max(wg1 - wbeta, 2 * wg2 + 1 + wtau * (1 << (wd - 1)))
            assert wn_zq <= 6.0 and wl2_tail <= -12.5 and w2zeta < (q_cand - 1) // 2 and wmlwe >= min_mlwe_floor[lam]
            if q_bits == 23 and lam == 256:
                assert wmlwe > 340.0
            wiso_s2, _, _, _ = est_iso_msis_s2(wn, q_cand, wk, wl + 1, w2zeta)
            _, wl2_drom = min_rom_loss_crt(wn, q_cand, wl, wg1, wg2, wn_zq, 64, lam)
            wrom = combined_rom_security_1ro(wmlwe, wiso_s2, wh, wl2_drom, lam)
            wrom_cons = combined_rom_security_1ro(wmlwe - 3.5, wiso_s2, wh, wl2_drom, lam)
            assert round(wiso_s2, 2) == exp_iso and round(wrom, 2) == exp_rom and round(wrom_cons, 2) >= lam
            assert round(wrom, 2) >= min_rom_floor[lam]
            sizes_str.append(f"M{lam//64 if lam<256 else 5}={exp_tot}B({wrom:.2f}b)")
        return sizes_str

    wit_cnt = 0
    sums_23bit: dict[int, int] = {}
    for expr, q_cand, wits in solinas_ternary_witnesses:
        ok, g_min, z512, qinv = verify_solinas_ntt_prime(q_cand, 1024)
        assert ok and ((q_cand - 1) % (1 << 16) != 0 or qinv == 2 - q_cand)
        wit_cnt += len(wits)
        sizes_str = check_witness_group(q_cand, wits)
        if math.ceil(math.log2(q_cand)) == 23 and len(wits) == 3:
            sums_23bit[q_cand] = sum(w[2] for w in wits)
        print(f"  {expr:19s} = {q_cand:10d} | g={g_min:2d}, z512={z512:7d}, Q_inv={qinv:11d} | {', '.join(sizes_str)}")
    assert wit_cnt == 29

    for expr, q_cand, wits in extra_23bit_witnesses:
        ok, g_min, z512, qinv = verify_solinas_ntt_prime(q_cand, 1024)
        assert ok and ((q_cand - 1) % (1 << 16) != 0 or qinv == 2 - q_cand)
        check_witness_group(q_cand, wits)
        if len(wits) == 3:
            sums_23bit[q_cand] = sum(w[2] for w in wits)
    for expr, q_cand, wits in band_min_extra_witnesses:
        ok, g_min, z512, qinv = verify_solinas_ntt_prime(q_cand, 1024)
        assert ok and ((q_cand - 1) % (1 << 16) != 0 or qinv == 2 - q_cand)
        check_witness_group(q_cand, wits)
    assert sum(w[2] for w in band_min_extra_witnesses[0][2]) == 34279
    assert sum(w[2] for w in band_min_extra_witnesses[1][2]) == 38268
    assert sum(w[2] for w in band_min_extra_witnesses[2][2]) == 38798
    assert sums_23bit == {8380417: 32759, 8257537: 32767, 8383489: 32767, 8378369: 32799, 7340033: 32808}
    assert min(sums_23bit, key=sums_23bit.get) == 8380417
    prove_solinas_global_minimum_32759(
        all_512,
        all_1024,
        {1769473, 4188161, 5767169},
        solinas_ternary_witnesses + extra_23bit_witnesses + band_min_extra_witnesses,
    )

    print("\n=== [4/4] KIEM TOAN 7/7 BO THAM SO (ML-DSA & ROM-M*) TRUOC RAO CAN LOC MO-DUN LUONG TU 2026 ===")
    filt_rows = [
        ("ML-DSA-44", 256, 4, 4, 2, 8, 0.2500, 46.00, 50.90, 4.90, 25.45, 3.91, 604.30, 2304),
        ("ML-DSA-65", 256, 6, 5, 4, 11, 0.2479, 62.72, 69.61, 6.89, 25.52, 3.86, 215.85, 3072),
        ("ML-DSA-87", 256, 8, 7, 2, 15, 0.2489, 85.86, 94.56, 8.70, 25.33, 4.23, 186.93, 4096),
        ("Ref-5+", 256, 9, 8, 2, 17, 0.2491, 97.41, 107.04, 9.63, 25.27, 4.05, 176.24, 4608),
        ("ROM-M2", 256, 12, 5, 2, 17, 0.2076, 81.17, 107.04, 25.87, 30.33, 8.11, 12.37, 4608),
        ("ROM-M3", 256, 17, 7, 1, 24, 0.2066, 114.03, 150.70, 36.66, 30.39, 8.71, 8.48, 6400),
        ("ROM-M5", 512, 11, 5, 1, 16, 0.2148, 79.06, 102.83, 23.77, 29.91, 8.02, 12.30, 8704),
    ]
    log2_q_std = math.log2(Q_STD)
    for rname, rn, rk, rl, reta, er, erho, elf1, erf1, edf1, eqmin, ef2m, egq, ed in filt_rows:
        r = rk + rl
        rho = (rk * rl) / (r * r)
        lf1 = (rk * rl / r) * log2_q_std
        rf1 = 1.0 + r * math.log2(10.0 * (math.log(rn) + 2.0))
        df1 = rf1 - lf1
        qmin = (r / (rk * rl)) * rf1
        sig_e = math.sqrt(((2 * reta + 1) ** 2 - 1) / 12.0)
        f2_margin = (rk / r) * log2_q_std - math.log2(3.0 * sig_e * math.sqrt(r * rn))
        d_full = rn * (rk + rl + 1)
        gq = math.sqrt(2.0 * math.pi * math.e / d_full) * (Q_STD ** (1.0 - (rn * rk) / d_full))
        assert (
            r == er
            and round(rho, 4) == erho
            and round(lf1, 2) == elf1
            and round(rf1, 2) == erf1
            and round(df1, 2) == edf1
            and round(qmin, 2) == eqmin
            and f2_margin > 0.0
            and round(f2_margin, 2) == ef2m
            and round(gq, 2) == egq
            and d_full == ed
        )
    # Kiểm chứng chiến lược lai lược bỏ k_drop hàng đa thức nguyên vẹn trên ROM-M2/M3/M5 (không làm tròn)
    for kd_exp, lp_ub, lp_round, n_t, k_t, l1_t, tz_t in (
        (4, -1471.7, -1471.8, 256, 12, 6, 1547266),
        (7, -1182.4, -1182.5, 256, 17, 8, 2652162),
        (4, -1425.3, -1425.3, 512, 11, 6, 2586626),
    ):
        kd_min = next(
            kd
            for kd in range(k_t)
            if Q_STD ** (1.0 - (k_t - kd) / (k_t - kd + l1_t))
            > ((math.sqrt(n_t * (k_t - kd + l1_t)) + 7.0) ** 2) / (2.0 * math.pi)
        )
        l2_pdrop = n_t * kd_min * math.log2((2 * tz_t + 1) / Q_STD)
        assert kd_min == kd_exp and l2_pdrop < lp_ub and round(l2_pdrop, 1) == lp_round
    assert round(Q_STD ** (6.0 / 14.0), 2) == 927.07
    assert round(((math.sqrt(7168.0) + 7.0) ** 2) / (2.0 * math.pi), 2) == 1337.27
    print("  [OK] Khop 7/7 hang (Delta_F1 > 0, bien duong (F2), bay gamma_q & luoc bo hang da thuc tren ROM-M2/M3/M5).")

    elapsed = time.perf_counter() - t_start
    print(f"\nHoan tat toan bo 4 chang kiem chung voi 0 loi trong {elapsed:.2f} giay!")


if __name__ == "__main__":
    main()
