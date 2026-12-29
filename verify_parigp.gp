/* Doi chung doc lap bang PARI/GP cho phan tich do an toan ROM va lua chon tham so ML-DSA (ROM-M2/M3/M5, NTT-512) */
default(breakloop, 0);
default(realprecision, 57);

assert_eq(a, b, msg) = {
  if (a != b,
    printf("[FAIL] PARI/GP ASSERT [%s]: got %Ps, expected %Ps\n", msg, a, b);
    quit(1);
  );
};

bitrev(v, bits) = {
  my(out = 0, x = v);
  for (i = 1, bits,
    out = (out << 1) + bitand(x, 1);
    x >>= 1;
  );
  out;
};

sample_in_ball_trace(n_deg, tau_w, b_sign0, idx_stream) = {
  my(c_vec = vector(n_deg, u, 0), pos = 1, i_idx, j_idx, s_bit);
  for (r = 0, tau_w - 1,
    i_idx = n_deg - tau_w + r;
    j_idx = n_deg;
    while (j_idx > i_idx,
      j_idx = bitand(idx_stream[pos], n_deg - 1);
      pos++;
    );
    s_bit = bittest(b_sign0, r);
    c_vec[i_idx + 1] = c_vec[j_idx + 1];
    c_vec[j_idx + 1] = if (s_bit == 1, -1, 1);
  );
  [c_vec, pos - 1];
};

run_checks() = {
  my(solinas_suite, row, q_expr, q_val, z512, qinv, g, z0, min_z, cand, q23, q26,
     pure_512, all_512, pure_1024, all_1024, qc, bit_hist, q_blen,
     f_poly, fe_poly, fo_poly, br, r256, r512, ve, vo, tw,
     sib_res, sib_c, mu_h_d14, rej44, rej65, rej87,
     rom_suites, s, vlam, vn, vk, vl, veta, vtau, ug1, g2, vd, om,
     cb1, cb2, exp_pk, exp_sig1, exp_sig2, vbeta, g1, ct0, two_zeta,
     log_n, hint_b, pk_b, sig1_b, sig2_b, h_bits, m_bins, rz_f, p0_zq, n_zq, sig_ct0, mu_h, d_om, l2_ch,
     kb_2ro, rpb_2ro, prf_adv, barrett_specs, bspec, bm, bmm, bsm, bgm, bdel,
     q_ex, n_ex, l_ex, g1_ex, g2_ex, m_ex, c_ex, p0_ex, p1_ex, p2_ex, fg_ex, pi0_ex, pi1_ex, d0_ex, d1_ex);

  /* 1. Kiem chung 11 mo-dun dai dien Solinas / Crandall-Solinas NTT (1024 | (q-1) tren ca 11 mo-dun, Bang 11 / tab:solinas-ntt-census) */
  solinas_suite = [
    [2^21 - 5*2^16 + 1, 1769473,   2166,    -1769471],
    [2^22 - 3*2^11 + 1, 4188161,   41740,   33560577],
    [2^23 - 2^13 + 1,   8380417,   1753,    58728449],
    [2^23 - 2^17 + 1,   8257537,   8254,    -8257535],
    [2^23 - 5*2^10 + 1, 8383489,   11998,   1091572737],
    [2^24 - 2^14 + 1,   16760833,  74335,   251674625],
    [2^25 - 5*2^20 + 1, 28311553,  158562,  -28311551],
    [2^25 - 2^12 + 1,   33550337,  158302,  -16773119],
    [2^26 - 2^16 + 1,   67043329,  274619,  -67043327],
    [2^27 - 2^21 + 1,   132120577, 328869,  -132120575],
    [2^28 - 2^16 + 1,   268369921, 2419351, -268369919]
  ];

  for (i = 1, #solinas_suite,
    row = solinas_suite[i];
    q_expr = row[1]; q_val = row[2]; z512 = row[3]; qinv = row[4];
    assert_eq(q_expr, q_val, Str("Solinas value row ", i));
    assert_eq(isprime(q_val), 1, Str("Primality row ", i));
    assert_eq((q_val - 1) % 1024, 0, Str("1024 | (q-1) row ", i));
    assert_eq(lift(Mod(z512, q_val)^256), q_val - 1, Str("zeta^256 == -1 mod q row ", i));
    assert_eq(lift(Mod(q_val * qinv, 2^32)), 1, Str("Montgomery Q_inv row ", i));
    if ((q_val - 1) % (2^16) == 0,
      assert_eq(qinv, 2 - q_val, Str("Closed-form Q_inv = 2 - q row ", i));
    );
    g = znprimroot(q_val);
    z0 = Mod(g, q_val)^((q_val - 1) / 512);
    min_z = q_val;
    for (u = 0, 255,
      cand = lift(z0^(2*u + 1));
      if (cand < min_z, min_z = cand);
    );
    assert_eq(min_z, z512, Str("Minimal primitive 512-th root row ", i));
  );

  /* Kiem chung toan bo thang du trung gian cua Vi du ex:lucas-solinas-verify (Muc 8.1) */
  q23 = 8380417; q26 = 67043329;
  assert_eq([lift(Mod(10, q23)^((q23 - 1) / p)) | p <- [2, 3, 11, 31]], [8380416, 949247, 2805264, 3615446], "Lucas maximal powers q23 g=10");
  assert_eq(lift(Mod(10, q23)^((q23 - 1) / 512)), 1921994, "Lucas z0 on q23");
  assert_eq(lift(Mod(1921994, q23)^181), 1753, "Lucas minimal zeta_512 at 2u+1=181 on q23");
  assert_eq([lift(Mod(10, q23)^(((q23 - 1) / 1024) * 181)), q23 - 2217225], [2217225, 6163192], "Two square roots of 1753 mod q23");
  assert_eq([lift(Mod(2217225, q23)^2), lift(Mod(6163192, q23)^2)], [1753, 1753], "Both 2217225 and 6163192 square to 1753 mod q23");
  assert_eq([lift(Mod(7, q26)^((q26 - 1) / p)) | p <- [2, 3, 11, 31]], [67043328, 7268817, 27778272, 39923828], "Lucas maximal powers q26 g=7");
  assert_eq(lift(Mod(7, q26)^((q26 - 1) / 512)), 274619, "Lucas zeta_512 at 2u+1=1 on q26");
  assert_eq(67043329 * (-67043327), -4494807829315583, "Exact Montgomery product q26 * Q_inv");
  assert_eq(-1046529 * 2^32 + 1, -4494807829315583, "Exact Montgomery quotient q26 * Q_inv");
  assert_eq((33550337 - 2 + 2^(14 - 1)) \ (2^14), 2048, "33550337 d=14 r1_max == 2048 overflows 11 bits");
  assert_eq((33550337 - 2 + 2^(13 - 1)) \ (2^13), 4095, "33550337 d=13 r1_max == 4095 fits 12 bits");

  /* 2. Dem chinh xac 21+37=58 so nguyen to (512 | q-1), phan bo 19..30 bit va 19+34=53 so nguyen to (1024 | q-1) */
  pure_512 = List(); all_512 = List();
  pure_1024 = List(); all_1024 = List();
  for (a = 18, 30,
    for (b = 9, a - 1,
      forstep (c = 1, 5, 2,
        qc = 2^a - c * 2^b + 1;
        if (qc > 2^18 && (qc - 1) % 512 == 0 && isprime(qc),
          listput(all_512, qc);
          if (c == 1, listput(pure_512, qc));
          if ((qc - 1) % 1024 == 0,
            listput(all_1024, qc);
            if (c == 1, listput(pure_1024, qc));
          );
        );
      );
    );
  );
  pure_512 = Set(pure_512); all_512 = Set(all_512);
  pure_1024 = Set(pure_1024); all_1024 = Set(all_1024);
  assert_eq(#pure_512, 21, "21 pure Solinas primes with 512 | (q-1)");
  assert_eq(#all_512, 58, "58 total Solinas/Crandall primes with 512 | (q-1)");
  assert_eq(#pure_1024, 19, "19 pure Solinas primes with 1024 | (q-1)");
  assert_eq(#all_1024 - #pure_1024, 34, "34 Crandall-Solinas primes with 1024 | (q-1)");
  assert_eq(#all_1024, 53, "53 total Solinas/Crandall primes with 1024 | (q-1)");
  bit_hist = vector(12, u, 0);
  for (idx_p = 1, #all_512,
    q_blen = #binary(all_512[idx_p] - 1);
    bit_hist[q_blen - 18]++;
  );
  assert_eq(bit_hist, [3, 4, 2, 3, 6, 8, 8, 3, 4, 7, 6, 4], "Solinas prime bit-length distribution 19..30 bits");

  /* 3. Cau noi dai so NTT_512 <-> 2 x NTT_256 tren F_{8380417} va Vi du ex:sample-in-ball-trace (Muc 2.3, n=8, tau=3) */
  assert_eq(matsize(factormod('x^256 + 1, q23))[1], 256, "x^256 + 1 splits into 256 linear factors");
  assert_eq(matsize(factormod('x^512 + 1, q23))[1], 512, "x^512 + 1 splits into 512 linear factors");
  assert_eq(lift(Mod(2217225, q23)^2), 1753, "zeta_1024^2 == 1753 mod q23");
  assert_eq(lift(Mod(2217225, q23)^512), q23 - 1, "zeta_1024^512 == -1 mod q23");
  assert_eq(lift(Mod(256, q23)^(-1) * Mod(2^64, q23)), 41978, "256^-1 * R^2 mod q23 == 41978");
  assert_eq(lift(Mod(512, q23)^(-1) * Mod(2^64, q23)), 20989, "512^-1 * R^2 mod q23 == 20989");

  sib_res = sample_in_ball_trace(8, 3, 2, [15, 9, 22, 14]);
  sib_c = sib_res[1];
  assert_eq(sib_res[2], 4, "SampleInBall_{8,3} consumes 4 index bytes (15 rejected, 9/22/14 accepted)");
  assert_eq(sib_c, [0, 1, 0, 0, 0, 0, 1, -1], "SampleInBall_{8,3} output c(x) = x + x^6 - x^7");
  assert_eq(2^3 * binomial(8, 3), 448, "|B_3(8)| == 448");

  f_poly = sum(u = 0, 511, Mod((1337 * u^2 + 42 * u + 19) % q23, q23) * 'x^u);
  fe_poly = sum(u = 0, 255, polcoeff(f_poly, 2 * u) * 'x^u);
  fo_poly = sum(u = 0, 255, polcoeff(f_poly, 2 * u + 1) * 'x^u);
  for (j = 0, 255,
    br = bitrev(j, 8);
    r256 = Mod(1753, q23)^(2 * br + 1);
    tw = Mod(2217225, q23)^(2 * br + 1);
    assert_eq(tw^2, r256, "tw^2 == r256");
    ve = subst(fe_poly, 'x, r256);
    vo = subst(fo_poly, 'x, r256);
    assert_eq(subst(f_poly, 'x, tw), ve + tw * vo, "Dual NTT_256 positive branch == f(tw)");
    assert_eq(subst(f_poly, 'x, -tw), ve - tw * vo, "Dual NTT_256 negative branch == f(-tw)");
  );

  /* 4. Doi chung luc luong B_tau, Nhan xet Muc 3.3 va toan bo rang buoc ROM-M2 / ROM-M3 / ROM-M5 (1-RO & 2-RO) */
  mu_h_d14 = (256 * 4 * sqrt(2.0 / Pi) * sqrt(39 * (2^(2 * 14) - 1.0) / 12.0)) / (2.0 * (95232 - 78));
  assert_eq(round(100 * mu_h_d14), 12681, "ML-DSA-44 d=14 normal hint mean mu_h == 126.81");
  rej44 = 1.0 - ((2 * 2^17 - 2 * 78 - 1.0) / (2.0 * 2^17))^(256 * 4);
  rej65 = 1.0 - ((2 * 2^19 - 2 * 196 - 1.0) / (2.0 * 2^19))^(256 * 5);
  rej87 = 1.0 - ((2 * 2^19 - 2 * 120 - 1.0) / (2.0 * 2^19))^(256 * 7);
  assert_eq([round(1000 * rej87), round(1000 * rej65), round(1000 * rej44)], [338, 381, 459], "Gate-1 rejection rates 33.8%--45.9%");

  assert_eq(3^256 < 2^512, 1, "Ternary ceiling 3^256 < 2^512 on n=256");
  assert_eq(2^132 * binomial(256, 132) < 2^384 && 2^133 * binomial(256, 133) > 2^384, 1, "M3 n=256 entropy threshold tau >= 133");
  assert_eq(2^117 * binomial(512, 117) < 2^512 && 2^118 * binomial(512, 118) > 2^512, 1, "M5 n=512 entropy threshold tau >= 118");
  assert_eq(2^61 * binomial(256, 61) > 2^258, 1, "ROM-M2 |B_61(256)| > 2^258");
  assert_eq(2^136 * binomial(256, 136) > 2^386, 1, "ROM-M3 |B_136(256)| > 2^386 > 2^384");
  assert_eq(2^120 * binomial(512, 120) > 2^515, 1, "ROM-M5 |B_120(512)| > 2^515 > 2^512");

  rom_suites = [
    /* [lam, n, k, l, eta, tau, ug1, g2, d, om, cb1, cb2, exp_pk, exp_sig1, exp_sig2] */
    [128, 256, 12, 5, 2,  61, 19, 261888, 13, 128, 33,  52, 3872, 3373, 3392],
    [192, 256, 17, 7, 1, 136, 20, 523776, 12,  96, 49,  76, 6016, 4866, 4893],
    [256, 512, 11, 5, 1, 120, 20, 523776, 12,  96, 65, 100, 7776, 6904, 6939]
  ];

  for (idx = 1, #rom_suites,
    s = rom_suites[idx];
    vlam = s[1]; vn = s[2]; vk = s[3]; vl = s[4]; veta = s[5]; vtau = s[6];
    ug1 = s[7]; g2 = s[8]; vd = s[9]; om = s[10]; cb1 = s[11]; cb2 = s[12];
    exp_pk = s[13]; exp_sig1 = s[14]; exp_sig2 = s[15];
    vbeta = vtau * veta;
    g1 = 2^ug1;
    ct0 = vtau * 2^(vd - 1);
    two_zeta = 2 * max(g1 - vbeta, 2 * g2 + 1 + ct0);
    assert_eq((q23 - 1) % (2 * g2), 0, Str("(C3) 2*g2 | (q-1) ROM-M suite ", idx));
    assert_eq(q23 > 4 * g2, 1, Str("(C3) q > 4*g2 ROM-M suite ", idx));
    assert_eq(2 * g1 < q23 && vbeta < g1 && vbeta < g2, 1, Str("(C4)-(C5) ROM-M suite ", idx));
    assert_eq(ct0 < g2, 1, Str("(C7) ct0 < g2 ROM-M suite ", idx));
    assert_eq(q23 - 1 + 2^(vd - 1) <= 2^23, 1, Str("(C7) Power2Round bitfit ROM-M suite ", idx));
    assert_eq(two_zeta < (q23 - 1) / 2, 1, Str("Non-wraparound 2*zeta < (q-1)/2 ROM-M suite ", idx));
    assert_eq(q23 >= 12 * ct0 + 13, 1, Str("Ternary modulus scaling lock ROM-M suite ", idx));

    sig_ct0 = sqrt(vtau * (2^(2 * vd) - 1.0) / 12.0);
    mu_h = (vn * vk * sqrt(2.0 / Pi) * sig_ct0) / (2.0 * (g2 - vbeta));
    d_om = (om - mu_h) / mu_h;
    l2_ch = mu_h * (d_om - (1.0 + d_om) * log(1.0 + d_om)) / log(2.0);
    assert_eq(l2_ch <= -12.5, 1, Str("Chernoff tail <= 2^-12.5 ROM-M suite ", idx));

    m_bins = (q23 - 1) / (2 * g2);
    rz_f = ((2 * g1 - 2 * vbeta - 1.0) / (2.0 * g1))^(vn * vl);
    p0_zq = ((m_bins * (2 * (g2 - vbeta) - 1.0)) / q23)^(vn * vk);
    n_zq = 1.0 / (rz_f * p0_zq * (1.0 - 2.0^l2_ch));
    assert_eq(n_zq <= 6.0, 1, Str("N_rep <= 6.0 ROM-M suite ", idx));

    h_bits = log(2^vtau * binomial(vn, vtau)) / log(2.0);
    assert_eq(max(32, ceil(h_bits / 8)), cb1, Str("1-RO c_bytes ROM-M suite ", idx));
    assert_eq(max((3 * vlam) \ 8 + 4, ceil(h_bits / 8)), cb2, Str("2-RO c_bytes ROM-M suite ", idx));

    log_n = if (vn == 512, 9, 8);
    hint_b = ceil((om * log_n) / 8) + vk;
    pk_b = 32 + (vn * vk * (23 - vd)) / 8;
    sig1_b = (vn * vl * (1 + ug1)) / 8 + hint_b + cb1;
    sig2_b = (vn * vl * (1 + ug1)) / 8 + hint_b + cb2;
    assert_eq((vn * (1 + ug1)) % 8, 0, Str("Zero-padding z_packed ROM-M suite ", idx));
    assert_eq((om * log_n) % 8, 0, Str("Byte-aligned hint index slots ROM-M suite ", idx));
    assert_eq(pk_b, exp_pk, Str("pk bytes ROM-M suite ", idx));
    assert_eq(sig1_b, exp_sig1, Str("1-RO sig bytes ROM-M suite ", idx));
    assert_eq(sig2_b, exp_sig2, Str("2-RO sig bytes ROM-M suite ", idx));

    /* Kiem chung do dai khoa PRF mo rong tron byte (k_bytes, rhopp_bytes) o che do 2-RO (Muc 5.7, Dinh ly thm:prf-hedged-signing & Bo de lem:seed-two-oracle-reduction) */
    kb_2ro = (2 * vlam + 8) \ 8;
    rpb_2ro = (2 * vlam + 72) \ 8;
    prf_adv = 2.0^(vlam - 8 * kb_2ro) + (2.0^(64 + vlam) + 2.0^63 * (2.0^64 - 1.0)) / 2.0^(8 * rpb_2ro);
    assert_eq(prf_adv < 2.0^(-vlam), 1, Str("2-RO two-tier PRF bound < 2^-lam suite ", idx));
  );

  /* 5. Kiem chung bat dang thuc nghiem ngat P_drop (Muc 8.2) va 5 cap hang so Barrett (Muc 3.3, Nhan xet rem:d-phase-transition-and-nrep-models) */
  assert_eq(256 * 4 * log((2 * 1547266 + 1.0) / q23) / log(2.0) < -1471.7, 1, "ROM-M2 strict l2_pdrop < -1471.7");
  assert_eq(256 * 7 * log((2 * 2652162 + 1.0) / q23) / log(2.0) < -1182.4, 1, "ROM-M3 strict l2_pdrop < -1182.4");
  assert_eq(512 * 4 * log((2 * 2586626 + 1.0) / q23) / log(2.0) < -1425.3, 1, "ROM-M5 strict l2_pdrop < -1425.3");
  barrett_specs = [[44, 11275, 24], [16, 1025, 22], [11, 11275, 26], [8, 1025, 23], [6, 3075, 25]];
  for (bidx = 1, #barrett_specs,
    bspec = barrett_specs[bidx];
    bm = bspec[1]; bmm = bspec[2]; bsm = bspec[3];
    bgm = (q23 - 1) / (256 * bm);
    bdel = 2^(bsm - 1) - bgm * bmm;
    assert_eq(bdel >= 1 && (2 * bm - 1) * bdel <= bmm && 65472 * bmm + 2^(bsm - 1) < 2^31, 1, Str("Barrett spec m=", bm));
  );

  /* 6. Kiem chung phan so chinh xac cua Vi du ex:corank-min-entropy tren R_17^{2x2} (Muc 5.3, Bo de lem:commitment-min-entropy) */
  q_ex = 17; n_ex = 2; l_ex = 2; g1_ex = 8; g2_ex = 2;
  m_ex = (q_ex - 1) / (2 * g2_ex);
  assert_eq(1 <= g1_ex && g1_ex <= (q_ex + 1) / 2 && (q_ex - 1) % (2 * g2_ex) == 0 && q_ex > 4 * g2_ex, 1, "Lemma lem:commitment-min-entropy hypotheses on q=17");
  c_ex = ((2 * g2_ex + 1) / (2 * g1_ex - 1))^(n_ex * l_ex);
  assert_eq(c_ex == 1/81 && c_ex >= 1 / m_ex^(n_ex * l_ex), 1, "C = 1/81 >= 1/256 Dirichlet LB");
  p0_ex = (q_ex^2 - 1) * (q_ex^2 - q_ex) / q_ex^4;
  p1_ex = (q_ex^2 - 1)^2 / (q_ex^4 * (q_ex - 1));
  p2_ex = 1 / q_ex^4;
  assert_eq([p0_ex, p1_ex, p2_ex], [4608/4913, 5184/83521, 1/83521], "Exact p_s on F_17^{2x2}");
  fg_ex = (p0_ex + p1_ex * 'x + p2_ex * 'x^2)^n_ex;
  assert_eq(subst(fg_ex, 'x, 1), 1, "Sum pi_j == 1");
  pi0_ex = polcoeff(fg_ex, 0);
  pi1_ex = polcoeff(fg_ex, 1);
  assert_eq([pi0_ex, pi1_ex, polcoeff(fg_ex, 2), polcoeff(fg_ex, 3), polcoeff(fg_ex, 4)], [21233664/24137569, 47775744/410338673, 27030528/6975757441, 10368/6975757441, 1/6975757441], "Exact pi_0..pi_4");
  d0_ex = 1 - pi0_ex;
  d1_ex = 1 - pi0_ex - pi1_ex;
  assert_eq(d0_ex, 2903905/24137569, "Exact delta_0");
  assert_eq(d1_ex, 1590641/410338673, "Exact delta_1 == 27040897/6975757441");
  assert_eq((c_ex / (1 - d0_ex)) * pi0_ex, 1/81, "Exact eps_bar_0 == 1/81");
  assert_eq((c_ex / (1 - d1_ex)) * (pi0_ex + q_ex * pi1_ex), 221/6237, "Exact eps_bar_1 == 221/6237");

  print("[OK] PARI/GP verification passed (11/11 Solinas 1024|(q-1) rows, 58/53 prime census & bit distribution, NTT_512 == 2xNTT_256 bridge, SampleInBall_{8,3}, ROM-M2/M3/M5 1-RO & 2-RO, ex:corank-min-entropy).");
};

run_checks();
quit(0);
