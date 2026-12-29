# Kiểm chứng Độc lập Độ An toàn Cụ thể trong ROM và Lựa chọn Tham số cho ML-DSA (CRYSTALS-Dilithium)

Kho mã nguồn này cung cấp chương trình kiểm chứng số học bằng thư viện chuẩn Python 3, kịch bản đối chứng độc lập trên PARI/GP và ba mô-đun chứng minh hình thức trên Lean 4 (Mathlib4) đi kèm công trình:

> Nguyễn Ngọc Kiệt, Nguyễn Quang Quý, Phạm Bá Đức, *"Cấu trúc Đại số, Chứng minh Độ An toàn và Lựa chọn Tham số cho Lược đồ Chữ ký Số Dựa trên Lưới ML-DSA (CRYSTALS-Dilithium) trong Mô hình Tiên tri Ngẫu nhiên Cổ điển"*.

## Cấu trúc Kho Mã Nguồn

- `reproduce_results.py`: Chương trình kiểm chứng độc lập viết hoàn toàn bằng thư viện chuẩn Python 3 (tương ứng nguyên văn với Phụ lục A của bài báo):
  - Khối 1: Số học trên hai vành chia đường tròn $R_{q,256}$ và $R_{q,512}$ modulo $q = 8\,380\,417$, cầu nối tách chẵn-lẻ $\mathsf{NTT}_{512} \leftrightarrow 2 \times \mathsf{NTT}_{256}$, phép nhân nhị thức bậc nhất `BaseMul` tái sử dụng bảng hằng số `ZETAS_256[128..255]`, phép chia Barrett 32-bit không rẽ nhánh cho năm ước số $m \in \{44, 16, 11, 8, 6\}$, thuật toán lấy mẫu đều $\mathsf{SampleInBall}_{n,\tau}$ và cặp hàm đóng gói luồng gợi ý $\mathsf{HintBitPack}_{n,k,\omega} / \mathsf{HintBitUnpack}_{n,k,\omega}$.
  - Khối 2: Bộ ước lượng Core-SVP $\mathsf{Est}_{\mathsf{S2}}$ có xét lược bỏ hàng mô-đun và rào cản mặt phẳng hình chữ Z, phân phối số khuyết hạng với độ chính xác 670 chữ số thập phân, cận suy giảm quy gọn $\Delta_{\mathsf{ROM}}$, cận đuôi nhân Chernoff cho trọng số gợi ý và đánh giá các bộ tham số `ROM-M2`, `ROM-M3` ($n = 256$) cùng `ROM-M5` ($n = 512$) đạt `131.70`, `194.38`, `259.31` bit trên cả mô hình một tiên tri (`7,245 / 10,882 / 14,680` byte) lẫn mô hình hạt giống hai tiên tri (`7,264 / 10,909 / 14,715` byte).
  - Khối 3: Khảo sát toàn bộ 58 số nguyên tố Solinas-Crandall dưới 30 bit hỗ trợ biến đổi $\mathsf{NTT}$ bậc 256 (trong đó 53 số hỗ trợ đồng thời bậc 512) và chứng nhận cực tiểu kích thước ba mức `32,759` byte tại $q = 8\,380\,417$.
  - Khối 4: Kiểm toán bảy cấu hình (`ML-DSA-44/65/87`, cấu hình mở rộng Vòng 3 và `ROM-M2/M3/M5`) trước hai điều kiện bán ổn định của giải thuật lọc mô-đun lượng tử năm 2026.
- `verify_parigp.gp`: Kịch bản kiểm tra chéo độc lập trên hệ đại số máy tính PARI/GP cho họ số nguyên tố Solinas-Crandall, hằng số khử Montgomery 32-bit, cầu nối $\mathsf{NTT}_{512} \leftrightarrow 2 \times \mathsf{NTT}_{256}$, thuật toán $\mathsf{SampleInBall}$, phân phối số khuyết hạng và cận độ an toàn ROM hợp thành.
- `MathResearch.lean` và `MathResearch/{Basic,DilithiumFoundations,RomM5Support}.lean`: Ba mô-đun chứng minh hình thức trên Lean 4 (`v4.37.0-rc1`) và thư viện Mathlib4 (không sử dụng `sorry` hay tiên đề tự đặt), bao gồm tiêu chuẩn nguyên tố Lucas tại $q = 8\,380\,417$, phép chia dư đối xứng $\operatorname{mods}$, bất đẳng thức chuẩn trên vành chia đường tròn, phân rã $\mathsf{Power2Round}_q$ và $\mathsf{Decompose}_q$, phép chia Barrett 32-bit, đồng nhất thức đảo bit và tầng bướm ngoài bậc 512, kích thước thớ đồng nhất của $\mathsf{SampleInBall}_{n,\tau}$, bất đẳng thức $|B_{120}(512)| > 2^{512}$ và tính song ánh của $\mathsf{HintBitPack}_{n,k,\omega} / \mathsf{HintBitUnpack}_{n,k,\omega}$.

## Hướng Dẫn Chạy Kiểm Chứng

### 1. Kiểm chứng bằng Python 3 (chỉ dùng thư viện chuẩn, Python >= 3.10)

```bash
python3 -u reproduce_results.py
```

### 2. Đối chứng độc lập bằng PARI/GP (PARI/GP >= 2.15)

```bash
gp -q verify_parigp.gp </dev/null
```

### 3. Biên dịch các chứng minh hình thức trên Lean 4 + Mathlib4

Cài đặt trình quản lý phiên bản [`elan`](https://github.com/leanprover/elan), tải bộ nhớ đệm biên dịch sẵn của Mathlib4 và biên dịch thư viện `MathResearch`:

```bash
lake exe cache get
LEAN_NUM_THREADS=2 lake build MathResearch
```

## Giấy Phép

Phát hành theo giấy phép Apache License 2.0 (`LICENSE`).
