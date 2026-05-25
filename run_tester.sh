# set -euo pipefail

mkdir -p failed_cases failed_tl failed_aggressive failed_asan slow_cases slow_aggressive

echo "=== Build release ==="
gcc -O2 -std=c11 -Wall -Wextra -Wshadow -Wconversion -Wno-unused-parameter main.c -o psf_O2

echo "=== Normal brutal v3 ==="
python3 psf_total_harness_v3.py ./psf_O2 \
  --profile brutal \
  --include-tl \
  --include-risky \
  --validate-contract warn \
  --timeout 3.0 \
  --tl-limit 0.5 \
  --strict-output \
  --shuffle \
  --seed-start 1 \
  --seed-count 1 \
  --save-fail-dir failed_cases \
  --show-slowest 50 \
  --progress line \
  --progress-every 200

echo "=== TL hunter v3 ==="
python3 psf_total_harness_v3.py ./psf_O2 \
  --hunt-tl \
  --hunt-rounds 5 \
  --hunt-keep 50 \
  --hunt-mutate-top 20 \
  --hunt-max-candidates 3000 \
  --timeout 3.0 \
  --tl-limit 0.5 \
  --strict-output \
  --validate-contract warn \
  --save-fail-dir failed_tl \
  --save-hunt-dir slow_cases \
  --progress line \
  --progress-every 100

echo "=== Aggressive WA/TL v6 ==="
python3 psf_total_harness_v6_aggressive.py ./psf_O2 \
  --aggressive \
  --timeout 3.0 \
  --tl-limit 0.5 \
  --seed-start 1 \
  --seed-count 20 \
  --validate-contract warn \
  --strict-output \
  --save-fail-dir failed_aggressive \
  --save-hunt-dir slow_aggressive \
  --show-slowest 50 \
  --progress line \
  --progress-every 200

echo "=== Build ASAN/UBSAN ==="
gcc -O1 -g -std=c11 \
  -fsanitize=address,undefined \
  -fno-omit-frame-pointer \
  -Wall -Wextra -Wshadow -Wconversion -Wno-unused-parameter \
  main.c -o psf_asan

echo "=== ASAN/UBSAN deep ==="
ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 \
UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 \
python3 psf_total_harness_v3.py ./psf_asan \
  --profile deep \
  --include-tl \
  --include-risky \
  --validate-contract warn \
  --timeout 5.0 \
  --tl-limit 1.5 \
  --strict-output \
  --shuffle \
  --seed-start 1 \
  --seed-count 5 \
  --save-fail-dir failed_asan \
  --show-slowest 50 \
  --progress line \
  --progress-every 100

echo "=== ALL CHECKS PASSED ==="
