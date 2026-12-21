#!/bin/sh
set -eu

DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
BUILD_DIR="$DIR/.build"
mkdir -p "$BUILD_DIR"

CXX="${CXX:-c++}"

echo "=== [1/5] verify_witnesses.py ==="
python3 "$DIR/verify_witnesses.py"

echo "=== [2/5] audit_classification.py ==="
python3 "$DIR/audit_classification.py"

echo "=== [3/5] enumerate_circulants.cpp ==="
"$CXX" -O3 -std=c++17 "$DIR/enumerate_circulants.cpp" -o "$BUILD_DIR/enumerate_circulants"
"$BUILD_DIR/enumerate_circulants" > "$BUILD_DIR/search_out.txt"
cat "$BUILD_DIR/search_out.txt"

cat > "$BUILD_DIR/expected_search.txt" <<'EOF'
n=15 cuts=232 projective=299593 classes=25397 projective_hits=336 raw=2352 C4=0
size 12: 28 classes
n=16 cuts=257 projective=2396745 classes=203005 projective_hits=0 raw=0 C4=0
n=17 cuts=750 projective=2396745 classes=99913 projective_hits=48 raw=336 C4=48
size 12: 4 classes
n=18 cuts=765 projective=19173961 classes=2131821 projective_hits=0 raw=0 C4=0
n=19 cuts=2494 projective=19173961 classes=710269 projective_hits=0 raw=0 C4=0
EOF
diff -u "$BUILD_DIR/expected_search.txt" "$BUILD_DIR/search_out.txt"
echo "enumerate_circulants output matches expected_search.txt exactly."

echo "=== [4/5] enumerate_all17.cpp ==="
"$CXX" -O3 -std=c++17 "$DIR/enumerate_all17.cpp" -o "$BUILD_DIR/enumerate_all17"
"$BUILD_DIR/enumerate_all17" | sort > "$BUILD_DIR/all17_out.txt"
diff -u "$DIR/expected_all17.txt" "$BUILD_DIR/all17_out.txt"
echo "enumerate_all17 winners match Python C_4 scan (48/48) exactly."

echo "=== [5/5] verify_extended_orbits.py ==="
python3 "$DIR/verify_extended_orbits.py"

echo "ALL CHECKS PASSED."
