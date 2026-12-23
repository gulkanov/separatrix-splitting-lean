#!/bin/bash
# External check: exports the theorems listed in scripts/external_names.txt with all their dependencies
# and checks them with nanoda, an independent implementation of the Lean kernel in Rust.
#
# Usage, after `lake build`:  bash scripts/external_check.sh      (Linux, macOS or Git Bash)
#
# The programs leanexport and nanoda_bin are looked for in the Lean toolchain and on the PATH. The check takes
# about five minutes and about 0.8 GB on the disk; the export file is deleted at the end. Do not
# change the Lean files while the export is running.
cd "$(dirname "$0")/.." || exit 1
export PATH="$PATH:$(cygpath -u "$(lean --print-prefix)" 2>/dev/null || lean --print-prefix)/bin"
command -v leanexport > /dev/null || { echo "leanexport was not found"; exit 1; }
command -v nanoda_bin > /dev/null || { echo "nanoda_bin was not found"; exit 1; }
OUT=.lake/check
mkdir -p $OUT
ABS="$(cygpath -m "$PWD" 2>/dev/null || pwd)/$OUT"
NAMES=$(grep -v '^#' scripts/external_names.txt | tr -d '\r' | tr '\n' ' ')
cat > $OUT/nanoda.json <<JSON
{
  "export_file_path": "$ABS/main.export",
  "use_stdin": false,
  "num_threads": 2,
  "stack_size_bytes": 536870912,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": ["Separatrix.Main.theorem_1_all"],
  "pp_output_path": "$ABS/pp.txt",
  "pp_to_stdout": false,
  "print_success_message": true
}
JSON
echo "theorems to check: $(echo $NAMES | wc -w)"
: > $OUT/pp.txt      # nanoda needs an existing file for its printed output
lake env leanexport Separatrix -- $NAMES > $OUT/main.export || { rm -f $OUT/main.export; exit 1; }
nanoda_bin $OUT/nanoda.json
CODE=$?
rm -f $OUT/main.export
echo "exit code of nanoda: $CODE"
exit $CODE
