#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c INPUTS.sha256
python3 -B check.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp ScaleTransfer.lean "$tmp"
cd "$tmp"
export LEAN_PATH="$tmp:$LEAN_PATH"
lean -DwarningAsError=true -o ScaleTransfer.olean ScaleTransfer.lean
leanchecker ScaleTransfer
awk '/^theorem / {print "PTATG.ScaleTransfer."$2}' ScaleTransfer.lean > names
leanexport ScaleTransfer -- $(cat names) >proofs
fresh=${SECOND_NANODA:?Set SECOND_NANODA to the second nanoda_bin path}
python3 - <<'PY'
import json,os
json.dump(dict(export_file_path=os.path.abspath('proofs'),permitted_axioms=['Classical.choice','Quot.sound','propext'],unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,pp_declars=open('names').read().split(),pp_to_stdout=True),open('config.json','w'))
PY
for bin in nanoda_bin "$fresh";do
 "$bin" config.json >out
 grep -E '^(theorem|lemma) ' out|awk '{print $2}'|sort >returned
 diff -u <(sort names) returned
 echo "PASS $bin"
 cat returned
done
