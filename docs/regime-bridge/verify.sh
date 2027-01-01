set -eu
m=$1
case "$m" in
SSZTail) ns=SSZ.Tail;;
SSZDeficit) ns=SSZ.Deficit;;
SSZCalibration) ns=SSZ.Calibration;;
B19BudgetBridge) ns=CasuCasu.B19BudgetBridge;;
esac
names=$(awk -v ns="$ns" '$1=="theorem"{print ns "." $2}' "$m.lean")
sha256sum "$m.lean"
lean -DwarningAsError=true -o "$m.olean" "$m.lean"
leanchecker -v "$m"
echo "import $m" > "Test$m.lean"
for t in $names; do echo "#print axioms $t" >> "Test$m.lean"; done
lean "Test$m.lean"
leanexport "$m" -- $names > "$m.export"
sha256sum "$m.export"
python3 - "$m" $names <<'PY'
import json,sys
m=sys.argv[1]
json.dump(dict(export_file_path=m+'.export',permitted_axioms=['Classical.choice','Quot.sound','propext'],unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,pp_declars=sys.argv[2:],pp_to_stdout=True),open(m+'.json','w'))
PY
nanoda_bin "$m.json" > "$m.nano"
for t in $names; do grep -F "$t" "$m.nano" | head -1; done
tail -1 "$m.nano"
echo "$m PASS"
