set -eu
echo "5f80a70394503bd2eb254f8d0276cbb689ccf03afd6bc6567745ea96ce53df35  $1" | sha256sum -c - >/dev/null
for m in B19BudgetBridge SSZTail SSZCalibration SSZDeficit; do
  "$1" "$m.json" > "$m.second"
  awk '/^theorem /{print $2}' "$m.second" | sort > "$m.actual"
  awk -v ns="$(awk '/^namespace /{print $2;exit}' "$m.lean")" '$1=="theorem"{print ns "." $2}' "$m.lean" | sort > "$m.expected"
  diff -u "$m.expected" "$m.actual"
  diff -u "$m.expected" <(awk '/^theorem /{print $2}' "$m.nano" | sort)
  echo "$m matched both kernels"
  cat "$m.actual"
done
