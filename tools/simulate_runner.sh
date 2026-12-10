#!/usr/bin/env bash
# Nachstellung des Release-Tors auf dem GitHub-Runner: frischer Klon, kein Heimatverzeichnis, keine örtlichen Bestände.
#   bash tools/simulate_runner.sh <Repo> <neuer Zielordner> [--commit=<Hash>] [:(exclude,glob)Muster ...]
# Läuft wie .github/workflows/release-gate.yml: erst das Release-Tor, dann die Gegenproben (unittest). Ende 0 nur, wenn
# beide bestehen; die Zeile NACHSTELLUNG_ERGEBNIS nennt beide Endecodes. Braucht Linux mit unshare und git, rsync nur
# ohne --commit: Ein tmpfs verdeckt /home, der Zielordner muss deshalb außerhalb davon liegen (zum Beispiel /tmp/...).
#   --commit=<Hash>: genau dieser Commit, so wie ihn die CI auscheckt (das Manifest wird nicht geschrieben).
#   ohne --commit: der Stand des Arbeitsbaums – geänderte und neue, nicht ignorierte Dateien ohne die ausgeschlossenen
#   Pfade (Dateien laufender Arbeiter); Gelöschtes wird nicht nachgeführt. Das Manifest wird für diesen Stand neu geschrieben.
# Das Quellrepo wird nicht verändert. Nicht nachgestellt: Python 3.12 des Runners, falls der Rechner eine andere Version hat.
set -euo pipefail
if [ "$#" -lt 2 ]; then
  echo "Aufruf: simulate_runner.sh <Repo> <neuer Zielordner> [--commit=<Hash>] [:(exclude,glob)Muster ...]" >&2; exit 2
fi
quelle=$(realpath "$1"); ziel=$2; shift 2
commit=''; ausschluss=()
for a in "$@"; do
  if [[ $a == --commit=* ]]; then commit=${a#--commit=}; else ausschluss+=("$a"); fi
done
modus=arbeitsbaum; [ -n "$commit" ] && modus=commit
if [ -e "$ziel" ]; then echo "Ziel existiert bereits: $ziel" >&2; exit 2; fi
mkdir -p "$ziel/home"
git clone -q "$quelle" "$ziel/beweise"
if [ -n "$commit" ]; then
  git -C "$ziel/beweise" checkout -q --detach "$commit"
else
  git -C "$quelle" ls-files -z --modified --others --exclude-standard -- . ${ausschluss[@]+"${ausschluss[@]}"} |
    rsync -a --from0 --files-from=- "$quelle/" "$ziel/beweise/"
  git -C "$ziel/beweise" add -A
  git -C "$ziel/beweise" -c user.name=Nachstellung -c user.email=nachstellung@example.invalid -c commit.gpgsign=false \
    commit -q -m 'Arbeitsbaum'
fi
echo "NACHSTELLUNG $(date -u +%Y-%m-%dT%H:%M:%SZ) $(git -C "$ziel/beweise" rev-parse HEAD) ($ziel/beweise)"
unshare -r -m bash -c '
  set -uo pipefail
  ziel=$1
  mount -t tmpfs none /home
  export HOME="$ziel/home"
  cd "$ziel/beweise"
  if [ "$2" = arbeitsbaum ]; then python3 -IB tools/build_manifest.py; fi
  python3 -IB tools/check_release.py; tor=$?
  python3 -IB -m unittest discover -s tests; gegenproben=$?
  echo "NACHSTELLUNG_ERGEBNIS Tor=$tor Gegenproben=$gegenproben $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  [ "$tor" = 0 ] && [ "$gegenproben" = 0 ]
' nachstellung "$ziel" "$modus"
