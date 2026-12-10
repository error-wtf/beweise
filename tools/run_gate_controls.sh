#!/usr/bin/env bash
# run_gate_controls.sh
#
# Negativ- und Positivkontrollen der analytischen Tore: Drei isolierte Dateien werden gegen die Bauausgaben eines
# strikten Replays kompiliert. Sie zeigen, dass die Anforderung der Tore (`#check` eines Zertifikats mit dem
# ursprünglichen Zieltyp, ohne zusätzliche Prämissen) ein Zertifikat mit Zusatzprämisse und ein abgeschwächtes
# Zertifikat abweist und ein gültiges bestehen lässt. Das Spielzeugziel der Positivkontrolle ersetzt keines der
# neun echten Ziele.
#
#   bash tools/run_gate_controls.sh --bau VERZEICHNIS [--lean PROGRAMM] [--packages VERZEICHNIS] [--ausgabe VERZEICHNIS]
#       --bau       Bauverzeichnis eines abgeschlossenen strikten Replays (enthält SSZPaperAll.olean und die Module)
#       --lean      das lean-Programm (Voreinstellung: Toolchain v4.35.0-rc4 unter ~/.elan)
#       --packages  Ordner mit den Bibliothekspaketen (Voreinstellung /home/error/math-verify/.lake/packages)
#       --ausgabe   Zielverzeichnis für Quellen, Protokolle und Quittung
#                   (Voreinstellung forschung/belege/tor-kontrollen-20261210)
#   bash tools/run_gate_controls.sh --check
#       Die gespeicherte Quittung muss zu den gespeicherten Quellen und Protokollen passen; Ende 0, sonst 1.
set -uo pipefail
export LC_ALL=C
SKRIPT=$(readlink -f -- "${BASH_SOURCE[0]}")
ROOT=$(dirname -- "$(dirname -- "$SKRIPT")")
QUELLEN=$ROOT/forschung/abdeckung/tor-kontrollen
LEAN=/home/error/.elan/toolchains/leanprover--lean4---v4.35.0-rc4/bin/lean
PACKAGES=/home/error/math-verify/.lake/packages
AUSGABE=$ROOT/forschung/belege/tor-kontrollen-20261210
BAU=

fehler() { echo "TOR_KONTROLLE_FEHLER $*" >&2; exit 1; }
sha() { sha256sum -- "$1" | cut -d' ' -f1; }

while (( $# > 0 )); do
  case $1 in
    --bau) shift; [[ $# -gt 0 ]] || fehler "--bau braucht ein Verzeichnis"; BAU=$1 ;;
    --lean) shift; [[ $# -gt 0 ]] || fehler "--lean braucht ein Programm"; LEAN=$1 ;;
    --packages) shift; [[ $# -gt 0 ]] || fehler "--packages braucht ein Verzeichnis"; PACKAGES=$1 ;;
    --ausgabe) shift; [[ $# -gt 0 ]] || fehler "--ausgabe braucht ein Verzeichnis"; AUSGABE=$1 ;;
    --check) PRUEFEN=1 ;;
    --hilfe|-h) sed -n '2,/^$/p' "$SKRIPT" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) fehler "Unbekanntes Argument: $1 (siehe --hilfe)" ;;
  esac
  shift
done

# Name: erwarteter Ende-Code (0 = Anforderung bestanden; 1 = Anforderung muss scheitern)
NAMEN=(TorKontrolle_Falsch_Praemisse TorKontrolle_Falsch_Geschwaecht TorKontrolle_Gueltig_Spielzeug)
declare -A ERWARTET=([TorKontrolle_Falsch_Praemisse]=1 [TorKontrolle_Falsch_Geschwaecht]=1 [TorKontrolle_Gueltig_Spielzeug]=0)
[[ -d $QUELLEN ]] || fehler "Quellen fehlen: $QUELLEN"
for n in "${NAMEN[@]}"; do
  [[ -f $QUELLEN/$n.lean ]] || fehler "Quelldatei fehlt: $n.lean"
done

if [[ -n ${PRUEFEN:-} ]]; then
  [[ -f $AUSGABE/quittung.json ]] || fehler "Quittung fehlt: $AUSGABE/quittung.json"
  ok=0
  while IFS=$'\t' read -r name quelle_sha log_sha code erwartet; do
    [[ $(sha "$QUELLEN/$name.lean") == "$quelle_sha" ]] || { fehler "Quelle geändert: $name"; }
    [[ -f $AUSGABE/logs/$name.compile.log && $(sha "$AUSGABE/logs/$name.compile.log") == "$log_sha" ]] || { fehler "Protokoll fehlt oder geändert: $name"; }
    [[ $code == "$erwartet" ]] || { fehler "Kontrolle nicht bestanden: $name (Ende $code, erwartet $erwartet)"; }
    ok=$((ok + 1))
  done < <(python3 -IB -c 'import json,sys
for z in json.load(open(sys.argv[1]))["kontrollen"]:
    print("\t".join([z["name"], z["quelle_sha256"], z["protokoll_sha256"], str(z["ende"]), str(z["erwartet"])]))' "$AUSGABE/quittung.json")
  echo "TOR_KONTROLLEN_OK $ok Kontrollen"
  exit 0
fi

[[ -n $BAU && -f $BAU/SSZPaperAll.olean ]] || fehler "--bau muss das Bauverzeichnis eines abgeschlossenen Replays sein (SSZPaperAll.olean)"
[[ -x $LEAN ]] || fehler "lean nicht ausführbar: $LEAN"
BIBLIOTHEKEN=$(find "$PACKAGES" -maxdepth 5 -type d -path '*/.lake/build/lib/lean' | sort | tr '\n' ':')
[[ -n $BIBLIOTHEKEN ]] || fehler "keine Bibliothekspakete unter $PACKAGES"
export LEAN_PATH="$BAU:$BIBLIOTHEKEN"
mkdir -p -- "$AUSGABE/logs"
TMP=$(mktemp -d) || fehler "kein temporäres Verzeichnis"
trap 'rm -rf -- "$TMP"' EXIT

{
  printf '{\n "art": "Negativ- und Positivkontrollen der analytischen Tore",\n'
  printf ' "zeit_utc": "%s",\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  printf ' "lean": "%s",\n' "$("$LEAN" --version | head -1 | sed 's/"/\\"/g')"
  printf ' "lean_sha256": "%s",\n' "$(sha "$LEAN")"
  printf ' "bau_ss_z_paper_all_olean_sha256": "%s",\n' "$(sha "$BAU/SSZPaperAll.olean")"
  printf ' "hinweis": "Gegen die Bauausgaben eines Replays kompiliert, mit -DwarningAsError=true. Ende 1 bei einer Negativkontrolle heißt: die Anforderung der Torform scheitert am untauglichen Zertifikat.",\n'
  printf ' "kontrollen": [\n'
} > "$TMP/quittung.json"
erste=1
gesamt=0
for n in "${NAMEN[@]}"; do
  LOG=$AUSGABE/logs/$n.compile.log
  "$LEAN" -DwarningAsError=true -R "$QUELLEN" -o "$TMP/$n.olean" "$QUELLEN/$n.lean" > "$LOG" 2>&1
  code=$?
  printf 'ENDE %s\n' "$code" >> "$LOG"
  erwartet=${ERWARTET[$n]}
  (( erste )) || printf ',\n' >> "$TMP/quittung.json"
  erste=0
  printf '  {"name": "%s", "erwartet": %s, "ende": %s, "bestanden": %s, "quelle": "%s", "quelle_sha256": "%s", "protokoll": "logs/%s.compile.log", "protokoll_sha256": "%s"}' \
    "$n" "$erwartet" "$code" "$([[ $code == "$erwartet" ]] && echo true || echo false)" "forschung/abdeckung/tor-kontrollen/$n.lean" \
    "$(sha "$QUELLEN/$n.lean")" "$n" "$(sha "$LOG")" >> "$TMP/quittung.json"
  echo "$n: Ende $code (erwartet $erwartet)"
  [[ $code == "$erwartet" ]] && gesamt=$((gesamt + 1))
done
printf '\n ]\n}\n' >> "$TMP/quittung.json"
cp -- "$TMP/quittung.json" "$AUSGABE/quittung.json"
echo "TOR_KONTROLLEN $gesamt von ${#NAMEN[@]} bestanden; Quittung $AUSGABE/quittung.json"
(( gesamt == ${#NAMEN[@]} ))
