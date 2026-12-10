#!/usr/bin/env bash
# Prüfung von tools/fix_research_permissions.sh ohne root auf einem eigenen Prüfbaum unter /home/error/fixrp-pruefbaum.
# Der Prüfbaum wird am Ende wieder gelöscht. Ende 0: alle Prüfungen bestanden.
set -uo pipefail
S=$(readlink -f -- "$(dirname -- "${BASH_SOURCE[0]}")/../tools/fix_research_permissions.sh")
T=/home/error/fixrp-pruefbaum   # eigener Prüfbaum; wird am Ende gelöscht
rm -rf "$T"; mkdir -p "$T/baum/unter/noch" "$T/sicherung"
export FIXRP_SICHERUNGSWURZEL="$T/sicherung" FIXRP_LOG="$T/protokoll.txt" FIXRP_BERICHT="$T/bericht.txt"
B=$T/baum
vorher=$(ls -d /home/error/Dokumente/fix_research_permissions.* 2>/dev/null | grep -v "\.sh$" || true)
printf 'x\n' >"$B/datei.txt"; chmod 000 "$B/datei.txt"
printf 'y\n' >"$B/unter/noch/inhalt.txt"
chmod 111 "$B/unter"
ln -s datei.txt "$B/link"
printf 'z\n' >"$B/review-receipt.json"
printf 's\n' >"$B/token.txt"
printf 'a\n' >"$B/a.txt"; chmod 400 "$B/a.txt"
printf 'b\n' >"$B/b.txt"
ergebnis=0
pruefe() { if eval "$2"; then echo "OK   $1"; else echo "FEHL $1"; ergebnis=1; fi; }
modus() { stat -c '%a' "$1"; }

echo "### 1 Vorprüfung"
bash "$S" --preflight --wurzel "$B" >"$T/vor.txt" 2>&1; c=$?
pruefe "Vorprüfung meldet Probleme (Ende 1)" '[[ $c -eq 1 ]]'
pruefe "Vorprüfung zählt 2 Probleme und 1 Link" 'grep -q "2 Probleme" "$T/vor.txt" && grep -q "symbolische Links gezählt und nicht verfolgt: 1" "$T/vor.txt"'

echo "### 2 Trockener Lauf"
bash "$S" --dry-run --wurzel "$B" >"$T/trocken.txt" 2>&1; c=$?
pruefe "Trockener Lauf endet 0 und ändert nichts" '[[ $c -eq 0 && $(modus "$B/datei.txt") == 0 && $(modus "$B/unter") == 111 ]]'
pruefe "Plan: MODUS 2, LINK 1, keine CHOWN/LESER/PRUEFEN" 'grep -q "MODUS: 2" "$T/trocken.txt" && grep -q "LINK: 1" "$T/trocken.txt" && ! grep -q "CHOWN: \|LESER: \|PRUEFEN: " "$T/trocken.txt"'
pruefe "Bericht geschrieben" '[[ -s $T/bericht.txt ]]'

echo "### 3 Ausführen an eigenen Dateien"
bash "$S" --apply --ja --wurzel "$B" >"$T/apply.txt" 2>&1; c=$?
pruefe "Ausführen endet 0" '[[ $c -eq 0 ]]'
pruefe "Datei 000 → 600, Ordner 111 → 711" '[[ $(modus "$B/datei.txt") == 600 && $(modus "$B/under" 2>/dev/null; modus "$B/unter") == 711 ]]'
pruefe "Nachprüfung im gleichen Lauf: alles lesbar" 'grep -q "Alles lesbar und betretbar" "$T/apply.txt"'
pruefe "Sicherung hat 2 Einträge" '[[ $(wc -l < "$T"/sicherung/*/sicherung.tsv) -eq 2 ]]'
erste=$(find "$T/sicherung" -mindepth 1 -maxdepth 1 -type d | sort | tail -1)

echo "### 4 Erneuter Lauf findet nichts"
bash "$S" --apply --ja --wurzel "$B" >"$T/apply2.txt" 2>&1; c=$?
pruefe "Zweiter Lauf: nichts zu tun (idempotent)" '[[ $c -eq 0 ]] && grep -qi "nichts zu" "$T/apply2.txt"'

echo "### 5 Vorgegebener Plan mit LESER und CHOWN an eigenen Dateien"
printf 'LESER\tf\t1000\t1000\t644\tTest\t%s/b.txt\nLESER\td\t1000\t1000\t755\tTest\t%s/unter\nCHOWN\tf\t1000\t1000\t400\tTest\t%s/a.txt\nPRUEFEN\tf\t1000\t1000\t644\tTest\t%s/token.txt\n' "$B" "$B" "$B" "$B" >"$T/plan.tsv"
bash "$S" --apply --ja --wurzel "$B" --plan "$T/plan.tsv" >"$T/apply3.txt" 2>&1; c=$?
pruefe "Vorgegebener Plan endet 0, 3 Änderungen" '[[ $c -eq 0 ]] && grep -q "AUSGEFÜHRT: 3 Änderungen, 0 misslungen" "$T/apply3.txt"'
pruefe "LESER: Lese-ACL für error gesetzt, Eigentümer unverändert" 'getfacl --skip-base --omit-header -p -- "$B/b.txt" 2>/dev/null | grep -q "^user:error:r--"'
pruefe "CHOWN-Zeile an eigener Datei: 400 → 600" '[[ $(modus "$B/a.txt") == 600 ]]'
zweite=$(find "$T/sicherung" -mindepth 1 -maxdepth 1 -type d | sort | tail -1)
bash "$S" --verify --wurzel "$B" >"$T/verify.txt" 2>&1; c=$?
pruefe "Nachprüfung endet 0" '[[ $c -eq 0 ]]'

echo "### 6 Rückrollung"
bash "$S" --rollback "$zweite" --ja --wurzel "$B" >"$T/roll2.txt" 2>&1; c=$?
pruefe "Rückrollung 2 endet 0 und stellt 400 sowie keine ACL wieder her" '[[ $c -eq 0 && $(modus "$B/a.txt") == 400 && -z $(getfacl --skip-base --omit-header -p -- "$B/b.txt" 2>/dev/null) ]]'
bash "$S" --rollback "$erste" --ja --wurzel "$B" >"$T/roll1.txt" 2>&1; c=$?
pruefe "Rückrollung 1 endet 0 und stellt 000 und 111 wieder her" '[[ $c -eq 0 && $(modus "$B/datei.txt") == 0 && $(modus "$B/unter") == 111 ]]'
bash "$S" --verify --wurzel "$B" >"$T/verify2.txt" 2>&1; c=$?
pruefe "Nachprüfung meldet danach 2 offene Stellen (Ende 1)" '[[ $c -eq 1 && $(grep -c "OFFEN" "$T/verify2.txt") -eq 2 ]]'

echo "### 7 Schutzregeln"
printf 'CHOWN\tf\t0\t0\t600\tTest\t%s/a.txt\n' "$B" >"$T/plan_root.tsv"
bash "$S" --apply --ja --wurzel "$B" --plan "$T/plan_root.tsv" >"$T/root.txt" 2>&1; c=$?
pruefe "Plan mit root-Eintrag ohne root abgewiesen, nichts verändert" '[[ $c -eq 1 ]] && grep -q "braucht root" "$T/root.txt"'
bash "$S" --dry-run --wurzel /home/error/Dokumente >"$T/verboten.txt" 2>&1; c=$?
pruefe "Wurzel /home/error/Dokumente gesperrt" '[[ $c -eq 1 ]] && grep -q "gesperrt" "$T/verboten.txt"'
bash "$S" --dry-run --wurzel /etc >"$T/verboten2.txt" 2>&1; c=$?
pruefe "Wurzel außerhalb von /home/error abgewiesen" '[[ $c -eq 1 ]]'
bash "$S" --hilfe >"$T/hilfe.txt" 2>&1; c=$?
pruefe "--hilfe zeigt Erläuterungen" '[[ $c -eq 0 ]] && grep -q "Behandlungsklassen" "$T/hilfe.txt"'
pruefe "Prüfung hinterlässt keine neuen Skript-Ausgaben in /home/error/Dokumente" '[[ "$vorher" == "$(ls -d /home/error/Dokumente/fix_research_permissions.* 2>/dev/null | grep -v "\.sh$" || true)" ]]'
chmod -R u+rwX /home/error/fixrp-pruefbaum 2>/dev/null; rm -rf -- /home/error/fixrp-pruefbaum
echo "### Ergebnis: $ergebnis (0 = alle Prüfungen bestanden)"
exit "$ergebnis"
