#!/usr/bin/env bash
# fix_research_permissions.sh
#
# Reparatur fehlerhafter Eigentümer- und Zugriffsrechte in den wissenschaftlichen Forschungsbeständen.
# Ursache: Arbeitsprozesse, die als root liefen, haben unter /home/error Dateien mit Eigentümer root erzeugt.
# Der Benutzer error und seine Agenten können sie nicht lesen oder die Ordner nicht betreten.
#
# Modi
#   --dry-run                Standard. Plan rechnen und zeigen, nichts verändern. Als root ausführen, damit auch
#                            bisher unbetretbare Ordner vollständig erfasst werden.
#   --apply                  Plan ausführen, nur als root. Vor jeder Änderung wird der bisherige Zustand gesichert.
#   --verify                 Nachprüfung: Ist für den Benutzer error alles lesbar und betretbar?
#   --rollback VERZEICHNIS   Gesicherten Zustand aus einem Sicherungsverzeichnis wiederherstellen, nur als root.
#   --preflight              Prüfung vor jedem Forschungs-, Lean- und Nanoda-Lauf; ohne root, ohne Änderung.
#                            Ende 0: in Ordnung. 1: Probleme gefunden. 2: Wurzeln fehlen.
#                            Probleme sind unlesbare Dateien und unbetretbare Ordner. Einträge eines anderen
#                            Eigentümers, die für error zugänglich sind (Klasse LESER), werden nur als Hinweis gezählt.
# Schalter
#   --ohne PFAD              Pfade unter PFAD nicht behandeln (mehrfach möglich)
#   --wurzel PFAD            zusätzlichen Forschungsordner unter /home/error/<Name> aufnehmen (mehrfach möglich)
#   --receipts-auf-error     unabhängige Prüfquittungen und Audit-Ordner ebenfalls error übereignen
#   --ja                     bei --apply und --rollback nicht nachfragen
#   --log DATEI              Protokolldatei
#   --plan DATEI             diesen fertigen Plan anwenden statt einen neuen zu rechnen (Prüfzwecke)
#   --hilfe                  diese Erläuterungen zeigen
#
# Behandlungsklassen
#   CHOWN    Eigentümer ist root und der Pfad ist eine Forschungsarbeitsdatei. Der Eigentümer wird error:error,
#            der Eigentümer erhält Lese- und Schreibrecht (Ordner: auch Betreten). Übrige Rechte bleiben unverändert.
#   MODUS    Eigentümer ist bereits error, aber Eigentümerrechte fehlen. Nur Eigentümerrechte werden ergänzt.
#   LESER    Unabhängige Prüfquittungen und Audit-Ordner (unter INDEPENDENT_AUDITS; Dateien review-* und *receipt*).
#            Der Eigentümer bleibt root. Nur der Benutzer error erhält ein reines Lesezugriffsrecht per ACL.
#            So bleiben die Quittungen für error unveränderbar. --receipts-auf-error hebt das auf.
#   PRUEFEN  Wird nicht verändert, nur gemeldet: Dateien mit Erkennungsmuster für Zugangsdaten oder Schlüssel
#            (nach Name oder Inhalt), Dateien mit Setuid-, Setgid- oder Sticky-Bit, Dateien anderer Benutzer.
#   LINK     Symbolische Links werden nie verfolgt und nie verändert. Sie werden nur gezählt.
#
# Sicherheitsregeln
#   - Behandelt werden nur Pfade unter den Wurzeln in STANDARDWURZELN beziehungsweise --wurzel. Jede Wurzel liegt
#     unter /home/error/<Name>. /home/error selbst, Home-Verzeichnisse anderer Benutzer und Systempfade sind ausgeschlossen.
#   - Kein rekursives chown. Jede Änderung erfolgt einzeln nach dem vorher gezeigten Plan.
#   - Keine symbolischen Links, keine anderen Dateisysteme, kein chmod 777, keine sudoers, keine privaten Ordner.
#     Es werden nur Eigentümerrechte ergänzt. Rechte anderer werden nie vergeben oder entzogen.
#   - Der Abgleich auf Erkennungsmuster für Zugangsdaten läuft als root im trockenen Lauf. Ausgegeben werden nur
#     Pfad und Art des Musters, nie der Inhalt.
#   - Vor jeder Änderung liegen Eigentümer, Gruppe, Modus und ACL gesichert unter /var/backups/fix_research_permissions/.
#   - Ein zweiter Lauf findet nichts mehr zu ändern.
#
# Aufruf
#   sudo bash /home/error/Dokumente/fix_research_permissions.sh --dry-run
#   sudo bash /home/error/Dokumente/fix_research_permissions.sh --apply
#   sudo bash /home/error/Dokumente/fix_research_permissions.sh --verify
#   bash  /home/error/Dokumente/fix_research_permissions.sh --preflight
#
# Geprüft mit bash -n, ShellCheck und einem Probelauf ohne root auf einem eigenen Prüfbaum;
# siehe docs/BERECHTIGUNGEN.md im Repo.

set -uo pipefail
export LC_ALL=C

ZIEL=error
SKRIPT=$(readlink -f -- "${BASH_SOURCE[0]}")
STANDARDWURZELN=(
  # RH, Volterra, Möbius, Haar, Green, Rayleigh, Primzahlinversion; darin RH_RESEARCH und
  # VERIFICATION_INFRASTRUCTURE mit Checkpoints, Review-Receipts und Verifikationsprotokollen
  /home/error/beweise
  # Repo und Mathverify
  /home/error/Dokumente/beweise
  # SSZ-Forschungsordner unter /home/error/Dokumente
  /home/error/Dokumente/SSZ
  /home/error/Dokumente/SSZ_TOA_V0.1
  /home/error/Dokumente/SSZ_V16
  /home/error/Dokumente/SSZ_V17
  /home/error/Dokumente/SSZ_V18
  /home/error/Dokumente/SSZ_V19
  /home/error/Dokumente/SSZ_V20
  /home/error/Dokumente/SSZ_V21
  /home/error/Dokumente/SSZ_V22
  /home/error/Dokumente/SSZ_V23
  /home/error/Dokumente/SSZ_V24
  /home/error/Dokumente/SSZ_V15_Back_to_the_Core
  /home/error/Dokumente/SSZ_Carmen_Core_Lean_0.1
  /home/error/Dokumente/V13
  /home/error/Dokumente/SSZ_Lean_Formalisierung_v12
  /home/error/Dokumente/V11-Fortsetzung
  /home/error/Dokumente/SSZ_Lean_Formalisierung_v11
  /home/error/Dokumente/SSZ_Lean_Formalisierung_v10
  /home/error/Dokumente/SSZ_Lean_Formalisierung_v9
  /home/error/Dokumente/SSZ_Lean_Formalisierung_v8
  /home/error/Dokumente/SSZ_Lean_Formalisierung_v7
  /home/error/Dokumente/SSZ_Lean_Formalisierung_v6
  /home/error/Dokumente/SSZ_Lean_Formalisierung_v5
  /home/error/Dokumente/SSZ_Lean_Formalisierung_v4
  /home/error/Dokumente/SSZ_Lean_Formalisierung
  /home/error/Dokumente/reference
  /home/error/Dokumente/lean
  /home/error/Dokumente/Mathverify
  # Lean-Arbeitsbereich mit den Bibliothekspaketen
  /home/error/math-verify
  # Ältere Kopien des Repos
  /home/error/beweise-repo
  /home/error/beweise-prim-coin-20261203
  # Weitere eigene Forschungswurzeln (10.12.2026; genannt in LEAN_FLACH.zip, SCOPE.json): Projektarbeitsbäume
  # für RH, Volterra, Möbius, Green, Rayleigh, Primzahlinversion, P0-Untersuchungen, SSZ-Abschlüsse.
  # /home/error/ssz-full-closure ist ein symbolischer Link und wird wie jeder Link nicht verfolgt.
  /home/error/physics
  /home/error/research
  /home/error/SSZ_METRIK_UPGRADE
  /home/error/CLOSURE_WEISZ
  /home/error/SSZ-Spectroscopy-Bridge
  /home/error/SSZ-Transport-Bridge
  /home/error/QRH78_LEAN_CERT_PIN70F85D4
  /home/error/lean-verify
)
# Unabhängige Prüfquittungen und Audit-Ordner: Standard nur Lesezugriff für error
GESCHUETZT_REGEX='(/INDEPENDENT_AUDITS)(/|$)|/(review-[^/]*|[^/]*-receipt[^/]*|[^/]*receipt\.[^/]*)$'
# Dateinamen, die auf Zugangsdaten deuten; solche Dateien werden nach Name gemeldet, nicht gelesen
ZUGANGSDATEI_REGEX='(^|/)(\.env(\..*)?|\.netrc|\.git-credentials|\.npmrc|\.pypirc|id_(rsa|dsa|ecdsa|ed25519)(\.pub)?|[^/]*\.(pem|key|p12|pfx|kdbx))$|(^|/)[^/]*(credential|secret|token|passwort|password|api[_-]?key)[^/]*$'
# Erkennungsmuster für mögliche Zugangsdaten im Inhalt; gemeldet wird nur die Art
GEHEIMNIS_ARTEN=(PrivaterSchluessel API_Schluessel GitHub_Token AWS_Schluessel Slack_Token Google_Schluessel Zugangsdatum Sonstiges)
GEHEIMNISSE=(
  '-----BEGIN [A-Z ]*PRIVATE KEY-----'
  '(^|[^A-Za-z0-9])sk-[A-Za-z0-9_-]{20,}'
  '(^|[^A-Za-z0-9])gh[pousr]_[A-Za-z0-9]{30,}'
  '(^|[^A-Za-z0-9])AKIA[0-9A-Z]{16}([^A-Za-z0-9]|$)'
  '(^|[^A-Za-z0-9])xox[baprs]-[A-Za-z0-9-]{10,}'
  '(^|[^A-Za-z0-9])AIza[0-9A-Za-z_-]{30,}'
  '(api|access|secret|auth)[_-]?key["'"'"' ]*[:=]["'"'"' ]*[A-Za-z0-9_+/.-]{16,}'
  'Authorization: *Bearer +[A-Za-z0-9_+/.-]{12,}'
)
SICHERUNGSWURZEL=${FIXRP_SICHERUNGSWURZEL:-/var/backups/fix_research_permissions}
STANDARDLOG=${FIXRP_LOG:-/home/error/Dokumente/fix_research_permissions.protokoll.txt}
BERICHT=${FIXRP_BERICHT:-/home/error/Dokumente/fix_research_permissions.bericht.txt}
AKTIONEN=(CHOWN MODUS LESER PRUEFEN LINK)

MODUS=dry-run
WURZEL=()
OHNE=()
lokale=()
JA=0
RECEIPTS_AUF_ERROR=0
LOG=$STANDARDLOG
PLAN_VORGEGEBEN=""
ROLLBACK=""
PLAN_DATEI=""
PLAN_TEMP=""
SICHERUNG=""
OHNE_REGEX=""
ZIEL_UID=""
ZIEL_GID=""
GEHEIMNIS_ART=""
declare -A ACL_KARTE=()

# ---------------------------------------------------------------- Hilfsfunktionen

protokoll() {
  printf '%s %s\n' "$(date '+%Y-%m-%d %H:%M:%S')" "$*" | tee -a -- "$LOG" >&2
}

fehler() {
  protokoll "FEHLER $*"
  exit 1
}

# Vor einer Änderung nachfragen; nur das vorgegebene Wort führt weiter
nachfragen() {
  local wort=$1 antwort=''
  (( JA )) && return 0
  printf 'Zur Ausführung "%s" eingeben, alles andere bricht ab: ' "$wort"
  IFS= read -r antwort </dev/tty || true
  [[ $antwort == "$wort" ]]
}

benutzer_id() {
  ZIEL_UID=$(id -u -- "$ZIEL" 2>/dev/null) || fehler "Benutzer $ZIEL existiert nicht."
  ZIEL_GID=$(id -g -- "$ZIEL" 2>/dev/null) || fehler "Gruppe von $ZIEL ist nicht bestimmbar."
}

ohne_regex_bauen() {
  local teil stueck
  OHNE_REGEX=""
  for teil in "${OHNE[@]}"; do
    # shellcheck disable=SC2016
    stueck=$(printf '%s' "$teil" | sed 's/[][\.*^$()+?{}|]/\\&/g')
    OHNE_REGEX+="${OHNE_REGEX:+|}^${stueck}(/|$)"
  done
}

# Zeigt der Dateiname auf Zugangsdaten? (nur Name, kein Lesen)
zugangsdatei() {
  local treffer=1
  shopt -s nocasematch
  [[ $1 =~ $ZUGANGSDATEI_REGEX ]] && treffer=0
  shopt -u nocasematch
  return $treffer
}

# Enthält die Datei ein Erkennungsmuster für Zugangsdaten? (nur Art, nie Inhalt)
geheimnis() {
  local p=$1 art sz
  [[ -f $p && ! -L $p ]] || return 1
  sz=$(stat -c %s -- "$p" 2>/dev/null) || return 1
  (( sz > 0 && sz <= 20000000 )) || return 1
  for art in "${!GEHEIMNISSE[@]}"; do
    if grep -Iq -E -- "${GEHEIMNISSE[art]}" -- "$p" 2>/dev/null; then
      GEHEIMNIS_ART=${GEHEIMNIS_ARTEN[art]}
      return 0
    fi
  done
  return 1
}

# Eintrag einordnen. Argumente: typ uid gid modus pfad. Ausgabe: Aktion, Tabulator, Grund
einordnen() {
  local typ=$1 uid=$2 gid=$3 modus=$4 pfad=$5
  if [[ $typ == l ]]; then
    printf 'LINK\tsymbolischer Link: nicht verfolgt, nicht verändert\n'
    return
  fi
  if [[ $pfad == *$'\t'* || $pfad == *$'\n'* ]]; then
    printf 'PRUEFEN\tTabulator oder Zeilenumbruch im Pfad\n'
    return
  fi
  if zugangsdatei "$pfad"; then
    printf 'PRUEFEN\tDateiname deutet auf Zugangsdaten; Datei wird nicht verändert\n'
    return
  fi
  if (( uid != ZIEL_UID )); then
    if (( uid != 0 )); then
      printf 'PRUEFEN\tEigentümer ist weder error noch root (uid %s)\n' "$uid"
      return
    fi
    if (( ${#modus} == 4 )); then
      printf 'PRUEFEN\tSetuid-, Setgid- oder Sticky-Bit gesetzt (Modus %s)\n' "$modus"
      return
    fi
    if geheimnis "$pfad"; then
      printf 'PRUEFEN\tErkennungsmuster %s; Datei wird nicht zugänglich gemacht\n' "$GEHEIMNIS_ART"
      return
    fi
    if [[ $pfad =~ $GESCHUETZT_REGEX && $RECEIPTS_AUF_ERROR -eq 0 ]]; then
      printf 'LESER\tunabhängige Quittung oder Audit-Ordner: Eigentümer bleibt, nur Lesezugriffsrecht für error\n'
      return
    fi
    printf 'CHOWN\tEigentümer root wird error:error\n'
    return
  fi
  if [[ $typ == d ]]; then
    if (((8#$modus & 0500) != 0500)); then
      printf 'MODUS\tOrdner: fehlende Eigentümerrechte ergänzen\n'
      return
    fi
  elif (((8#$modus & 0600) != 0600)); then
    printf 'MODUS\tDatei: fehlende Eigentümerrechte ergänzen\n'
    return
  fi
  printf 'KEINE\t-\n'
}

in_wurzel() {
  local p=$1 w
  for w in "${WURZEL[@]}"; do
    if [[ $p == "$w" || $p == "$w"/* ]]; then
      return 0
    fi
  done
  return 1
}

vorhandene_wurzeln() {
  lokale=()
  local w
  for w in "${WURZEL[@]}"; do
    if [[ -d $w ]]; then
      lokale+=("$w")
    else
      protokoll "HINWEIS Wurzel fehlt und wird übersprungen: $w"
    fi
  done
}

# ---------------------------------------------------------------- Plan

plan_rechnen() {
  local w satz typ rest uid gid modus pfad ausgabe aktion grund
  if [[ -n $PLAN_VORGEGEBEN ]]; then
    PLAN_DATEI=$PLAN_VORGEGEBEN
    [[ -f $PLAN_DATEI ]] || fehler "Plandatei fehlt: $PLAN_DATEI"
    return
  fi
  PLAN_TEMP=$(mktemp -t fixrp-plan.XXXXXX) || fehler "keine temporäre Datei."
  PLAN_DATEI=$PLAN_TEMP
  for w in "${lokale[@]}"; do
    while IFS= read -r -d '' satz; do
      typ=${satz%%$'\t'*}
      rest=${satz#*$'\t'}
      uid=${rest%%$'\t'*}
      rest=${rest#*$'\t'}
      gid=${rest%%$'\t'*}
      rest=${rest#*$'\t'}
      modus=${rest%%$'\t'*}
      pfad=${rest#*$'\t'}
      if [[ -n $OHNE_REGEX && $pfad =~ $OHNE_REGEX ]]; then
        continue
      fi
      ausgabe=$(einordnen "$typ" "$uid" "$gid" "$modus" "$pfad")
      aktion=${ausgabe%%$'\t'*}
      grund=${ausgabe#*$'\t'}
      if [[ $aktion == KEINE ]]; then
        continue
      fi
      printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$aktion" "$typ" "$uid" "$gid" "$modus" "$grund" "$pfad" >>"$PLAN_DATEI"
    done < <(find -P "$w" -xdev \
      \( -type l -o \( ! -uid "$ZIEL_UID" ! -type l \) -o \( -type d ! -perm -u=rx \) -o \( -type f ! -perm -u=r \) \) \
      -printf '%y\t%U\t%G\t%m\t%p\0' 2>>"$LOG")
  done
  # Ordner vor Dateien, danach nach Pfad; jeder Pfad nur einmal (Wurzeln können ineinander liegen)
  sort -t $'\t' -k2,2 -k7,7 "$PLAN_DATEI" -o "$PLAN_DATEI"
  awk -F '\t' '!gesehen[$7]++' "$PLAN_DATEI" >"$PLAN_DATEI.einmal"
  mv -- "$PLAN_DATEI.einmal" "$PLAN_DATEI"
}

anzahl() {
  awk -F '\t' -v k="$1" '$1 == k { n++ } END { print n + 0 }' "$PLAN_DATEI"
}

plan_zeigen() {
  local kategorie n
  if [[ ! -s $PLAN_DATEI ]]; then
    protokoll "PLAN: nichts zu tun. Eigentümer und Zugriffsrechte sind in Ordnung."
    return
  fi
  protokoll "PLAN: $(wc -l <"$PLAN_DATEI") Einträge. Ordner vor Dateien; voller Plan: $PLAN_DATEI"
  for kategorie in "${AKTIONEN[@]}"; do
    n=$(anzahl "$kategorie")
    (( n > 0 )) || continue
    protokoll "  $kategorie: $n"
  done
  # Verteilung je Wurzel, damit sofort sichtbar ist, woher die Einträge kommen
  for w in "${lokale[@]}"; do
    n=$(awk -F '\t' -v w="$w" '$1 != "LINK" && index($7, w "/") == 1 { c[$1]++ } END { s = ""; for (k in c) s = s " " k " " c[k]; print s }' "$PLAN_DATEI")
    [[ -n ${n// } ]] && protokoll "  Wurzel $w:$n"
  done
  for kategorie in "${AKTIONEN[@]}"; do
    n=$(anzahl "$kategorie")
    (( n > 0 )) || continue
    awk -F '\t' -v k="$kategorie" '$1 == k { print "    " $2 " " $3 ":" $4 " " $5 "  " $7 "   [" $6 "]" }' "$PLAN_DATEI" | head -25
    if (( n > 25 )); then
      protokoll "    … weitere $(( n - 25 )) in der Plandatei"
    fi
  done
}

# ---------------------------------------------------------------- Bericht

bericht_schreiben() {
  local kategorie
  {
    printf 'Bericht fix_research_permissions.sh, %s, Modus %s, Benutzer uid %s\n\n' "$(date '+%Y-%m-%d %H:%M:%S')" "$MODUS" "$EUID"
    printf 'Wurzeln: %s\n\n' "${lokale[*]}"
    if [[ -n $PLAN_DATEI && -f $PLAN_DATEI ]]; then
      for kategorie in "${AKTIONEN[@]}"; do
        printf '%s: %s\n' "$kategorie" "$(anzahl "$kategorie")"
      done
      printf '\nVollständige Liste PRUEFEN (nicht verändert):\n'
      awk -F '\t' '$1 == "PRUEFEN" { print "  " $7 "  [" $6 "]" }' "$PLAN_DATEI"
      printf '\nVollständige Liste LESER (nur Lesezugriffsrecht für error):\n'
      awk -F '\t' '$1 == "LESER" { print "  " $7 }' "$PLAN_DATEI"
    fi
    if [[ -n $SICHERUNG ]]; then
      printf '\nSicherungsverzeichnis: %s\nRückrollung: sudo bash %s --rollback %s\n' "$SICHERUNG" "$SKRIPT" "$SICHERUNG"
      if [[ -f $SICHERUNG/lauf.tsv ]]; then
        printf 'Ausgeführt: %s Änderungen.\n' "$(wc -l <"$SICHERUNG/lauf.tsv")"
      fi
    fi
  } >"$BERICHT" 2>>"$LOG"
  # Der vollständige Plan bleibt als Datei neben dem Bericht (die temporäre Plandatei wird am Ende gelöscht)
  if [[ -n $PLAN_DATEI && -f $PLAN_DATEI ]]; then
    cp -- "$PLAN_DATEI" "${BERICHT%.*}.plan.tsv"
    printf 'Vollständiger Plan: %s\n' "${BERICHT%.*}.plan.tsv" >>"$BERICHT"
  fi
  if (( EUID == 0 )); then
    chown "$ZIEL_UID:$ZIEL_GID" -- "$BERICHT" "$LOG" "${BERICHT%.*}.plan.tsv" 2>/dev/null || true
  fi
  protokoll "BERICHT: $BERICHT"
}

# ---------------------------------------------------------------- Sicherung

# Vorhandene erweiterte ACLs je Pfad in Dateien sichern; Karte Pfad → Datei
acl_karte_bauen() {
  ACL_KARTE=()
  local p f
  getfacl -R -p --skip-base -- "${lokale[@]}" 2>>"$LOG" | awk -v ziel="$SICHERUNG" '
    function block_ende() {
      if (pfad != "" && n > 0) print pfad "\t" datei > (ziel "/acl-karte.tsv")
    }
    /^# file: / { block_ende(); pfad = substr($0, 9); n = 0; datei = ""; next }
    /^#/ { next }
    NF == 0 { next }
    { if (datei == "") { k++; datei = sprintf("%s/karte-%06d.txt", ziel, k) }
      print > datei; n++ }
    END { block_ende() }'
  if [[ -f $SICHERUNG/acl-karte.tsv ]]; then
    while IFS=$'\t' read -r p f; do
      ACL_KARTE[$p]=$f
    done <"$SICHERUNG/acl-karte.tsv"
  fi
}

sichern() {
  local aktion typ uid gid modus grund pfad acl n=0 basis anhang=0
  mkdir -p -- "$SICHERUNGSWURZEL" 2>>"$LOG" || fehler "Sicherungswurzel kann nicht angelegt werden: $SICHERUNGSWURZEL"
  chmod 700 -- "$SICHERUNGSWURZEL"
  # Jeder Lauf bekommt ein eigenes, noch nicht vorhandenes Verzeichnis; vorhandene Sicherungen werden nie überschrieben
  basis=$SICHERUNGSWURZEL/$(date '+%Y%m%d-%H%M%S')
  SICHERUNG=$basis
  until mkdir -- "$SICHERUNG" 2>/dev/null; do
    anhang=$(( anhang + 1 ))
    SICHERUNG=$basis-$anhang
    (( anhang < 1000 )) || fehler "Kein freies Sicherungsverzeichnis unter $SICHERUNGSWURZEL."
  done
  cp -- "$PLAN_DATEI" "$SICHERUNG/plan.tsv"
  : >"$SICHERUNG/sicherung.tsv"
  acl_karte_bauen
  while IFS=$'\t' read -r aktion typ uid gid modus grund pfad; do
    case $aktion in
      CHOWN | MODUS | LESER) ;;
      *) continue ;;
    esac
    acl=-
    if [[ -n ${ACL_KARTE[$pfad]:-} ]]; then
      n=$(( n + 1 ))
      acl=acl-$(printf '%06d' "$n").txt
      cp -- "${ACL_KARTE[$pfad]}" "$SICHERUNG/$acl"
    fi
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$aktion" "$typ" "$uid" "$gid" "$modus" "$acl" "$pfad" >>"$SICHERUNG/sicherung.tsv"
  done <"$PLAN_DATEI"
  rm -f -- "$SICHERUNG"/karte-[0-9]*.txt "$SICHERUNG/acl-karte.tsv"
  protokoll "SICHERUNG: $SICHERUNG ($(wc -l <"$SICHERUNG/sicherung.tsv") Einträge, $n mit vorhandener ACL)"
}

# ---------------------------------------------------------------- Ausführung

# Eine Planzeile ausführen; Ende 0 bei Erfolg
aktion_ausfuehren() {
  local aktion=$1 typ=$2 pfad=$3
  case $aktion in
    CHOWN)
      if [[ $typ == d ]]; then
        chown "$ZIEL_UID:$ZIEL_GID" -- "$pfad" && chmod u+rwx -- "$pfad"
      else
        chown "$ZIEL_UID:$ZIEL_GID" -- "$pfad" && chmod u+rw -- "$pfad"
      fi
      ;;
    MODUS)
      if [[ $typ == d ]]; then
        chmod u+rwx -- "$pfad"
      else
        chmod u+rw -- "$pfad"
      fi
      ;;
    LESER)
      if [[ $typ == d ]]; then
        setfacl -m "u:$ZIEL:rX" -- "$pfad"
      else
        setfacl -m "u:$ZIEL:r" -- "$pfad"
      fi
      ;;
    *)
      return 1
      ;;
  esac
}

# Ohne root darf nur gearbeitet werden, wenn jeder betroffene Eintrag dem Aufrufer gehört (Prüfzwecke)
root_oder_eigene() {
  local datei=$1 spalte=$2
  if (( EUID == 0 )); then
    return 0
  fi
  if awk -F '\t' -v s="$spalte" -v u="$EUID" '$1 == "CHOWN" || $1 == "MODUS" || $1 == "LESER" { if ($s != u) { fremd = 1 } } END { exit fremd }' "$datei"; then
    protokoll "HINWEIS Ohne root: alle Einträge gehören dem Aufrufer, Änderungen sind an eigenen Dateien möglich."
    return 0
  fi
  fehler "Dieser Lauf braucht root (Einträge fremder Eigentümer): sudo bash $SKRIPT $MODUS"
}

anwenden() {
  local aktion typ uid gid modus grund pfad ok=0 misslungen=0
  if [[ ! -s $PLAN_DATEI ]]; then
    protokoll "Nichts zu tun."
    return 0
  fi
  local aenderbar
  aenderbar=$(awk -F '\t' '$1 == "CHOWN" || $1 == "MODUS" || $1 == "LESER" { n++ } END { print n + 0 }' "$PLAN_DATEI")
  if (( aenderbar == 0 )); then
    protokoll "Nichts zu ändern. Der Plan enthält nur gemeldete Einträge (PRUEFEN, LINK) und keine Änderung."
    return 0
  fi
  plan_zeigen
  root_oder_eigene "$PLAN_DATEI" 3
  nachfragen REPARATUR || fehler "Abgebrochen."
  sichern
  : >"$SICHERUNG/lauf.tsv"
  while IFS=$'\t' read -r aktion typ uid gid modus grund pfad; do
    case $aktion in
      CHOWN | MODUS | LESER) ;;
      *) continue ;;
    esac
    if ! in_wurzel "$pfad" || [[ ! -e $pfad ]]; then
      misslungen=$(( misslungen + 1 ))
      printf 'FEHLER\taußerhalb der Wurzeln oder nicht vorhanden\t%s\n' "$pfad" >>"$SICHERUNG/lauf.tsv"
      protokoll "FEHLER außerhalb der Wurzeln oder nicht vorhanden: $pfad"
      continue
    fi
    if aktion_ausfuehren "$aktion" "$typ" "$pfad"; then
      ok=$(( ok + 1 ))
      printf 'OK\t%s\t%s\n' "$aktion" "$pfad" >>"$SICHERUNG/lauf.tsv"
    else
      misslungen=$(( misslungen + 1 ))
      printf 'FEHLER\t%s\t%s\n' "$aktion" "$pfad" >>"$SICHERUNG/lauf.tsv"
      protokoll "FEHLER Aktion nicht ausgeführt: $aktion $pfad"
    fi
  done <"$PLAN_DATEI"
  protokoll "AUSGEFÜHRT: $ok Änderungen, $misslungen misslungen. Sicherung: $SICHERUNG"
  (( misslungen == 0 ))
}

# ---------------------------------------------------------------- Nachprüfung

nachpruefen() {
  local funde tmp rest=0 bekannte='' p zeile letzte=''
  if (( ${#lokale[@]} == 0 )); then
    fehler "Keine Wurzel vorhanden."
  fi
  tmp=$(mktemp -d -t fixrp-verify.XXXXXX) || fehler "kein temporäres Verzeichnis."
  if (( EUID == 0 )); then
    funde=$(runuser -u "$ZIEL" -- find -P "${lokale[@]}" -xdev \( ! -readable -o \( -type d ! -executable \) \) ! -type l \
      -printf '%y\t%p\n' 2>"$tmp/find.fehler" | sort)
  else
    [[ $(id -un) == "$ZIEL" ]] || fehler "--verify ohne root muss als $ZIEL laufen."
    funde=$(find -P "${lokale[@]}" -xdev \( ! -readable -o \( -type d ! -executable \) \) ! -type l \
      -printf '%y\t%p\n' 2>"$tmp/find.fehler" | sort)
  fi
  if [[ -n $PLAN_DATEI && -f $PLAN_DATEI ]]; then
    bekannte=$(awk -F '\t' '$1 == "PRUEFEN" { print $7 }' "$PLAN_DATEI")
  elif [[ -d $SICHERUNGSWURZEL ]]; then
    letzte=$(find "$SICHERUNGSWURZEL" -mindepth 1 -maxdepth 1 -type d -printf '%f\n' 2>/dev/null | sort | tail -1)
    bekannte=$(awk -F '\t' '$1 == "PRUEFEN" { print $7 }' "$SICHERUNGSWURZEL/$letzte/plan.tsv" 2>/dev/null)
  fi
  protokoll "NACHPRÜFUNG als $ZIEL über ${#lokale[@]} Wurzeln:"
  if [[ -z $funde ]]; then
    protokoll "  Alles lesbar und betretbar."
  else
    while IFS= read -r zeile; do
      p=${zeile#*$'\t'}
      if printf '%s\n' "$bekannte" | grep -F -q -x -- "$p"; then
        protokoll "  bekannt, absichtlich nicht geändert: $zeile"
      else
        protokoll "  OFFEN: $zeile"
        rest=$(( rest + 1 ))
      fi
    done <<<"$funde"
  fi
  if [[ -s $tmp/find.fehler ]]; then
    protokoll "  Hinweise von find ($(wc -l <"$tmp/find.fehler") Zeilen):"
    sed 's/^/    /' "$tmp/find.fehler" | tee -a -- "$LOG" >&2
  fi
  rm -rf -- "$tmp"
  (( rest == 0 ))
}

# ---------------------------------------------------------------- Rückrollung

# Einen gesicherten Eintrag wiederherstellen; Ende 0 bei Erfolg
zurueck_eine() {
  local aktion=$1 uid=$2 gid=$3 modus=$4 acl=$5 pfad=$6
  chown "$uid:$gid" -- "$pfad" && chmod "$modus" -- "$pfad" || return 1
  if [[ $acl != - ]]; then
    setfacl --set-file="$ROLLBACK/$acl" -- "$pfad"
  elif [[ $aktion == LESER ]]; then
    setfacl -b -- "$pfad"
  else
    return 0
  fi
}

zurueck() {
  local aktion typ uid gid modus acl grund pfad n=0 misslungen=0 tmp
  [[ -f $ROLLBACK/sicherung.tsv ]] || fehler "Keine Sicherung in diesem Verzeichnis: $ROLLBACK"
  if [[ $ROLLBACK != "$SICHERUNGSWURZEL"/* && $ROLLBACK != /home/error/.local/share/ssz-abdeckung/* ]]; then
    fehler "Sicherungsverzeichnis liegt weder unter $SICHERUNGSWURZEL noch im Prüfbaum."
  fi
  root_oder_eigene "$ROLLBACK/sicherung.tsv" 3
  nachfragen ROLLBACK || fehler "Abgebrochen."
  tmp=$(mktemp -t fixrp-rueck.XXXXXX) || fehler "keine temporäre Datei."
  tac -- "$ROLLBACK/sicherung.tsv" >"$tmp"
  while IFS=$'\t' read -r aktion typ uid gid modus acl pfad; do
    if [[ $pfad != /home/error/* ]]; then
      misslungen=$(( misslungen + 1 ))
      protokoll "FEHLER Pfad außerhalb von /home/error, nicht angefasst: $pfad"
      continue
    fi
    if [[ ! -e $pfad ]]; then
      misslungen=$(( misslungen + 1 ))
      protokoll "FEHLT (zwischenzeitlich gelöscht): $pfad"
      continue
    fi
    if [[ $acl != - && ! -f $ROLLBACK/$acl ]]; then
      misslungen=$(( misslungen + 1 ))
      protokoll "FEHLER gesicherte ACL fehlt: $ROLLBACK/$acl"
      continue
    fi
    if zurueck_eine "$aktion" "$uid" "$gid" "$modus" "$acl" "$pfad"; then
      n=$(( n + 1 ))
    else
      misslungen=$(( misslungen + 1 ))
      protokoll "FEHLER Rückrollung nicht ausgeführt: $pfad"
    fi
  done <"$tmp"
  rm -f -- "$tmp"
  protokoll "RÜCKGEROLLT: $n Einträge, $misslungen misslungen aus $ROLLBACK"
  (( misslungen == 0 ))
}

# ---------------------------------------------------------------- Vorprüfung

vorpruefung() {
  local w fehlt=0 probleme tmp
  tmp=$(mktemp -d -t fixrp-vor.XXXXXX) || fehler "kein temporäres Verzeichnis."
  for w in "${WURZEL[@]}"; do
    if [[ ! -d $w ]]; then
      printf 'FEHLT\t-\t-\t%s\n' "$w" >>"$tmp/fehlt"
      continue
    fi
      {
      # Für den Aufrufer unlesbare Dateien und nicht betretbare Ordner: das sind die Probleme
      find -P "$w" -xdev ! -type l \( ! -readable -o \( -type d ! -executable \) \) \
        -printf 'UNLESBAR_ODER_NICHT_BETRETBAR\t%u\t%g\t%m\t%y\t%p\n' >>"$tmp/funde"
      # Einträge eines anderen Eigentümers, die für den Aufrufer zugänglich sind (Leserecht per ACL oder Modus): nur Hinweis.
      # Das ist der gewollte Zustand der Klasse LESER (unabhängige Quittungen bleiben root, error liest per ACL).
      find -P "$w" -xdev ! -type l ! -uid "$ZIEL_UID" -readable \( ! -type d -o -executable \) \
        -printf 'FREMDER_EIGENTÜMER_ZUGÄNGLICH\t%u\t%g\t%m\t%y\t%p\n' >>"$tmp/fremd"
      find -P "$w" -xdev -type l -printf . >>"$tmp/links"
    } 2>>"$tmp/find.fehler"
  done
  if [[ -s $tmp/fehlt ]]; then
    fehlt=1
    protokoll "VORPRÜFUNG: fehlende Wurzeln:"
    sed 's/^/    /' "$tmp/fehlt" >&2
  fi
  if [[ -s $tmp/fremd ]]; then
    protokoll "VORPRÜFUNG: $(wc -l <"$tmp/fremd") Einträge eines anderen Eigentümers, für error zugänglich (kein Fehler; Leserecht per ACL oder Modus):"
    awk -F '\t' '{ print $2 }' "$tmp/fremd" | sort | uniq -c | sort -rn | sed 's/^/    Eigentümer /' >&2
  fi
  if [[ -s $tmp/funde ]]; then
    protokoll "VORPRÜFUNG: $(wc -l <"$tmp/funde") Probleme (unlesbar oder nicht betretbar):"
    awk -F '\t' '{ print $2 }' "$tmp/funde" | sort | uniq -c | sort -rn | sed 's/^/    Eigentümer /' >&2
    sed -n '1,40p' "$tmp/funde" | sed 's/^/    /' >&2
    if (( $(wc -l <"$tmp/funde") > 40 )); then
      protokoll "    … weitere $(( $(wc -l <"$tmp/funde") - 40 ))"
    fi
  else
    protokoll "VORPRÜFUNG: keine unlesbaren Dateien und keine unbetretbaren Ordner."
  fi
  if (( EUID == 0 )); then
    protokoll "VORPRÜFUNG: Achtung, als root aufgerufen: root darf alles lesen; die Lesbarkeit für error ist so nicht geprüft. Ohne root aufrufen."
  fi
  if [[ -s $tmp/find.fehler ]]; then
    protokoll "VORPRÜFUNG: Hinweise von find ($(wc -l <"$tmp/find.fehler") Zeilen), siehe Protokoll."
    cat -- "$tmp/find.fehler" >>"$LOG"
  fi
  protokoll "VORPRÜFUNG: symbolische Links gezählt und nicht verfolgt: $(tr -d '\n' <"$tmp/links" 2>/dev/null | wc -c)"
  if [[ -s $tmp/funde ]]; then
    probleme=1
  else
    probleme=0
  fi
  rm -rf -- "$tmp"
  (( fehlt )) && return 2
  return "$probleme"
}

# ---------------------------------------------------------------- Hauptprogramm

hilfe_zeigen() {
  sed -n '2,/^$/p' "$SKRIPT" | sed 's/^# \{0,1\}//'
}

benutzer_id
while (( $# > 0 )); do
  case $1 in
    --dry-run) MODUS=dry-run ;;
    --apply) MODUS=apply ;;
    --verify) MODUS=verify ;;
    --preflight) MODUS=preflight ;;
    --rollback) shift; [[ $# -gt 0 ]] || fehler "--rollback braucht ein Sicherungsverzeichnis"; MODUS=rollback; ROLLBACK=$1 ;;
    --ohne) shift; [[ $# -gt 0 ]] || fehler "--ohne braucht einen Pfad"; OHNE+=("$1") ;;
    --wurzel) shift; [[ $# -gt 0 ]] || fehler "--wurzel braucht einen Pfad"; WURZEL+=("$1") ;;
    --receipts-auf-error) RECEIPTS_AUF_ERROR=1 ;;
    --ja) JA=1 ;;
    --log) shift; [[ $# -gt 0 ]] || fehler "--log braucht einen Dateinamen"; LOG=$1 ;;
    --plan) shift; [[ $# -gt 0 ]] || fehler "--plan braucht einen Dateinamen"; PLAN_VORGEGEBEN=$1 ;;
    --hilfe|-h) hilfe_zeigen; exit 0 ;;
    *) fehler "Unbekanntes Argument: $1 (siehe --hilfe)" ;;
  esac
  shift
done

ohne_regex_bauen
if (( ${#WURZEL[@]} == 0 )); then
  WURZEL=("${STANDARDWURZELN[@]}")
fi
for w in "${WURZEL[@]}"; do
  [[ $w == /home/error/* && $w != /home/error && $w != */ && $w != *..* && $w != *'\t'* && $w != /home/error/.* ]] ||
    fehler "Unzulässige Wurzel (muss /home/error/<Name> sein): $w"
  [[ $w != /home/error/Dokumente && $w != /home/error/Projekte && $w != /home/error/KI-Verbesserungen ]] ||
    fehler "Wurzel enthält auch private oder fremde Unterlagen und ist gesperrt: $w"
  [[ $(realpath -e -- "$w" 2>/dev/null || true) == "$w" ]] || fehler "Wurzel ist kein vorhandener aufgelöster Pfad: $w"
done
# Aufräumen der temporären Plandatei bei jedem Ende
trap '[[ -n ${PLAN_TEMP:-} ]] && rm -f -- "$PLAN_TEMP" || true' EXIT
if [[ $MODUS == preflight ]]; then
  LOG=/dev/null
else
  touch -- "$LOG" 2>/dev/null || LOG=$(mktemp -t fixrp-log.XXXXXX)
fi
vorhandene_wurzeln
if (( ${#lokale[@]} == 0 )) && [[ $MODUS != preflight ]]; then
  fehler "Keine der Wurzeln ist vorhanden."
fi

protokoll "START Modus=$MODUS Aufrufer=uid $EUID Ziel=$ZIEL ($ZIEL_UID:$ZIEL_GID)"
if [[ $MODUS == preflight ]]; then
  vorpruefung
  exit $?
fi
case $MODUS in
  dry-run)
    if (( EUID != 0 )); then
      protokoll "HINWEIS Ohne root werden Inhalte unbetretbarer Ordner nicht erfasst."
    fi
    plan_rechnen
    plan_zeigen
    bericht_schreiben
    ;;
  apply)
    plan_rechnen
    anwenden
    ;;
  verify)
    nachpruefen
    ;;
  rollback)
    zurueck
    ;;
esac
exit_code=$?
if [[ $MODUS == apply && $exit_code -eq 0 ]]; then
  nachpruefen
  exit_code=$?
fi
if [[ $MODUS == rollback || $MODUS == apply ]]; then
  bericht_schreiben
fi
exit "$exit_code"
