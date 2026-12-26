# Prüfumfang und Reproduktion

Stand 26.12.2026. Grundlage sind [Revision 3](../rh-green-audit/README.md) und die vom Auftraggeber eingereichte cosh-Erweiterung. Der Nachtrag ergänzt die explizite Störschranke, das Trapezfenster und die Lean-Teilaussagen. Interne Prüfung, kein externer Verifikationsstatus.

Im Ordner dieses Dokuments mit Lean 4.35.0-rc4 und Mathlib 2da3ab0a20dc0c66f56a557e37df39f7d36cb953 im LEAN_PATH einschließlich transitiver Bibliotheken, Python 3.14.11, python-flint 0.9.0, SymPy 1.14.0 und mpmath 1.4.1 ausführen. Die Lean-Datei kann auch in einem entsprechenden Mathlib-Projekt mit lake env lean geprüft werden.

    sha256sum -c INPUTS.sha256
    out=$(mktemp -d)
    lean -DwarningAsError=true GreenV4.lean > "$out/lean.txt"
    python check.py "$out/certificate.json"
    cmp certificate.json "$out/certificate.json"
    diff -u <(sort lean.txt) <(sort "$out/lean.txt")

Die letzte Zeile setzt Bash voraus. Die Reihenfolge der DEPS-Zeilen ist unerheblich. Das Lean-Protokoll enthält die elaborierten Typen, transitive Axiome und direkte projektinterne Referenzen aus Typ und Beweisterm. Für alle 14 Deklarationen erscheinen nur propext, Classical.choice und Quot.sound. Es gibt keine zusätzlichen Projektaxiome. Der reguläre Archiv-Replay erfasst dieses separate Modul nicht.

| ID | Status | Priorität | Evidenz | Bezug und Maßnahme |
|---|---|---|---|---|
| P01 | PASS | P1 | L1 | §§1–2, A=10 und L=1 unverändert, δ analytisch beschränkt, erledigt |
| P02 | PASS | P0 | L1 | §3, endlicher Summenausdruck und integrabler Rest ohne Nullstellenannahme, erledigt |
| P03 | PASS | P1 | L1 | §2 und disk_zero, Rouché und separater Existenzbeweis per Maximumprinzip, erledigt |
| P04 | PASS | P1 | L1 | INPUTS.sha256, feste Achtel und 100 Boxen vor frischer Reproduktion, erledigt |
| P05 | JUDGMENT | P2 | L0 | Analytische Konstruktion, keine empirische Prognose, entfällt |
| P06 | PASS | P1 | L1 | §3, lokales Fenster nach Erkundung explizit abgegrenzt, keine globale Extrapolation, erledigt |
| P07 | PARTIAL | P1 | L1 | lean.txt und certificate.json, lokale Kontrolle abgeschlossen, externe Begutachtung und vollständige Formalisierung offen |
| P08 | PASS | P0 | L1 | §§2–3, zwei Vergleichsfamilien und reelle Negativkontrolle aus Revision 3, erledigt |

Erste Entwürfe der Lean-Datei scheiterten an einem nicht vereinfachten komplexen Sinusausdruck und einer mehrdeutigen Tokenisierung. Beide wurden vor dem festgeschriebenen Lauf korrigiert. Der axiomatische Umfang der endgültigen Datei ist in lean.txt dokumentiert.
