# Prüfbericht V27

[34 Deklarationen](CheckV27.lean) umfassen importierte Ergebnisse, neue Anschlüsse und lokale Rechnungen. Der zusätzliche 35. Typ dokumentiert die bedingte Äquivalenz für T09. [Lean-Protokoll](lean.txt) und [Nanoda-Ausgabe](nanoda.txt) unterscheiden diese Umfänge. Die einzige zugelassene Axiombasis besteht aus propext, Classical.choice und Quot.sound.

## Reproduktion

Im vollständigen Checkout mit Lean 4.35.0-rc4, Mathlib 2da3ab0a20dc0c66f56a557e37df39f7d36cb953 samt kompilierten Abhängigkeiten im LEAN_PATH, leanchecker, leanexport und nanoda_bin im PATH sowie Python mit python-flint 0.9.0 und SymPy ausführen.

    cd docs/ssz-v27
    sha256sum -c CURVATURE.sha256
    python -IB curvature.py
    env -u SSZ_BUILD python -Bu verify.py

[verify.py](verify.py) prüft [Eingaben](INPUTS.sha256), [145 Quelldateien](SOURCES.txt), Typen, Axiome, [Intervalltests](checks.py), Kernel und [unabhängigen Export](independent.py). Der obige Befehl baut die lokalen Quellen frisch. Im dokumentierten Lauf verwies SSZ_BUILD auf einen kompatiblen Bestand von 133 kompilierten Modulen. 12 Quellen wurden neu gebaut. Der Kernel-Replay erfasste die sechs V27-Fachmodule. Nanoda prüfte die exportierten Abhängigkeiten der 34 Sätze. Beide negativen Lean-Proben und vier numerische Mutanten wurden verworfen. Die separate SymPy-Rechnung prüft Tensor, Invarianten und Ableitungen. Kein Test zertifiziert den gesamten analytischen Text.

| ID | Status | Priorität | Evidenz | Befund und Maßnahme |
|---|---|---|---|---|
| P01 | PASS | P1 | L1 | Übergang aus sechs Randdaten ohne Fit |
| P02 | PASS | P0 | L1 | M0 und M1 getrennt, falschen Typ zurückgewiesen |
| P03 | PASS | P1 | L1 | Vorzeichen und Normierung geprüft |
| P04 | PASS | P1 | L1 | Eingaben vor Wiederholung fixiert |
| P05 | JUDGMENT | P2 | L0 | Empirische Prüfung fehlt |
| P06 | PARTIAL | P1 | L0 | T09 braucht unabhängige Prüfung und Formalisierung |
| P07 | PASS | P1 | L1 | Axiome und transitive Exportprüfung für 34 Sätze |
| P08 | PARTIAL | P0 | L1 | Außenast verfehlt GR-Test, Feldwirkung offen |
