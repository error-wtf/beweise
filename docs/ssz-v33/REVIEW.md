# Interne Prüfung von V32 und V33

Basis 68d4ba6. Lean 4.35.0-rc4, Mathlib 2da3ab0a20dc0c66f56a557e37df39f7d36cb953. In jedem Versionsordner zuerst `sha256sum -c INPUTS.sha256`. Mit Mathlib in LEAN_PATH für M=V32Metric bzw. V33Flow in einem frischen Verzeichnis die Quelldatei mit `lean -DwarningAsError=true -o "$M.olean" "$M.lean"` übersetzen, dann mit diesem Verzeichnis im Suchpfad `leanchecker "$M"`. [V32-Typen](../ssz-v32/kernel.jsonl) und [V33-Typen](kernel.jsonl) mit Termabhängigkeiten und Axiomen. Der erste Entwurf scheiterte an der Faktorfolge nach field_simp, an Mengenbezeichnern, dsimp und punktweisen Funktionspotenzen. Nach expliziter Normalisierung liefen beide Dateien und leanchecker fehlerfrei.

Python 3.14.11, SciPy 1.17.1. In V33 mit `sha256sum -c NUMERIC.sha256 && python3 reverse.py` reproduzieren. Zielwert aus dem Entwurf bereits vorab bekannt. Kein Blindtest.

|Prinzip|Status|Severity|Stufe|Fundstelle und Maßnahme|
|---|---|---|---|---|
|Zero Fitting|PASS|P1|L1|V32Metric und V33Flow verwenden feste Koeffizienten. Keine Parameterkalibrierung.|
|Anti-Circularity|PASS|P1|L1|barrier nutzt Fluss und beschränkte Stammfunktion. Die Existenz bleibt offen.|
|Independent Derivation|PASS|P1|L1|V32 vergleicht zwei Koordinatenansätze. V33 verwendet einen direkten Vergleich der Energiedichte.|
|Fixed-Input Validation|PASS|P1|L1|INPUTS.sha256 vor dem abschließenden Kernel-Lauf und NUMERIC.sha256 vor der Studie. Akzeptanz gemäß reverse.py.|
|Predictive Validation|N/A|P2|L1|Modellidentitäten und numerische Reproduktion ohne empirische Validierung.|
|No Post-hoc Adjustment|PASS|P1|L1|study.txt enthält alle 60 Kombinationen einschließlich der sichtbaren Endpunktabweichung bei −20.|
|Independent Verification|PARTIAL|P2|L1|Lean und leanchecker, zwei Integratoren derselben Bibliothek. Kein Nanoda-Lauf oder externes Gutachten.|
|Falsification First|PASS|P1|L1|Der areale Ansatz verfehlt den ART-Faktor. Das reguläre Profil q=0, y konstant widerlegt die zentrale Asymptotik ohne Singularitätsannahme.|

Die Zeilen gelten für die in den beiden Berichten abgegrenzten Aussagen. Das Originalshooting und eine Zertifizierung der Fehlergrenzen fehlen.
