# V34 und V35 · Prüfprotokoll

Basis c3c4d24. Lean 4.35.0-rc4, Mathlib 2da3ab0a20dc0c66f56a557e37df39f7d36cb953. Python 3.14.11, SciPy 1.17.1. In beiden Verzeichnissen zuerst `sha256sum -c INPUTS.sha256`. Die drei Lean-Dateien gemeinsam in einen frischen Ordner kopieren, diesen in LEAN_PATH vor Mathlib setzen und dort ausführen.

```sh
set -e
for m in V34Orbit V35Polynomial V35Stability
do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker "$m"
done
```

Der Entwurf von V35Stability benötigte Korrekturen an bereits geschlossenen Zielen, der Nennerkürzung, definitorischer Gleichheit bei der Ableitung und der expliziten Wahl von F. Abschließender neuer Build und leanchecker erfolgreich. Die exportierten öffentlichen Typen verwenden nur propext, Classical.choice und Quot.sound. Private Hilfsdeklarationen sind kein zusätzlicher öffentlicher Satz. Die allgemeine Replay-Quittung deckt diese neuen Module nicht automatisch ab.

Im jeweiligen Ordner `python3 -IB v32_kehle.py` und `python3 -IB orbits.py` ausführen. Die Zielwerte waren vorab bekannt. Die Wahl der drei Integrationen ist eine interne Konvergenzkontrolle.

|Prinzip|Status|Severity|Stufe|Fundstelle und Maßnahme|
|---|---|---|---|---|
|Zero Fitting|PASS|P1|L1|Keine astronomischen Eingaben in den beiden Skripten. ℓ bleibt frei.|
|Anti-Circularity|PASS|P1|L1|critical_flow_positive und unique_on_branch setzen keine gesuchte Eindeutigkeit voraus. Zweigexistenz offen.|
|Independent Derivation|PASS|P1|L1|DERIVATION.md prüft den Tangentialfall über lokale Koordinaten, Lean verwendet einen integrierenden Faktor.|
|Fixed-Input Validation|PASS|P1|L1|INPUTS.sha256 vor dem abschließenden Build. Originalskript unverändert.|
|Predictive Validation|N/A|P2|L1|Modellbedingte Rechnungen ohne Beobachtungsstichprobe.|
|No Post-hoc Adjustment|PASS|P1|L1|Abweichungen der Fernfeldnormierung und alle drei Läufe offengelegt.|
|Independent Verification|PARTIAL|P2|L1|Interne Agentenprüfung, leanchecker und Rückwärtsrechnung. Kein externes Gutachten oder separater Nanoda-Lauf.|
|Falsification First|PASS|P1|L1|orbits.py prüft falsche Ringidentifikation, superkritisches b und fehlenden Uhrenfaktor. Die Krümmung wird differenzenbasiert gegengeprüft.|
