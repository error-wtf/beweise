# Prüfbericht V30

Die [zehn Deklarationen](CheckV30.lean) arbeiten mit den importierten korrigierten M1-Profilen. Nach dem Wechsel zur schwächeren Bedingung über J_c bleibt die direkte Abschätzung für Felder mit Untergrenze als eigener Test erhalten.

Mit der [V27-Toolchain](../ssz-v27/REVIEW.md) im Checkout ausführen.

    cd docs/ssz-v30
    env -u SSZ_BUILD python -IBu verify.py

[verify.py](verify.py) prüft die [fixierten Eingaben](INPUTS.sha256), [109 lokale Quellen](SOURCES.txt), Typen und Axiome. Der dokumentierte Lauf nutzt SSZ_BUILD für 101 historische Module und baut acht Dateien frisch. Sieben Fachmodule durchlaufen leanchecker. Zwei Negativtests versuchen, Positivität aus Integrierbarkeit abzuleiten und die untere Feldschranke ersatzlos zu entfernen. Beide müssen am Typ scheitern. Die [unabhängige Prüfung](independent.py) exportiert alle zehn Sätze mit transitiven Abhängigkeiten und lässt nur propext, Classical.choice und Quot.sound zu.

Beim Aufbau des Beweises wurden die Integrale über punktweise Funktionssummen explizit umgeschrieben und die eingeschränkte Integrationsmenge angegeben. Die vorherigen Terme ließen sich nicht elaborieren. Das Modul wird mit Warnungen als Fehler geprüft.

| ID | Status | Priorität | Evidenz | Fundstelle und Maßnahme |
|---|---|---|---|---|
| P01 | PASS | P1 | L1 | tail_local_mass, a aus der Bindungslücke |
| P02 | PASS | P0 | L1 | vanishing_forces_tail, keine Minimalität des Grenzprofils vorausgesetzt |
| P03 | PASS | P1 | L1 | binding_loss, direkte Quadratungleichung |
| P04 | PASS | P1 | L1 | INPUTS.sha256 vor isoliertem Replay |
| P05 | JUDGMENT | P2 | L0 | Variationsrechnung ohne empirischen Schluss |
| P06 | PARTIAL | P1 | L1 | tail_loss, Kleinheit des gewichteten Anteils bleibt offen |
| P07 | PASS | P1 | L1 | Typen, leanchecker und Nanoda für V30 |
| P08 | PASS | P0 | L1 | verify.py, zwei unzulässige Folgerungen verworfen |
