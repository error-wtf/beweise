# Mathverify.GoalTest

- [Exakter Lean-Quelltext](../../projekte/mathverify/Mathverify/GoalTest.lean)
- SHA-256: `126570b6297ca55593a83749ed8bc143b3836ee919eb4ddc64df2fa172ee41dc`.
- Status: `NEGATIVE_CONTROL_OK` — Erwartete Negativkontrolle erkannt; nicht als abgeschlossener Beweis werten.
- Lokale Importe: keine.
- Arbeitsstand: mtime `2026-11-26T06:03:56+00:00` (UTC; kein Schöpfungsdatum).
- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.
- [Build-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.GoalTest.build.log), Warnungen: 1.
- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.GoalTest.audit.log).
- [Fachliche Einordnung und syntaktische Quellstellen](../../docs/module/methodik__math-verify__Mathverify__GoalTest.md) der bytegleichen thematischen Kopie.

## Rolle des Moduls

Absichtliche Negativkontrolle: Neben der korrekten Nat-Addition steht ein mit `sorry` zugelassener Satz `1 = 2`. Dass Lean diese Datei mit Warnung elaboriert, ist kein Beweis von `1 = 2`. Das transitive `sorryAx` darf nur hier als erwarteter Testbefund auftreten.

## Aus Lean ausgelesene Theorem-Typen und Axiome

### `huir_add_comm_test`

```lean
∀ (n m : Nat), n + m = m + n
```

Transitive Axiome: keine.

### `huir_sorry_test`

```lean
1 = 2
```

Transitive Axiome: `sorryAx`.


Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).
