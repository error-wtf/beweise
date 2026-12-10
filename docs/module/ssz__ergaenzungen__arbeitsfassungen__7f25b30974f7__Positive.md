# Positive.lean

- Quelle: [eigen/ssz/ergaenzungen/arbeitsfassungen/7f25b30974f7/Positive.lean](../../eigen/ssz/ergaenzungen/arbeitsfassungen/7f25b30974f7/Positive.lean)
- Herkunft im Arbeitsbestand: `beweise/Master-V1.L18crv8C/Batch-Audit.WF1RzPym/ssz-6_tnf1ed/Positive.lean`; Zuordnung: SSZ-Ergänzung: arbeitsfassungen.
- SHA-256: `7f25b30974f7fd1dd3be10e66f0abf9981a2e094402944708a4052ea1e81ea3b`; Arbeitsstand (mtime, UTC): `2026-11-25T16:51:41.072926+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `E067_LEAN_B_Reduction`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`Positive`](../../eigen/ssz/ergaenzungen/arbeitsfassungen/7f25b30974f7/Positive.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-ArbeitsFassungen__Positive.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-ArbeitsFassungen__Positive.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `<anonym:3>` · example

[Original, Zeile 3](../../eigen/ssz/ergaenzungen/arbeitsfassungen/7f25b30974f7/Positive.lean#L3). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : P22 1 2 3 4 = 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:4>` · example

[Original, Zeile 4](../../eigen/ssz/ergaenzungen/arbeitsfassungen/7f25b30974f7/Positive.lean#L4). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ * ((5:ℝ) • 1) = (5:ℝ) • 1
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
